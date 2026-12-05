module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2204_00383.Basic
public import Papers.arxiv_2204_00383.QRAlgorithm
public import Papers.arxiv_2204_00383.LRAlgorithm
public import Papers.arxiv_2204_00383.HigherDimAndDeflation
public import Papers.arxiv_2204_00383.OrbitTopology

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Axiomatic Discontinuity of Iterative Eigenvalue Algorithms

Formalization under standard Lean axioms of Section 5 (`Axiomatic development of the theory of
iterative eigenvalue algorithms`, Axioms 1–5 and Theorem 1 `\label{must-be-discontinuous}`) from
`paper2.tex` (lines 346–404), together with sharp repairs of
Theorem 1, a compiling counterexample to the literal unamended statement, and `2 × 2` QR/LR
instability witnesses:

- **Axioms 1–5 (`lines 356–368`)**: `IsAttractiveFixedPointOnOrbit` (`_def`, `_iff`),
  `IsLyapunovStableOnOrbit` (`_def`, `_iff`), and `IterativeEigenvalueAxioms` (PSD invariance,
  orthogonal similarity preservation, trajectory convergence to a PSD fixed point, diagonality of
  PSD fixed points, and orbit attractiveness of PSD fixed points).
- **Basins of attraction & two-fixed-point obstruction (`lines 396–404`)**:
  `orbitBasinOfAttraction`, `orbitBasinOfAttraction_isOpen`, `orbitBasinOfAttraction_disjoint`,
  and `not_continuousOn_of_two_attractive_fixedPoints` (disjoint nonempty open basins disconnect
  `OrthogonalOrbit M` via `connectedSpace_orthogonalOrbit`).
- **Sharp repairs of Theorem 1 (`\label{must-be-discontinuous}`, `lines 380–404`)**:
  - `not_continuousOn_of_axioms_with_diag_fixed`: Axioms 1–5 plus diagonal fixed-point
    preservation (`∀ D, D.PosSemidef → D.IsDiag → f D = D`) rule out continuity on the PSD cone for
    `2 ≤ n`.
  - `not_continuousOn_of_axioms_with_homotopic_id`: Axioms 1–5 plus Lyapunov stability at fixed
    points and `ContinuousMap.Homotopic (orbitSelfMap f hM hax hcont) (ContinuousMap.id _)` on a
    non-scalar PSD orbit yield `False` via Cayley-transform local contraction and
    `not_contractibleSpace_orthogonalOrbit`.
- **Counterexample & QR/LR witnesses**: `spectralSortMap2` and
  `exists_continuous_axiomsOneToFive_counterexample` show that the literal unamended Theorem 1 fails
  without an extra hypothesis; `exists_qr_lr_axioms_witnesses` verifies Axioms 1, 2, 4 and
  diagonal-fixedness for `qrIterStep` and `lrCholeskyStep` on `2 × 2` PSD matrices and exhibits a
  sequence `M_k → diag(1, 2)` whose QR and LR iterates converge to `diag(2, 1)`.

## Main declarations

- **Axioms 1–5**: `IsAttractiveFixedPointOnOrbit`, `isAttractiveFixedPointOnOrbit_def`,
  `isAttractiveFixedPointOnOrbit_iff`, `IsLyapunovStableOnOrbit`, `isLyapunovStableOnOrbit_def`,
  `isLyapunovStableOnOrbit_iff`, `IterativeEigenvalueAxioms`.
- **Basins & connectivity obstruction**: `orbitBasinOfAttraction`, `orbitBasinOfAttraction_def`,
  `mem_orbitBasinOfAttraction_iff`, `orbitBasinOfAttraction_isOpen`,
  `orbitBasinOfAttraction_disjoint`, `not_continuousOn_of_two_attractive_fixedPoints`.
- **Sharp Theorem 1 repairs**: `orbitSelfMap`, `orbitSelfMap_apply`,
  `not_continuousOn_of_axioms_with_diag_fixed`, `not_continuousOn_of_axioms_with_homotopic_id`.
- **Counterexample & QR/LR witnesses**: `spectralSortMap2`, `spectralSortMap2_def`,
  `exists_continuous_axiomsOneToFive_counterexample`, `exists_qr_lr_axioms_witnesses`.

## Source correspondence

- `paper2.tex`, Section 5 (lines 346–404):
  `IsAttractiveFixedPointOnOrbit`, `IterativeEigenvalueAxioms`, `orbitBasinOfAttraction`,
  `orbitBasinOfAttraction_isOpen`, `orbitBasinOfAttraction_disjoint`,
  `not_continuousOn_of_two_attractive_fixedPoints`, `not_continuousOn_of_axioms_with_diag_fixed`,
  `not_continuousOn_of_axioms_with_homotopic_id`.

## Formalization Notes

- `paper2.tex`, Section 5, Theorem 1
  (`\label{must-be-discontinuous}`, lines 380–383): the literal statement omits a hypothesis
  ruling out constant/degree-zero maps collapsing each non-scalar orthogonal similarity orbit onto
  a single sorted diagonal fixed point (`spectralSortMap2` in
  `exists_continuous_axiomsOneToFive_counterexample` is continuous and satisfies Axioms 1–5), and
  requires Lyapunov stability (or diagonal fixed-point preservation) in the single-fixed-point
  branch; both sharp repairs are formalized in `not_continuousOn_of_axioms_with_diag_fixed` and
  `not_continuousOn_of_axioms_with_homotopic_id`.
-/

public section

open scoped Matrix
open Function Set Topology

namespace Papers.arxiv_2204_00383

/-! ### 1. Axioms 1–5 for iterative eigenvalue algorithms (Section 5, lines 356–368) -/

section Axioms

/-- A matrix `X` is an *attractive fixed point* of `f` on its orthogonal similarity orbit
`OrthogonalOrbit X` (Axiom 5, line 367) if `f X = X` and its basin of attraction in
`OrthogonalOrbit X` is a neighborhood of `X` in `OrthogonalOrbit X`. -/
def IsAttractiveFixedPointOnOrbit {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  f X = X ∧ {Y : OrthogonalOrbit X | Filter.Tendsto (fun k ↦ f^[k] Y.1) Filter.atTop (nhds X)} ∈
    nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X)

/-- Definitional unfolding of `IsAttractiveFixedPointOnOrbit`. -/
theorem isAttractiveFixedPointOnOrbit_def {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsAttractiveFixedPointOnOrbit f X ↔
      f X = X ∧ {Y : OrthogonalOrbit X | Filter.Tendsto (fun k ↦ f^[k] Y.1) Filter.atTop (nhds X)} ∈
        nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X) := by
  unfold IsAttractiveFixedPointOnOrbit; rfl

/-- Characterization of `IsAttractiveFixedPointOnOrbit`. -/
theorem isAttractiveFixedPointOnOrbit_iff {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    IsAttractiveFixedPointOnOrbit f X ↔
      f X = X ∧ {Y : OrthogonalOrbit X | Filter.Tendsto (fun k ↦ f^[k] Y.1) Filter.atTop (nhds X)} ∈
        nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X) :=
  isAttractiveFixedPointOnOrbit_def f X

/-- Lyapunov stability of `X` under `f` restricted to `OrthogonalOrbit X`: every neighborhood `U`
of `X` in `OrthogonalOrbit X` contains a neighborhood `W` of `X` whose forward iterates remain in
`U` for all `k : ℕ`. -/
def IsLyapunovStableOnOrbit {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ U ∈ nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X),
    ∃ W ∈ nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X),
      ∀ Y ∈ W, ∀ k : ℕ, ∃ hk : f^[k] Y.1 ∈ orthogonalOrbit X,
        (⟨f^[k] Y.1, hk⟩ : OrthogonalOrbit X) ∈ U

/-- Definitional unfolding of `IsLyapunovStableOnOrbit`. -/
theorem isLyapunovStableOnOrbit_def {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStableOnOrbit f X ↔
      ∀ U ∈ nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X),
        ∃ W ∈ nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X),
          ∀ Y ∈ W, ∀ k : ℕ, ∃ hk : f^[k] Y.1 ∈ orthogonalOrbit X,
            (⟨f^[k] Y.1, hk⟩ : OrthogonalOrbit X) ∈ U := by
  unfold IsLyapunovStableOnOrbit; rfl

/-- Characterization of `IsLyapunovStableOnOrbit`. -/
theorem isLyapunovStableOnOrbit_iff {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    IsLyapunovStableOnOrbit f X ↔
      ∀ U ∈ nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X),
        ∃ W ∈ nhds (⟨X, self_mem_orthogonalOrbit X⟩ : OrthogonalOrbit X),
          ∀ Y ∈ W, ∀ k : ℕ, ∃ hk : f^[k] Y.1 ∈ orthogonalOrbit X,
            (⟨f^[k] Y.1, hk⟩ : OrthogonalOrbit X) ∈ U :=
  isLyapunovStableOnOrbit_def f X

/-- Axioms 1–5 for an iterative eigenvalue algorithm `f` over real `n × n` positive-semidefinite
matrices (`paper2.tex`, Section 5, lines 356–368). -/
structure IterativeEigenvalueAxioms {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Axiom 1: `f` maps positive-semidefinite matrices to positive-semidefinite matrices. -/
  maps_posSemidef : ∀ M, M.PosSemidef → (f M).PosSemidef
  /-- Axiom 2: `f M` is orthogonally similar to `M` on the PSD cone. -/
  orthogonallySimilar : ∀ M, M.PosSemidef → OrthogonallySimilar M (f M)
  /-- Axiom 3: every PSD sequence `(f^[k] M)` converges to a PSD fixed point of `f`. -/
  converges_to_fixedPoint : ∀ M, M.PosSemidef →
    ∃ L, L.PosSemidef ∧ f L = L ∧ Filter.Tendsto (fun k ↦ f^[k] M) Filter.atTop (nhds L)
  /-- Axiom 4: every PSD fixed point of `f` is diagonal. -/
  fixedPoint_isDiag : ∀ M, M.PosSemidef → f M = M → M.IsDiag
  /-- Axiom 5: every PSD fixed point of `f` is attractive on its orthogonal similarity orbit. -/
  all_fixedPoints_attractive : ∀ X, X.PosSemidef → f X = X → IsAttractiveFixedPointOnOrbit f X
end Axioms

/-! ### 2. Basins of attraction and connectivity contradiction (lines 396–404) -/
section Basins

private lemma iterate_mem_orthogonalOrbit {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hmap : ∀ A ∈ orthogonalOrbit M, f A ∈ orthogonalOrbit M)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ orthogonalOrbit M) (k : ℕ) :
    f^[k] A ∈ orthogonalOrbit M := by
  induction k with
  | zero => exact hA
  | succ k ih => rw [Function.iterate_succ_apply']; exact hmap _ ih

private lemma orthogonalOrbit_eq_of_mem {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℝ}
    (hMX : X ∈ orthogonalOrbit M) : orthogonalOrbit M = orthogonalOrbit X := by
  have hsim : OrthogonallySimilar M X := mem_orthogonalOrbit_iff.mp hMX
  ext A; simp only [mem_orthogonalOrbit_iff]
  exact ⟨fun hA ↦ hsim.symm.trans hA, fun hA ↦ hsim.trans hA⟩

/-- The basin of attraction of `X : OrthogonalOrbit M` under `f` inside `OrthogonalOrbit M`. -/
def orbitBasinOfAttraction {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (X : OrthogonalOrbit M) : Set (OrthogonalOrbit M) :=
  {Y | Filter.Tendsto (fun k ↦ f^[k] Y.1) Filter.atTop (nhds X.1)}

/-- Definitional unfolding of `orbitBasinOfAttraction`. -/
theorem orbitBasinOfAttraction_def {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (X : OrthogonalOrbit M) :
    orbitBasinOfAttraction f M X =
      {Y | Filter.Tendsto (fun k ↦ f^[k] Y.1) Filter.atTop (nhds X.1)} := by
  unfold orbitBasinOfAttraction; rfl

/-- Membership characterization for `orbitBasinOfAttraction`. -/
@[simp, grind =]
theorem mem_orbitBasinOfAttraction_iff {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {X Y : OrthogonalOrbit M} :
    Y ∈ orbitBasinOfAttraction f M X ↔
      Filter.Tendsto (fun k ↦ f^[k] Y.1) Filter.atTop (nhds X.1) := by
  rw [orbitBasinOfAttraction_def]; rfl

/-- If `f` preserves `orthogonalOrbit M`, is continuous on `orthogonalOrbit M`, and `X.1` is an
attractive fixed point on its orbit, then `orbitBasinOfAttraction f M X` is open in
`OrthogonalOrbit M`. -/
theorem orbitBasinOfAttraction_isOpen {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (X : OrthogonalOrbit M)
    (hmap : ∀ A ∈ orthogonalOrbit M, f A ∈ orthogonalOrbit M)
    (hcont : ContinuousOn f (orthogonalOrbit M))
    (hattr : IsAttractiveFixedPointOnOrbit f X.1) : IsOpen (orbitBasinOfAttraction f M X) := by
  let e : OrthogonalOrbit M ≃ₜ OrthogonalOrbit X.1 :=
    Homeomorph.setCongr (orthogonalOrbit_eq_of_mem X.2)
  have heX : e X = ⟨X.1, self_mem_orthogonalOrbit X.1⟩ := by ext; rfl
  let B_X : Set (OrthogonalOrbit X.1) :=
    {Z | Filter.Tendsto (fun k ↦ f^[k] Z.1) Filter.atTop (nhds X.1)}
  have hBX_nhds : B_X ∈ nhds (e X) := by rw [heX]; exact hattr.2
  have hpre_eq : e ⁻¹' B_X = orbitBasinOfAttraction f M X := by
    ext Y; rw [mem_orbitBasinOfAttraction_iff]; rfl
  have hbasin_nhds_X : orbitBasinOfAttraction f M X ∈ nhds X := by
    rw [← hpre_eq]; exact e.continuous.continuousAt.preimage_mem_nhds hBX_nhds
  let g : OrthogonalOrbit M → OrthogonalOrbit M := fun Z ↦ ⟨f Z.1, hmap Z.1 Z.2⟩
  have hg_cont : Continuous g := hcont.domRestrict.subtype_mk _
  have hg_iter : ∀ (k : ℕ) (Z : OrthogonalOrbit M), (g^[k] Z).1 = f^[k] Z.1 := fun k ↦ by
    induction k with
    | zero => intro Z; rfl
    | succ k ih =>
      intro Z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg f (ih Z)
  rw [isOpen_iff_mem_nhds]; intro Y hY
  have htend_Y : Filter.Tendsto (fun k ↦ g^[k] Y) Filter.atTop (nhds X) := by
    rw [tendsto_subtype_rng]; simp only [hg_iter]; exact mem_orbitBasinOfAttraction_iff.mp hY
  have hint_nhds : interior (orbitBasinOfAttraction f M X) ∈ nhds X :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hbasin_nhds_X)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend_Y.eventually hint_nhds)
  have hpre_nhds : (g^[K]) ⁻¹' interior (orbitBasinOfAttraction f M X) ∈ nhds Y :=
    (hg_cont.iterate K).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hK K le_rfl))
  refine Filter.mem_of_superset hpre_nhds fun Z hZ ↦ ?_
  rw [mem_orbitBasinOfAttraction_iff, ← Filter.tendsto_add_atTop_iff_nat K]
  simpa only [Function.iterate_add_apply, ← hg_iter K Z] using
    mem_orbitBasinOfAttraction_iff.mp (interior_subset hZ)

/-- Distinct points in `OrthogonalOrbit M` have disjoint basins of attraction. -/
theorem orbitBasinOfAttraction_disjoint {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) {X₁ X₂ : OrthogonalOrbit M} (hX : X₁ ≠ X₂) :
    Disjoint (orbitBasinOfAttraction f M X₁) (orbitBasinOfAttraction f M X₂) := by
  rw [Set.disjoint_left]; intro Y hY₁ hY₂
  exact hX (Subtype.ext (tendsto_nhds_unique
    (mem_orbitBasinOfAttraction_iff.mp hY₁) (mem_orbitBasinOfAttraction_iff.mp hY₂)))

/-- **Two-fixed-point discontinuity obstruction** (`paper2.tex`, lines 396–404): if `f` satisfies
`IterativeEigenvalueAxioms` and possesses at least two distinct fixed points `X₁ ≠ X₂` in
`orthogonalOrbit M` for a PSD matrix `M`, then `f` cannot be continuous on the PSD cone. -/
theorem not_continuousOn_of_two_attractive_fixedPoints {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hax : IterativeEigenvalueAxioms f)
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℝ}
    (hX₁ : X₁ ∈ orthogonalOrbit M) (hX₂ : X₂ ∈ orthogonalOrbit M)
    (hne : X₁ ≠ X₂) (hfix₁ : f X₁ = X₁) (hfix₂ : f X₂ = X₂) :
    ¬ ContinuousOn f {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} := by
  intro hcont
  have hcont_orbit : ContinuousOn f (orthogonalOrbit M) :=
    hcont.mono fun _ hA ↦ (mem_orthogonalOrbit_iff.mp hA).posSemidef hM
  have hmap : ∀ A ∈ orthogonalOrbit M, f A ∈ orthogonalOrbit M := fun A hA ↦
    mem_orthogonalOrbit_iff.mpr ((mem_orthogonalOrbit_iff.mp hA).trans
      (hax.orthogonallySimilar A ((mem_orthogonalOrbit_iff.mp hA).posSemidef hM)))
  let x₁ : OrthogonalOrbit M := ⟨X₁, hX₁⟩
  let x₂ : OrthogonalOrbit M := ⟨X₂, hX₂⟩
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hU₁_open : IsOpen (orbitBasinOfAttraction f M x₁) :=
    orbitBasinOfAttraction_isOpen x₁ hmap hcont_orbit
      (hax.all_fixedPoints_attractive X₁ ((mem_orthogonalOrbit_iff.mp hX₁).posSemidef hM) hfix₁)
  let W : Set (OrthogonalOrbit M) :=
    ⋃ (X : OrthogonalOrbit M) (_ : f X.1 = X.1 ∧ X ≠ x₁), orbitBasinOfAttraction f M X
  have hW_open : IsOpen W := isOpen_iUnion fun X ↦ isOpen_iUnion fun hX ↦
    orbitBasinOfAttraction_isOpen X hmap hcont_orbit
      (hax.all_fixedPoints_attractive X.1 ((mem_orthogonalOrbit_iff.mp X.2).posSemidef hM) hX.1)
  have hfix_mem : ∀ x : OrthogonalOrbit M, f x.1 = x.1 → x ∈ orbitBasinOfAttraction f M x := by
    intro x hfx
    have hiter : ∀ k : ℕ, f^[k] x.1 = x.1 := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hfx
    simp only [mem_orbitBasinOfAttraction_iff, hiter]; exact tendsto_const_nhds
  have hx₁_mem : x₁ ∈ orbitBasinOfAttraction f M x₁ := hfix_mem x₁ hfix₁
  have hx₂_mem : x₂ ∈ W :=
    Set.mem_iUnion.mpr ⟨x₂, Set.mem_iUnion.mpr ⟨⟨hfix₂, hx₁₂.symm⟩, hfix_mem x₂ hfix₂⟩⟩
  have hdisj : Disjoint (orbitBasinOfAttraction f M x₁) W := by
    rw [Set.disjoint_left]; intro Y hY₁ hYW
    obtain ⟨X, hXW⟩ := Set.mem_iUnion.mp hYW
    obtain ⟨⟨_, hXne⟩, hYX⟩ := Set.mem_iUnion.mp hXW
    exact (Set.disjoint_left.mp (orbitBasinOfAttraction_disjoint f M hXne.symm)) hY₁ hYX
  have huniv : orbitBasinOfAttraction f M x₁ ∪ W = Set.univ := by
    ext Y; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨L, _, hL_fix, hL_tend⟩ :=
      hax.converges_to_fixedPoint Y.1 ((mem_orthogonalOrbit_iff.mp Y.2).posSemidef hM)
    have hL_mem : L ∈ orthogonalOrbit M :=
      (isClosed_orthogonalOrbit M).mem_of_tendsto hL_tend
        (Filter.Eventually.of_forall fun k ↦ iterate_mem_orthogonalOrbit hmap Y.2 k)
    let xL : OrthogonalOrbit M := ⟨L, hL_mem⟩
    by_cases hLx₁ : xL = x₁
    · exact Or.inl (hLx₁ ▸ hL_tend)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨xL, Set.mem_iUnion.mpr ⟨⟨hL_fix, hLx₁⟩, hL_tend⟩⟩)
  have hclopen : IsClopen (orbitBasinOfAttraction f M x₁) := by
    refine ⟨?_, hU₁_open⟩
    have hcompl : (orbitBasinOfAttraction f M x₁)ᶜ = W := by
      ext Y; simp only [Set.mem_compl_iff]
      refine ⟨fun hnot ↦ ?_, fun hYW hY₁ ↦ Set.disjoint_left.mp hdisj hY₁ hYW⟩
      exact (show Y ∈ orbitBasinOfAttraction f M x₁ ∪ W by rw [huniv]; trivial).resolve_left hnot
    rw [← isOpen_compl_iff, hcompl]; exact hW_open
  have : ConnectedSpace (OrthogonalOrbit M) := connectedSpace_orthogonalOrbit hM.isHermitian
  rcases isClopen_iff.mp hclopen with hemp | hall
  · rw [hemp] at hx₁_mem; exact Set.notMem_empty x₁ hx₁_mem
  · exact Set.disjoint_left.mp hdisj (by rw [hall]; trivial) hx₂_mem
end Basins

/-! ### 3. Local Cayley contraction and sharp repairs of Theorem 1 -/
section TheoremOneRepairs

/-- **Sharp repair 1 of Theorem 1** (`\label{must-be-discontinuous}`, `paper2.tex`, lines 380–383):
in any dimension `2 ≤ n`, any algorithm `f` satisfying Axioms 1–5 that fixes all PSD diagonal
matrices (such as QR or Cholesky/LR) must have discontinuities on the PSD cone. -/
theorem not_continuousOn_of_axioms_with_diag_fixed {n : ℕ} (hn : 2 ≤ n)
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hax : IterativeEigenvalueAxioms f)
    (hdiag_fix : ∀ D : Matrix (Fin n) (Fin n) ℝ, D.PosSemidef → D.IsDiag → f D = D) :
    ¬ ContinuousOn f {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₁0 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let d : Fin n → ℝ := fun i ↦ if i = i₀ then 2 else 1
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hM : M.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    dsimp only [d]; split_ifs <;> norm_num
  have hnonscalar : ∀ c : ℝ, M ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc i₀) i₀; have h1 := congrFun (congrFun hc i₁) i₁
    simp only [M, d, Matrix.diagonal_apply_eq, ↓reduceIte, hi₁0, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0 h1
    linarith
  obtain ⟨D₁, D₂, hD₁_diag, hD₂_diag, hD₁₂, hsim₁, hsim₂, _⟩ :=
    exists_two_diag_orthogonallySimilar hM.isHermitian hnonscalar
  exact not_continuousOn_of_two_attractive_fixedPoints hM hax
    (mem_orthogonalOrbit_iff.mpr hsim₁) (mem_orthogonalOrbit_iff.mpr hsim₂) hD₁₂
    (hdiag_fix D₁ (hsim₁.posSemidef hM) hD₁_diag)
    (hdiag_fix D₂ (hsim₂.posSemidef hM) hD₂_diag)

/-- Continuous self-map of `OrthogonalOrbit M` induced by an iteration map `f` satisfying
`IterativeEigenvalueAxioms f` and continuous on the PSD cone. -/
def orbitSelfMap {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hax : IterativeEigenvalueAxioms f)
    (hcont : ContinuousOn f {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef}) :
    C(OrthogonalOrbit M, OrthogonalOrbit M) where
  toFun Y := ⟨f Y.1, mem_orthogonalOrbit_iff.mpr ((mem_orthogonalOrbit_iff.mp Y.2).trans
    (hax.orthogonallySimilar Y.1 ((mem_orthogonalOrbit_iff.mp Y.2).posSemidef hM)))⟩
  continuous_toFun :=
    (hcont.mono fun _ hA ↦ (mem_orthogonalOrbit_iff.mp hA).posSemidef hM).domRestrict.subtype_mk _

/-- Pointwise evaluation of `orbitSelfMap`. -/
@[simp]
theorem orbitSelfMap_apply {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hax : IterativeEigenvalueAxioms f)
    (hcont : ContinuousOn f {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef})
    (Y : OrthogonalOrbit M) : (orbitSelfMap f hM hax hcont Y).1 = f Y.1 := by
  unfold orbitSelfMap; rfl

private lemma orbitSelfMap_iterate_val {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hax : IterativeEigenvalueAxioms f)
    (hcont : ContinuousOn f {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef})
    (k : ℕ) (Y : OrthogonalOrbit M) : ((orbitSelfMap f hM hax hcont)^[k] Y).1 = f^[k] Y.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', orbitSelfMap_apply]
    exact congrArg f ih

private lemma continuousMap_iterate_homotopic_id {X : Type*} [TopologicalSpace X]
    {g : C(X, X)} (hg : g.Homotopic (ContinuousMap.id X)) (k : ℕ) :
    (⟨g^[k], g.continuous.iterate k⟩ : C(X, X)).Homotopic (ContinuousMap.id X) := by
  obtain ⟨H⟩ := hg; induction k with
  | zero => exact ⟨ContinuousMap.Homotopy.refl _⟩
  | succ k ih =>
    obtain ⟨Hih⟩ := ih
    refine ⟨⟨⟨fun p : unitInterval × X ↦ H (p.1, Hih (p.1, p.2)),
      H.continuous.comp (continuous_fst.prodMk
        (Hih.continuous.comp (continuous_fst.prodMk continuous_snd)))⟩,
      fun x ↦ ?_, fun x ↦ by simp⟩⟩
    simp only [ContinuousMap.coe_mk, Hih.apply_zero, H.apply_zero]
    exact (Function.iterate_succ_apply' g k x).symm.trans (Function.iterate_succ_apply g k x)

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrix_inv_of_det_ne_zero {n : ℕ} {α : Type*} [TopologicalSpace α]
    {B : α → Matrix (Fin n) (Fin n) ℝ} (hB : Continuous B) (hdet : ∀ x : α, (B x).det ≠ 0) :
    Continuous (fun x ↦ (B x)⁻¹) := by
  have hinv_eq : (fun x ↦ (B x)⁻¹) = fun x ↦ (B x).det⁻¹ • (B x).adjugate := by
    ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]; exact ((hB.matrix_det).inv₀ hdet).smul hB.matrix_adjugate
private lemma continuous_matrix_mul_fun {l m n : ℕ} {α : Type*} [TopologicalSpace α]
    {A : α → Matrix (Fin l) (Fin m) ℝ} {B : α → Matrix (Fin m) (Fin n) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ A x * B x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuous_sum_finset Finset.univ fun k _ ↦
    ((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hB))
private noncomputable def cayleySkew {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 - Q) * (1 + Q)⁻¹
private lemma cayleySkew_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hdet : (1 + Q).det ≠ 0) :
    (cayleySkew Q)ᵀ = -cayleySkew Q := by
  have hdet' : (1 + Qᵀ).det ≠ 0 := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_add, Matrix.det_transpose]; exact hdet
  have hR1 : (1 + Q) * (1 + Q)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hL1 : (1 + Q)⁻¹ * (1 + Q) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hR2 : (1 + Qᵀ) * (1 + Qᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet')
  have hL2 : (1 + Qᵀ)⁻¹ * (1 + Qᵀ) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet')
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have htr_eq : (cayleySkew Q)ᵀ = (1 + Qᵀ)⁻¹ * (1 - Qᵀ) := by
    dsimp only [cayleySkew]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
      Matrix.transpose_sub, Matrix.transpose_one]
  have hsum_mid : (1 + Qᵀ) * ((1 + Qᵀ)⁻¹ * (1 - Qᵀ) + (1 - Q) * (1 + Q)⁻¹) * (1 + Q) = 0 := by
    have h1 : (1 + Qᵀ) * ((1 + Qᵀ)⁻¹ * (1 - Qᵀ)) * (1 + Q) = (1 - Qᵀ) * (1 + Q) := by
      rw [← Matrix.mul_assoc (1 + Qᵀ), hR2, Matrix.one_mul]
    have h2 : (1 + Qᵀ) * ((1 - Q) * (1 + Q)⁻¹) * (1 + Q) = (1 + Qᵀ) * (1 - Q) := by
      rw [Matrix.mul_assoc (1 + Qᵀ), Matrix.mul_assoc (1 - Q), hL1, Matrix.mul_one]
    rw [Matrix.mul_add (1 + Qᵀ), Matrix.add_mul, h1, h2]; noncomm_ring [hQtQ]
  have hsum_zero : (cayleySkew Q)ᵀ + cayleySkew Q = 0 := by
    rw [htr_eq]; dsimp only [cayleySkew]
    have hid : (1 + Qᵀ)⁻¹ * (1 - Qᵀ) + (1 - Q) * (1 + Q)⁻¹ =
        (1 + Qᵀ)⁻¹ * ((1 + Qᵀ) * ((1 + Qᵀ)⁻¹ * (1 - Qᵀ) + (1 - Q) * (1 + Q)⁻¹) *
          (1 + Q)) * (1 + Q)⁻¹ := by
      calc (1 + Qᵀ)⁻¹ * (1 - Qᵀ) + (1 - Q) * (1 + Q)⁻¹
          = 1 * ((1 + Qᵀ)⁻¹ * (1 - Qᵀ) + (1 - Q) * (1 + Q)⁻¹) * 1 := by
              rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((1 + Qᵀ)⁻¹ * (1 + Qᵀ)) * ((1 + Qᵀ)⁻¹ * (1 - Qᵀ) + (1 - Q) * (1 + Q)⁻¹) *
              ((1 + Q) * (1 + Q)⁻¹) := by rw [hL2, hR1]
        _ = (1 + Qᵀ)⁻¹ * ((1 + Qᵀ) * ((1 + Qᵀ)⁻¹ * (1 - Qᵀ) + (1 - Q) * (1 + Q)⁻¹) *
              (1 + Q)) * (1 + Q)⁻¹ := by simp only [Matrix.mul_assoc]
    rw [hid, hsum_mid, Matrix.mul_zero, Matrix.zero_mul]
  exact eq_neg_of_add_eq_zero_left hsum_zero
private lemma isUnit_one_add_smul_of_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (s : ℝ) : IsUnit (1 + s • A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro v w hvw
  have h0 : (1 + s • A) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  suffices hsub : v - w = 0 from sub_eq_zero.mp hsub
  set u := v - w
  have hu : u + s • (A *ᵥ u) = 0 := by
    simpa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using h0
  have hskew_dot : (A *ᵥ u) ⬝ᵥ u = 0 := by
    have h1 : u ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ u) ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm] at h1; linarith
  have hnorm_sq : u ⬝ᵥ u = 0 := by
    have hdot := congrArg (fun z : Fin n → ℝ ↦ u ⬝ᵥ z) hu
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm u (A *ᵥ u),
      hskew_dot, mul_zero, add_zero, dotProduct_zero] at hdot; exact hdot
  exact dotProduct_self_eq_zero.mp hnorm_sq
private noncomputable def invCayley {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 - s • A) * (1 + s • A)⁻¹
private lemma invCayley_mem_orthogonalGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (s : ℝ) : invCayley A s ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hdet1 : (1 + s • A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_smul_of_skew hA s)).ne_zero
  have hdet2 : (1 - s • A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (by simpa [sub_eq_add_neg, neg_smul] using isUnit_one_add_smul_of_skew hA (-s))).ne_zero
  have hcomm : (1 + s • A) * (1 - s • A) = (1 - s • A) * (1 + s • A) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]; abel
  have htr1 : (1 + s • A)ᵀ = 1 - s • A := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hA, smul_neg,
      sub_eq_add_neg]
  have htr2 : (1 - s • A)ᵀ = 1 + s • A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hA, smul_neg,
      sub_neg_eq_add]
  dsimp only [invCayley]
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, htr1, htr2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 + s • A), hcomm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet1), Matrix.mul_one,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet2)]
private lemma invCayley_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    invCayley A 0 = 1 := by simp [invCayley]
private lemma invCayley_cayleySkew_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hdet : (1 + Q).det ≠ 0) :
    invCayley (cayleySkew Q) 1 = Q := by
  let A := cayleySkew Q
  have hR : (1 + Q) * (1 + Q)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have h1A : 1 + A = ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 + Q)⁻¹ := by
    rw [show 1 + A = ((1 + Q) + (1 - Q)) * (1 + Q)⁻¹ by
      dsimp only [A, cayleySkew]; rw [Matrix.add_mul, hR]]
    congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have h1subA : 1 - A = ((2 : ℝ) • Q) * (1 + Q)⁻¹ := by
    have hdiff : ((1 + Q) - (1 - Q)) * (1 + Q)⁻¹ = 1 - A := by
      dsimp only [A, cayleySkew]; rw [Matrix.sub_mul, hR]
    rw [← hdiff]; congr 1; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdetA : (1 + A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (by
      simpa [A, one_smul] using
        isUnit_one_add_smul_of_skew (cayleySkew_transpose hQ hdet) 1)).ne_zero
  have hmul : invCayley A 1 * (1 + A) = Q * (1 + A) := by
    dsimp only [invCayley]
    rw [one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA),
      Matrix.mul_one, h1subA, h1A]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
  rw [show invCayley A 1 = (invCayley A 1 * (1 + A)) * (1 + A)⁻¹ by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetA), Matrix.mul_one],
    hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetA), Matrix.mul_one]
private noncomputable def eigSpecProj {n : ℕ} (Λ : Finset ℝ) (lam : ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((Λ.erase lam).toList.map fun μ ↦ (lam - μ)⁻¹ • (Y - μ • 1)).prod
private lemma continuous_eigSpecProj {n : ℕ} (Λ : Finset ℝ) (lam : ℝ) :
    Continuous (eigSpecProj Λ lam : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  unfold eigSpecProj; generalize (Λ.erase lam).toList = l; induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((continuous_const (y := (lam - a)⁻¹)).smul (continuous_id.sub continuous_const)).mul ih
private lemma eigSpecProj_conj {n : ℕ} (Λ : Finset ℝ) (lam : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    eigSpecProj Λ lam (Qᵀ * Y * Q) = Qᵀ * eigSpecProj Λ lam Y * Q := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  unfold eigSpecProj; generalize (Λ.erase lam).toList = l; induction l with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.mul_one]; exact hQtQ.symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hfac : (lam - a)⁻¹ • (Qᵀ * Y * Q - a • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        Qᵀ * ((lam - a)⁻¹ • (Y - a • 1)) * Q := by
      have hid : Qᵀ * (a • (1 : Matrix (Fin n) (Fin n) ℝ)) * Q = a • 1 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQtQ]
      conv_lhs => rw [← hid]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [hfac, ih]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q, hQQ, Matrix.one_mul]
private lemma eigSpecProj_diagonal {n : ℕ} (d : Fin n → ℝ) (j : Fin n) :
    eigSpecProj (Finset.univ.image d) (d j) (Matrix.diagonal d) =
      Matrix.diagonal (fun i : Fin n ↦ if d i = d j then 1 else 0) := by
  have hprod : ∀ l : List ℝ,
      (l.map fun μ ↦ (d j - μ)⁻¹ • (Matrix.diagonal d - μ • (1 : Matrix (Fin n) (Fin n) ℝ))).prod =
        Matrix.diagonal (fun i : Fin n ↦ (l.map fun μ ↦ (d j - μ)⁻¹ * (d i - μ)).prod) := by
    intro l; induction l with
    | nil => ext a b; by_cases hab : a = b <;> simp [hab]
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hdiag : (d j - a)⁻¹ • (Matrix.diagonal d - a • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          Matrix.diagonal (fun i : Fin n ↦ (d j - a)⁻¹ * (d i - a)) := by
        ext r s; by_cases hrs : r = s <;> simp [hrs]
      rw [hdiag, Matrix.diagonal_mul_diagonal]
  unfold eigSpecProj; rw [hprod]; congr 1; ext i
  by_cases hij : d i = d j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim]; refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hx
    rw [hij, inv_mul_cancel₀ (sub_ne_zero.mpr
      (Ne.symm (Finset.ne_of_mem_erase (Finset.mem_toList.mp hμ))))]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨d i, Finset.mem_toList.mpr
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩), by simp⟩)
private noncomputable def eigCols {n : ℕ} (d : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ eigSpecProj (Finset.univ.image d) (d j) Y i j
private lemma continuous_eigCols {n : ℕ} (d : Fin n → ℝ) :
    Continuous (eigCols d : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [eigCols, Matrix.of_apply]
  exact (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_eigSpecProj (Finset.univ.image d) (d j)))
private lemma eigCols_diagonal {n : ℕ} (d : Fin n → ℝ) : eigCols d (Matrix.diagonal d) = 1 := by
  ext i j; simp only [eigCols, Matrix.of_apply, eigSpecProj_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]; by_cases hij : i = j <;> simp [hij]

private lemma eigCols_mulVec_col {n : ℕ} {d : Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    let Y := Qᵀ * Matrix.diagonal d * Q
    Y *ᵥ (fun i ↦ eigCols d Y i j) = d j • (fun i ↦ eigCols d Y i j) := by
  intro Y; have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hdiag_eig : Matrix.diagonal d * eigSpecProj (Finset.univ.image d) (d j)
      (Matrix.diagonal d) = d j • eigSpecProj (Finset.univ.image d) (d j) (Matrix.diagonal d) := by
    rw [eigSpecProj_diagonal, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      split_ifs with h <;> simp [h]
    · simp [hab]
  have hmat_eig : Y * eigSpecProj (Finset.univ.image d) (d j) Y =
      d j • eigSpecProj (Finset.univ.image d) (d j) Y := by
    dsimp only [Y]; rw [eigSpecProj_conj _ _ hQ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q, hQQ, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d),
      hdiag_eig]; simp only [Matrix.smul_mul, Matrix.mul_smul]
  ext i; simpa [eigCols, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    congrFun (congrFun hmat_eig i) j

private noncomputable def gsColVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ)
  | 0 => fun i ↦ if h : 0 < n then W i ⟨0, h⟩ else 0
  | k + 1 =>
    if hk : k + 1 < n then
      (fun i ↦ W i ⟨k + 1, hk⟩) -
        ∑ j : Finset.range (k + 1),
          (let u := (Real.sqrt (gsColVec W j.1 ⬝ᵥ gsColVec W j.1))⁻¹ • gsColVec W j.1
           (u ⬝ᵥ (fun i ↦ W i ⟨k + 1, hk⟩)) • u)
    else 0
termination_by k => k
decreasing_by exact Finset.mem_range.mp j.2

private noncomputable def gsColUnit {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Fin n → ℝ :=
  (Real.sqrt (gsColVec W k ⬝ᵥ gsColVec W k))⁻¹ • gsColVec W k

private lemma gsColVec_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k < n) :
    gsColVec W k = (fun i ↦ W i ⟨k, hk⟩) -
      ∑ j ∈ Finset.range k, (gsColUnit W j ⬝ᵥ (fun i ↦ W i ⟨k, hk⟩)) • gsColUnit W j := by
  cases k with
  | zero => rw [gsColVec]; simp [hk]
  | succ k => rw [gsColVec]; split_ifs; rw [← Finset.sum_attach (Finset.range (k + 1))]; rfl

private lemma gsColUnit_props {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hdet : W.det ≠ 0) :
    ∀ k : ℕ, ∀ hk : k < n,
      (∃ c : Fin n → ℝ, c ⟨k, hk⟩ = 1 ∧ (∀ l : Fin n, k < (l : ℕ) → c l = 0) ∧
        W *ᵥ c = gsColVec W k) ∧
      gsColVec W k ≠ 0 ∧ gsColUnit W k ⬝ᵥ gsColUnit W k = 1 ∧
      ∀ j : ℕ, j < k → gsColUnit W j ⬝ᵥ gsColUnit W k = 0 := by
  have hlin : Function.Injective W.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hex_c : ∃ c : Fin n → ℝ, c ⟨k, hk⟩ = 1 ∧ (∀ l : Fin n, k < (l : ℕ) → c l = 0) ∧
        W *ᵥ c = gsColVec W k := by
      choose c_j _ hcj_hi hcj_eq using fun j : Finset.range k ↦
        (ih j.1 (Finset.mem_range.mp j.2) (Nat.lt_trans (Finset.mem_range.mp j.2) hk)).1
      let α : Finset.range k → ℝ := fun j ↦ (gsColUnit W j.1 ⬝ᵥ (fun i ↦ W i ⟨k, hk⟩)) *
        (Real.sqrt (gsColVec W j.1 ⬝ᵥ gsColVec W j.1))⁻¹
      let c : Fin n → ℝ := Pi.single ⟨k, hk⟩ 1 - ∑ j : Finset.range k, α j • c_j j
      refine ⟨c, ?_, ?_, ?_⟩
      · have hsum0 : (∑ j : Finset.range k, α j • c_j j) ⟨k, hk⟩ = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [hcj_hi j ⟨k, hk⟩ (Finset.mem_range.mp j.2), mul_zero]
        dsimp only [c]; rw [Pi.sub_apply, hsum0, sub_zero, Pi.single_eq_same]
      · intro l hl
        have hsum0 : (∑ j : Finset.range k, α j • c_j j) l = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hjk := Finset.mem_range.mp j.2; rw [hcj_hi j l (by omega), mul_zero]
        dsimp only [c]; rw [Pi.sub_apply, hsum0, sub_zero,
          Pi.single_eq_of_ne (fun h ↦ Nat.ne_of_gt hl (congrArg Fin.val h))]
      · rw [gsColVec_eq W k hk]; ext r
        have hcol1 : (W *ᵥ Pi.single ⟨k, hk⟩ (1 : ℝ)) r = W r ⟨k, hk⟩ := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        dsimp only [c]; rw [Pi.sub_apply, Matrix.mulVec_sub, Pi.sub_apply, hcol1,
          ← Finset.sum_attach (Finset.range k)]
        congr 1; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcj_eq j]; simp only [α, gsColUnit, Pi.smul_apply, smul_eq_mul]; ring
    rcases hex_c with ⟨c, hck, hc_hi, hc_eq⟩
    have hv_ne : gsColVec W k ≠ 0 := fun hv0 ↦ one_ne_zero (hck ▸
      congrFun (hlin ((hc_eq.trans hv0).trans (Matrix.mulVec_zero W).symm)) ⟨k, hk⟩)
    have hdot_pos : 0 < gsColVec W k ⬝ᵥ gsColVec W k :=
      lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg (gsColVec W k))
        (Ne.symm fun h ↦ hv_ne (dotProduct_self_eq_zero.mp h))
    have hu_norm : gsColUnit W k ⬝ᵥ gsColUnit W k = 1 := by
      dsimp only [gsColUnit]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hdot_pos.le, inv_mul_cancel₀ hdot_pos.ne']
    have hu_orth : ∀ j : ℕ, j < k → gsColUnit W j ⬝ᵥ gsColUnit W k = 0 := by
      intro j hj; obtain ⟨_, _, hju_norm, hju_orth⟩ := ih j hj (by omega)
      have hv_orth : gsColUnit W j ⬝ᵥ gsColVec W k = 0 := by
        rw [gsColVec_eq W k hk, dotProduct_sub, dotProduct_sum]
        have hdiag : ∑ x ∈ Finset.range k,
            gsColUnit W j ⬝ᵥ ((gsColUnit W x ⬝ᵥ (fun i ↦ W i ⟨k, hk⟩)) • gsColUnit W x) =
            gsColUnit W j ⬝ᵥ (fun i ↦ W i ⟨k, hk⟩) := by
          refine (Finset.sum_eq_single j (fun x hx hxj ↦ ?_)
            (fun h ↦ (h (Finset.mem_range.mpr hj)).elim)).trans ?_
          · rw [dotProduct_smul, smul_eq_mul]
            have h0 : gsColUnit W j ⬝ᵥ gsColUnit W x = 0 := by
              rcases lt_trichotomy j x with hlt | rfl | hgt
              · exact (ih x (Finset.mem_range.mp hx)
                  (Nat.lt_trans (Finset.mem_range.mp hx) hk)).2.2.2 j hlt
              · exact (hxj rfl).elim
              · rw [dotProduct_comm]; exact hju_orth x hgt
            rw [h0, mul_zero]
          · rw [dotProduct_smul, smul_eq_mul, hju_norm, mul_one]
        linarith
      change gsColUnit W j ⬝ᵥ ((Real.sqrt (gsColVec W k ⬝ᵥ gsColVec W k))⁻¹ • gsColVec W k) = 0
      rw [dotProduct_smul, smul_eq_mul, hv_orth, mul_zero]
    exact ⟨⟨c, hck, hc_hi, hc_eq⟩, hv_ne, hu_norm, hu_orth⟩

private lemma gsColUnit_eig {n : ℕ} {Y W : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hY : Y.IsHermitian) (hW_eig : ∀ r : Fin n, Y *ᵥ (fun i ↦ W i r) = d r • (fun i ↦ W i r))
    (k : ℕ) (hk : k < n) : Y *ᵥ gsColUnit W k = d ⟨k, hk⟩ • gsColUnit W k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  have hv_eig : Y *ᵥ gsColVec W k = d ⟨k, hk⟩ • gsColVec W k := by
    rw [gsColVec_eq W k hk, Matrix.mulVec_sub, hW_eig ⟨k, hk⟩, Matrix.mulVec_sum,
      smul_sub, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hj_lt_n : j < n := Nat.lt_trans hjlt hk
    by_cases hdeq : d ⟨j, hj_lt_n⟩ = d ⟨k, hk⟩
    · rw [Matrix.mulVec_smul, ih j hjlt hj_lt_n, hdeq, smul_comm]
    · have horth : gsColUnit W j ⬝ᵥ (fun i ↦ W i ⟨k, hk⟩) = 0 := by
        have h1 : (Y *ᵥ gsColUnit W j) ⬝ᵥ (fun i ↦ W i ⟨k, hk⟩) =
            gsColUnit W j ⬝ᵥ (Y *ᵥ (fun i ↦ W i ⟨k, hk⟩)) := by
          have hYt : Yᵀ = Y := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hY.eq
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hYt]
        rw [ih j hjlt hj_lt_n, hW_eig ⟨k, hk⟩, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul] at h1
        exact (mul_eq_zero.mp (by linarith : (d ⟨j, hj_lt_n⟩ - d ⟨k, hk⟩) *
          (gsColUnit W j ⬝ᵥ (fun i ↦ W i ⟨k, hk⟩)) = 0)).resolve_left (sub_ne_zero.mpr hdeq)
      simp [horth]
  rw [gsColUnit, Matrix.mulVec_smul, hv_eig, smul_comm]

private lemma gsColUnit_one {n : ℕ} :
    ∀ k : ℕ, ∀ hk : k < n, gsColUnit (1 : Matrix (Fin n) (Fin n) ℝ) k = Pi.single ⟨k, hk⟩ 1 := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro hk
  have hv : gsColVec (1 : Matrix (Fin n) (Fin n) ℝ) k = Pi.single ⟨k, hk⟩ 1 := by
    rw [gsColVec_eq _ k hk]
    have hcol : (fun i : Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i ⟨k, hk⟩) =
        Pi.single ⟨k, hk⟩ 1 := by ext i; simp [Matrix.one_apply, Pi.single_apply]
    have hsum0 : ∑ j ∈ Finset.range k,
        (gsColUnit (1 : Matrix (Fin n) (Fin n) ℝ) j ⬝ᵥ Pi.single ⟨k, hk⟩ (1 : ℝ)) •
          gsColUnit (1 : Matrix (Fin n) (Fin n) ℝ) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hj_lt_n : j < n := Nat.lt_trans hjlt hk
      rw [ih j hjlt hj_lt_n]
      simp [Fin.ne_of_lt (a := (⟨j, hj_lt_n⟩ : Fin n)) (b := ⟨k, hk⟩) hjlt]
    rw [hcol, hsum0, sub_zero]
  dsimp only [gsColUnit]; rw [hv]; simp

private lemma continuousOn_gsColUnit {n : ℕ} {α : Type*} [TopologicalSpace α]
    {W : α → Matrix (Fin n) (Fin n) ℝ} {U : Set α}
    (hW : ContinuousOn W U) (hdet : ∀ x ∈ U, (W x).det ≠ 0) :
    ∀ k : ℕ, ∀ _hk : k < n, ContinuousOn (fun x ↦ gsColUnit (W x) k) U := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro hk
  have hW_entry : ∀ (r : Fin n) (c : Fin n), ContinuousOn (fun x ↦ W x r c) U := fun r c ↦
    (continuous_apply c).comp_continuousOn ((continuous_apply r).comp_continuousOn hW)
  have hv_cont : ContinuousOn (fun x ↦ gsColVec (W x) k) U := by
    rw [continuousOn_pi]; intro i
    have hfn : (fun x ↦ gsColVec (W x) k i) = fun x ↦ W x i ⟨k, hk⟩ -
        ∑ j ∈ Finset.range k,
          (∑ r : Fin n, gsColUnit (W x) j r * W x r ⟨k, hk⟩) * gsColUnit (W x) j i := by
      ext x; rw [gsColVec_eq (W x) k hk]; simp [dotProduct]
    rw [hfn]
    refine ContinuousOn.sub (hW_entry i ⟨k, hk⟩) (continuousOn_sum_finset _ fun j hj ↦ ?_)
    have hj_cont := ih j (Finset.mem_range.mp hj) (by have := Finset.mem_range.mp hj; omega)
    exact (continuousOn_sum_finset _ fun r _ ↦
      ((continuous_apply r).comp_continuousOn hj_cont).mul (hW_entry r ⟨k, hk⟩)).mul
      ((continuous_apply i).comp_continuousOn hj_cont)
  have hdot_cont : ContinuousOn (fun x ↦ gsColVec (W x) k ⬝ᵥ gsColVec (W x) k) U := by
    simp only [dotProduct]
    exact continuousOn_sum_finset Finset.univ fun r _ ↦
      ((continuous_apply r).comp_continuousOn hv_cont).mul
        ((continuous_apply r).comp_continuousOn hv_cont)
  have hsqrt_ne : ∀ x ∈ U, Real.sqrt (gsColVec (W x) k ⬝ᵥ gsColVec (W x) k) ≠ 0 := fun x hx ↦
    (Real.sqrt_pos.mpr (lt_of_le_of_ne
      (by simpa using dotProduct_self_star_nonneg (gsColVec (W x) k))
      (Ne.symm fun h ↦ (gsColUnit_props (hdet x hx) k hk).2.1
        (dotProduct_self_eq_zero.mp h)))).ne'
  dsimp only [gsColUnit]; exact (hdot_cont.sqrt.inv₀ hsqrt_ne).smul hv_cont

private noncomputable def localOrthSection {n : ℕ} (d : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ gsColUnit (eigCols d Y) j.1 i

private lemma exists_local_cayley_contraction {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (X₀ : OrthogonalOrbit M) :
    ∃ (V : Set (OrthogonalOrbit M)) (H : C(unitInterval × V, OrthogonalOrbit M)),
      IsOpen V ∧ X₀ ∈ V ∧ (∀ y : V, H (0, y) = y.1) ∧ (∀ y : V, H (1, y) = X₀) := by
  have hX₀_herm : X₀.1.IsHermitian := ((mem_orthogonalOrbit_iff.mp X₀.2).posSemidef hM).isHermitian
  let d : Fin n → ℝ := hX₀_herm.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let U₀ : Matrix (Fin n) (Fin n) ℝ := hX₀_herm.eigenvectorUnitary
  have hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hX₀_herm.eigenvectorUnitary.2
  have hU₀' : U₀ᵀ * U₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU₀
  have hU₀_mul : U₀ * U₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU₀
  have hX₀_spec : X₀.1 = U₀ * D * U₀ᵀ := by
    simpa [U₀, d, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hX₀_herm.spectral_theorem
  let R_map : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun Z ↦
    U₀ * (localOrthSection d (U₀ᵀ * Z * U₀))ᵀ * U₀ᵀ
  let U₁ : Set (OrthogonalOrbit M) := {Z | (eigCols d (U₀ᵀ * Z.1 * U₀)).det ≠ 0}
  let V : Set (OrthogonalOrbit M) := U₁ ∩ {Z | (1 + R_map Z.1).det ≠ 0}
  have hconj_cont : Continuous (fun Z : OrthogonalOrbit M ↦ U₀ᵀ * Z.1 * U₀) :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hW_cont : Continuous (fun Z : OrthogonalOrbit M ↦ eigCols d (U₀ᵀ * Z.1 * U₀)) :=
    (continuous_eigCols d).comp hconj_cont
  have hU₁_open : IsOpen U₁ := isOpen_ne.preimage (continuous_id.matrix_det.comp hW_cont)
  have hsec_cont_U₁ :
      ContinuousOn (fun Z : OrthogonalOrbit M ↦ localOrthSection d (U₀ᵀ * Z.1 * U₀)) U₁ :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply i).comp_continuousOn
        (continuousOn_gsColUnit hW_cont.continuousOn (fun _ hZ ↦ hZ) j.1 j.2)
  have hR_cont_U₁ : ContinuousOn (fun Z : OrthogonalOrbit M ↦ R_map Z.1) U₁ :=
    (continuousOn_const.mul (continuous_id.matrix_transpose.comp_continuousOn hsec_cont_U₁)).mul
      continuousOn_const
  have hV_open : IsOpen V :=
    (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_const.add hR_cont_U₁)).isOpen_inter_preimage hU₁_open isOpen_ne
  have hX₀_conj : U₀ᵀ * X₀.1 * U₀ = D := by
    rw [hX₀_spec]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₀ᵀ, hU₀', Matrix.one_mul, Matrix.mul_one]
  have hsec_D : localOrthSection d D = 1 := by
    ext i j; dsimp only [localOrthSection]
    rw [Matrix.of_apply, eigCols_diagonal, gsColUnit_one j.1 j.2, Pi.single_apply,
      Matrix.one_apply, eq_comm]
  have hR_X₀ : R_map X₀.1 = 1 := by
    dsimp only [R_map]; rw [hX₀_conj, hsec_D, Matrix.transpose_one, Matrix.mul_one, hU₀_mul]
  have hX₀_mem_V : X₀ ∈ V := by
    refine ⟨?_, ?_⟩
    · change (eigCols d (U₀ᵀ * X₀.1 * U₀)).det ≠ 0
      rw [hX₀_conj, eigCols_diagonal, Matrix.det_one]; exact one_ne_zero
    · change (1 + R_map X₀.1).det ≠ 0; rw [hR_X₀]
      have h11 : (1 : Matrix (Fin n) (Fin n) ℝ) + 1 = (2 : ℝ) • 1 := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [h11, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hR_orth : ∀ Z ∈ V, R_map Z.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    intro Z hZV
    have hprops := gsColUnit_props hZV.1
    have hQsec : localOrthSection d (U₀ᵀ * Z.1 * U₀) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']; ext i j
      simp only [localOrthSection, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simpa [dotProduct] using (hprops i.1 i.2).2.2.1
      · simp only [hij, ↓reduceIte]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · simpa [dotProduct] using (hprops j.1 j.2).2.2.2 i.1 hlt
        · simpa [dotProduct, mul_comm] using (hprops i.1 i.2).2.2.2 j.1 hgt
    have hQsec_tr : (localOrthSection d (U₀ᵀ * Z.1 * U₀))ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
        (by simpa using (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQsec)
    have hU₀_tr : U₀ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by simpa using hU₀')
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hU₀ hQsec_tr) hU₀_tr
  have hR_conj : ∀ Z ∈ V, (R_map Z.1)ᵀ * X₀.1 * R_map Z.1 = Z.1 := by
    intro Z hZV; let Y := U₀ᵀ * Z.1 * U₀
    have hYZ : OrthogonallySimilar D Y := by
      have hXD : OrthogonallySimilar X₀.1 D := orthogonallySimilar_iff.mpr ⟨U₀, hU₀, hX₀_conj.symm⟩
      exact (hXD.symm.trans ((mem_orthogonalOrbit_iff.mp X₀.2).symm.trans
        (mem_orthogonalOrbit_iff.mp Z.2))).trans (orthogonallySimilar_iff.mpr ⟨U₀, hU₀, rfl⟩)
    obtain ⟨Q₂, hQ₂, hY_eq⟩ := orthogonallySimilar_iff.mp hYZ
    have hY_herm : Y.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, hY_eq, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.isSymm_diagonal d,
        Matrix.mul_assoc]
    let Qsec := localOrthSection d Y
    have hQsec_orth : Qsec ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      have hQsec_tr : Qsecᵀ = U₀ᵀ * R_map Z.1 * U₀ := by
        dsimp only [Qsec, R_map, Y]
        simp only [Matrix.mul_assoc, Matrix.mul_one, hU₀']
        rw [← Matrix.mul_assoc U₀ᵀ U₀, hU₀', Matrix.one_mul]
      have hU₀_tr : U₀ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by simpa using hU₀')
      have hQsec_tr_mem : Qsecᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
        rw [hQsec_tr]; exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hU₀_tr (hR_orth Z hZV)) hU₀
      rw [Matrix.mem_orthogonalGroup_iff]
      simpa using (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQsec_tr_mem
    have hW_eig : ∀ r : Fin n, Y *ᵥ (fun i ↦ eigCols d Y i r) = d r • (fun i ↦ eigCols d Y i r) :=
      fun r ↦ by have hc := eigCols_mulVec_col (d := d) hQ₂ r; dsimp only at hc; rwa [← hY_eq] at hc
    have hYQ : Y * Qsec = Qsec * D := by
      ext i j; have hci := congrFun (gsColUnit_eig hY_herm hW_eig j.1 j.2) i
      change ∑ x : Fin n, Y i x * gsColUnit (eigCols d Y) j.1 x =
        ∑ x : Fin n, gsColUnit (eigCols d Y) x.1 i * Matrix.diagonal d x j
      simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hci
    have hQDY : Qsec * D * Qsecᵀ = Y := by
      rw [← hYQ, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQsec_orth,
        Matrix.mul_one]
    have hR_eq : R_map Z.1 = U₀ * Qsecᵀ * U₀ᵀ := rfl
    rw [hR_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, hX₀_spec]
    calc U₀ * (Qsec * U₀ᵀ) * (U₀ * D * U₀ᵀ) * (U₀ * Qsecᵀ * U₀ᵀ)
        = U₀ * (Qsec * ((U₀ᵀ * U₀) * D * ((U₀ᵀ * U₀) * Qsecᵀ)) * U₀ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = U₀ * ((Qsec * D * Qsecᵀ) * U₀ᵀ) := by
          rw [hU₀']; simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = U₀ * (Y * U₀ᵀ) := by rw [hQDY]
      _ = Z.1 := by
          dsimp only [Y]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc, hU₀_mul, Matrix.one_mul, Matrix.mul_one]
  let R_V : V → Matrix (Fin n) (Fin n) ℝ := fun y ↦ R_map y.1.1
  have hR_V_cont : Continuous R_V := (hR_cont_U₁.mono Set.inter_subset_left).domRestrict
  let A_V : V → Matrix (Fin n) (Fin n) ℝ := fun y ↦ cayleySkew (R_V y)
  have hA_V_cont : Continuous A_V :=
    continuous_matrix_mul_fun (continuous_const.sub hR_V_cont)
      (continuous_matrix_inv_of_det_ne_zero (continuous_const.add hR_V_cont) fun y ↦ y.2.2)
  have hA_V_skew : ∀ y : V, (A_V y)ᵀ = -A_V y := fun y ↦
    cayleySkew_transpose (hR_orth y.1 y.2) y.2.2
  let Q_hom : unitInterval × V → Matrix (Fin n) (Fin n) ℝ := fun p ↦
    invCayley (A_V p.2) (1 - (p.1 : ℝ))
  have hQ_hom_cont : Continuous Q_hom := by
    have hs_cont : Continuous (fun p : unitInterval × V ↦ (1 - (p.1 : ℝ)) • A_V p.2) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hA_V_cont.comp continuous_snd)
    refine continuous_matrix_mul_fun (continuous_const.sub hs_cont)
      (continuous_matrix_inv_of_det_ne_zero (continuous_const.add hs_cont) fun p ↦ ?_)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_add_smul_of_skew (hA_V_skew p.2) (1 - (p.1 : ℝ)))).ne_zero
  let H : C(unitInterval × V, OrthogonalOrbit M) :=
    { toFun := fun p ↦
        ⟨(Q_hom p)ᵀ * X₀.1 * Q_hom p,
          mem_orthogonalOrbit_iff.mpr ((mem_orthogonalOrbit_iff.mp X₀.2).trans
            (orthogonallySimilar_iff.mpr
              ⟨Q_hom p, invCayley_mem_orthogonalGroup (hA_V_skew p.2) (1 - (p.1 : ℝ)), rfl⟩))⟩
      continuous_toFun :=
        ((hQ_hom_cont.matrix_transpose.mul continuous_const).mul hQ_hom_cont).subtype_mk _ }
  refine ⟨V, H, hV_open, hX₀_mem_V, fun y ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩
  · change (Q_hom (0, y))ᵀ * X₀.1 * Q_hom (0, y) = y.1.1
    have hQ0 : Q_hom (0, y) = R_V y := by
      dsimp only [Q_hom, A_V]; simp only [Set.Icc.coe_zero, sub_zero]
      exact invCayley_cayleySkew_one (hR_orth y.1 y.2) y.2.2
    rw [hQ0]; exact hR_conj y.1 y.2
  · change (Q_hom (1, y))ᵀ * X₀.1 * Q_hom (1, y) = X₀.1
    have hQ1 : Q_hom (1, y) = 1 := by
      dsimp only [Q_hom]; simp only [Set.Icc.coe_one, sub_self, invCayley_zero]
    rw [hQ1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Sharp repair 2 of Theorem 1** (`\label{must-be-discontinuous}`, `paper2.tex`, lines 380–404):
for any non-scalar PSD matrix `M` (which necessarily has dimension `2 ≤ n`), if `f` satisfies
Axioms 1–5 together with Lyapunov stability at fixed points and is continuous on the PSD cone with
its induced self-map `orbitSelfMap f hM hax hcont` homotopic to
`ContinuousMap.id (OrthogonalOrbit M)`, a contradiction ensues (either `f` has at least two fixed
points on `orthogonalOrbit M`, disconnecting the orbit, or `f` has a unique fixed point `X₀` on
`orthogonalOrbit M`, rendering `OrthogonalOrbit M` contractible via a Cayley-transform local
contraction and compactness). -/
theorem not_continuousOn_of_axioms_with_homotopic_id {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hax : IterativeEigenvalueAxioms f)
    (hstable : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef → f X = X →
      IsLyapunovStableOnOrbit f X)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (hnonscalar : ∀ c : ℝ, M ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hcont : ContinuousOn f {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef})
    (hhom : ContinuousMap.Homotopic (orbitSelfMap f hM hax hcont)
      (ContinuousMap.id (OrthogonalOrbit M))) :
    False := by
  have hmap : ∀ A ∈ orthogonalOrbit M, f A ∈ orthogonalOrbit M := fun A hA ↦
    mem_orthogonalOrbit_iff.mpr ((mem_orthogonalOrbit_iff.mp hA).trans
      (hax.orthogonallySimilar A ((mem_orthogonalOrbit_iff.mp hA).posSemidef hM)))
  obtain ⟨L₀, hL₀_psd, hL₀_fix, hL₀_tend⟩ := hax.converges_to_fixedPoint M hM
  have hL₀_mem : L₀ ∈ orthogonalOrbit M :=
    (isClosed_orthogonalOrbit M).mem_of_tendsto hL₀_tend
      (Filter.Eventually.of_forall fun k ↦ iterate_mem_orthogonalOrbit hmap
        (self_mem_orthogonalOrbit M) k)
  let X₀ : OrthogonalOrbit M := ⟨L₀, hL₀_mem⟩
  by_cases htwo : ∃ X₁ ∈ orthogonalOrbit M, X₁ ≠ X₀.1 ∧ f X₁ = X₁
  · obtain ⟨X₁, hX₁_mem, hX₁_ne, hX₁_fix⟩ := htwo
    exact not_continuousOn_of_two_attractive_fixedPoints hM hax hL₀_mem hX₁_mem hX₁_ne.symm
      hL₀_fix hX₁_fix hcont
  · push Not at htwo
    let g : C(OrthogonalOrbit M, OrthogonalOrbit M) := orbitSelfMap f hM hax hcont
    have hall_conv : ∀ Y : OrthogonalOrbit M,
        Filter.Tendsto (fun k ↦ g^[k] Y) Filter.atTop (nhds X₀) := by
      intro Y
      obtain ⟨L, _, hL_fix, hL_tend⟩ :=
        hax.converges_to_fixedPoint Y.1 ((mem_orthogonalOrbit_iff.mp Y.2).posSemidef hM)
      have hL_mem : L ∈ orthogonalOrbit M :=
        (isClosed_orthogonalOrbit M).mem_of_tendsto hL_tend
          (Filter.Eventually.of_forall fun k ↦ iterate_mem_orthogonalOrbit hmap Y.2 k)
      have hL_eq : L = X₀.1 := by by_contra hne; exact htwo L hL_mem hne hL_fix
      rw [tendsto_subtype_rng]
      change Filter.Tendsto (fun k ↦ ((orbitSelfMap f hM hax hcont)^[k] Y).1)
        Filter.atTop (nhds X₀.1)
      simp only [orbitSelfMap_iterate_val]; rwa [← hL_eq]
    obtain ⟨V, H, hV_open, hX₀_V, hH0, hH1⟩ := exists_local_cayley_contraction hM X₀
    let e : OrthogonalOrbit M ≃ₜ OrthogonalOrbit X₀.1 :=
      Homeomorph.setCongr (orthogonalOrbit_eq_of_mem X₀.2)
    have heX₀ : e X₀ = ⟨X₀.1, self_mem_orthogonalOrbit X₀.1⟩ := by ext; rfl
    have heV_nhds : e '' V ∈
        nhds (⟨X₀.1, self_mem_orthogonalOrbit X₀.1⟩ : OrthogonalOrbit X₀.1) := by
      rw [← heX₀]; exact e.isOpenMap V hV_open |>.mem_nhds (Set.mem_image_of_mem e hX₀_V)
    obtain ⟨W₀, hW₀_nhds, hW₀_stab⟩ := hstable X₀.1 hL₀_psd hL₀_fix (e '' V) heV_nhds
    have hpreW₀ : e ⁻¹' W₀ ∈ nhds X₀ := by
      rw [← heX₀] at hW₀_nhds; exact e.continuous.continuousAt.preimage_mem_nhds hW₀_nhds
    obtain ⟨W, hW_sub, hW_open, hX₀_W⟩ := mem_nhds_iff.mp hpreW₀
    have hW_inv : ∀ Y ∈ W, ∀ k : ℕ, g^[k] Y ∈ V := by
      intro Y hYW k; obtain ⟨_, Z, hZV, hZe⟩ := hW₀_stab (e Y) (hW_sub hYW) k
      have hZY : Z = g^[k] Y := Subtype.ext
        ((congrArg Subtype.val hZe).trans (orbitSelfMap_iterate_val f hM hax hcont k Y).symm)
      rwa [← hZY]
    let U_cov : ℕ → Set (OrthogonalOrbit M) := fun k ↦ (g^[k]) ⁻¹' W
    have hU_open : ∀ k : ℕ, IsOpen (U_cov k) := fun k ↦ hW_open.preimage (g.continuous.iterate k)
    have hU_cover : Set.univ ⊆ ⋃ k : ℕ, U_cov k := by
      intro Y _
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
        ((hall_conv Y).eventually (hW_open.mem_nhds hX₀_W))
      exact Set.mem_iUnion.mpr ⟨k, hk k le_rfl⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U_cov hU_open hU_cover
    let K : ℕ := s.sup id
    have hK_all : ∀ Y : OrthogonalOrbit M, g^[K] Y ∈ V := by
      intro Y; have hY_mem : Y ∈ ⋃ k ∈ s, U_cov k := hs (Set.mem_univ Y)
      simp only [Set.mem_iUnion] at hY_mem; obtain ⟨k, hks, hYk⟩ := hY_mem
      obtain ⟨m, hKm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := id) hks)
      rw [show K = k + m from hKm, Nat.add_comm k m, Function.iterate_add_apply]
      exact hW_inv (g^[k] Y) hYk m
    let gK_to_V : C(OrthogonalOrbit M, V) :=
      { toFun := fun Y ↦ ⟨g^[K] Y, hK_all Y⟩
        continuous_toFun := (g.continuous.iterate K).subtype_mk _ }
    let gK_map : C(OrthogonalOrbit M, OrthogonalOrbit M) := ⟨g^[K], g.continuous.iterate K⟩
    have hgK_const : gK_map.Homotopic (ContinuousMap.const (OrthogonalOrbit M) X₀) :=
      ⟨⟨⟨fun p : unitInterval × OrthogonalOrbit M ↦ H (p.1, gK_to_V p.2),
        H.continuous.comp (continuous_fst.prodMk (gK_to_V.continuous.comp continuous_snd))⟩,
        fun Y ↦ hH0 (gK_to_V Y), fun Y ↦ hH1 (gK_to_V Y)⟩⟩
    exact not_contractibleSpace_orthogonalOrbit hM.isHermitian hnonscalar
      ((contractible_iff_id_nullhomotopic (OrthogonalOrbit M)).mpr
        ⟨X₀, (continuousMap_iterate_homotopic_id hhom K).symm.trans hgK_const⟩)
end TheoremOneRepairs

/-! ### 4. Compiling counterexample to literal Theorem 1 & QR/LR instability witnesses -/
section CounterexampleAndWitnesses

/-- The `2 × 2` spectral-sorting map sending `M` to `diag(λ_max, λ_min)`. -/
noncomputable def spectralSortMap2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i ↦
    if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2

/-- Definitional unfolding of `spectralSortMap2`. -/
theorem spectralSortMap2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    spectralSortMap2 M =
      Matrix.diagonal fun i ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by
  unfold spectralSortMap2; rfl

private lemma spectralSortMap2_disc_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef) :
    0 ≤ M.trace ^ 2 - 4 * M.det := by
  have h10 : M 1 0 = M 0 1 :=
    (by simpa using congrFun (congrFun hM.isHermitian.eq 1) 0 : M 0 1 = M 1 0).symm
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h10]
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1)]

private lemma spectralSortMap2_posSemidef {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef) :
    (spectralSortMap2 M).PosSemidef := by
  rw [spectralSortMap2_def, Matrix.posSemidef_diagonal_iff]
  have htr : 0 ≤ M.trace := by
    rw [Matrix.trace_fin_two]; exact add_nonneg hM.diag_nonneg hM.diag_nonneg
  have hdet : 0 ≤ M.det := hM.det_nonneg
  have hsqrt_le : Real.sqrt (M.trace ^ 2 - 4 * M.det) ≤ M.trace := by
    rw [Real.sqrt_le_left htr]; linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (M.trace ^ 2 - 4 * M.det) := Real.sqrt_nonneg _
  intro i; fin_cases i
  · change 0 ≤ (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2; linarith
  · change 0 ≤ (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2; linarith
private lemma spectralSortMap2_orthogonallySimilar {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : OrthogonallySimilar M (spectralSortMap2 M) := by
  have hD_psd : (spectralSortMap2 M).PosSemidef := spectralSortMap2_posSemidef hM
  have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
    Real.sq_sqrt (spectralSortMap2_disc_nonneg hM)
  have htr : M.trace = (spectralSortMap2 M).trace := by
    rw [Matrix.trace_fin_two (spectralSortMap2 M), spectralSortMap2_def]
    simp [Matrix.trace_fin_two]; ring
  have hdet : M.det = (spectralSortMap2 M).det := by
    rw [spectralSortMap2_def, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hsq ⊢; nlinarith
  refine (orthogonallySimilar_iff_charpoly_eq hM.isHermitian hD_psd.isHermitian).mpr ?_
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]
private lemma spectralSortMap2_idem {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef) :
    spectralSortMap2 (spectralSortMap2 M) = spectralSortMap2 M := by
  have hsim := spectralSortMap2_orthogonallySimilar hM
  rw [spectralSortMap2_def (spectralSortMap2 M), ← hsim.trace_eq, ← hsim.det_eq,
    ← spectralSortMap2_def M]
private lemma iterate_eq_of_step_fix {α : Type*} (g : α → α) {y c : α}
    (h1 : g y = c) (hc : g c = c) {k : ℕ} (hk : 1 ≤ k) : g^[k] y = c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by ring, Function.iterate_succ_apply', ih (by omega), hc]
/-- **Counterexample to the literal unamended Theorem 1** (`paper2.tex`, Section 5, lines 380–383):
`spectralSortMap2` is globally continuous on `Matrix (Fin 2) (Fin 2) ℝ` and satisfies all five
literal Axioms 1–5 (`IterativeEigenvalueAxioms spectralSortMap2`), demonstrating why an additional
condition such as diagonal fixed-point preservation (`not_continuousOn_of_axioms_with_diag_fixed`)
or homotopy to the identity (`not_continuousOn_of_axioms_with_homotopic_id`) is required. -/
theorem exists_continuous_axiomsOneToFive_counterexample :
    Continuous spectralSortMap2 ∧ IterativeEigenvalueAxioms spectralSortMap2 := by
  refine ⟨?_, ?_⟩
  · have hsqrt_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
        Real.sqrt (M.trace ^ 2 - 4 * M.det)) :=
      ((continuous_id.matrix_trace.pow 2).sub (continuous_const.mul continuous_id.matrix_det)).sqrt
    rw [funext spectralSortMap2_def]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> fun_prop
    · simp only [hij, ↓reduceIte]; exact continuous_const
  · refine
      { maps_posSemidef := fun _ hM ↦ spectralSortMap2_posSemidef hM
        orthogonallySimilar := fun _ hM ↦ spectralSortMap2_orthogonallySimilar hM
        converges_to_fixedPoint := fun M hM ↦
          ⟨spectralSortMap2 M, spectralSortMap2_posSemidef hM, spectralSortMap2_idem hM,
            tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hk ↦
              iterate_eq_of_step_fix spectralSortMap2 rfl (spectralSortMap2_idem hM) hk⟩
        fixedPoint_isDiag := fun M _ hfix ↦ by
          rw [← hfix, spectralSortMap2_def]; exact Matrix.isDiag_diagonal _
        all_fixedPoints_attractive := fun X _ hfix ↦
          ⟨hfix, Filter.mem_of_superset Filter.univ_mem fun Y _ ↦ by
            have hsim : OrthogonallySimilar X Y.1 := mem_orthogonalOrbit_iff.mp Y.2
            have hYX : spectralSortMap2 Y.1 = X := by
              rw [spectralSortMap2_def Y.1, ← hsim.trace_eq, ← hsim.det_eq,
                ← spectralSortMap2_def X, hfix]
            exact tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hk ↦
              iterate_eq_of_step_fix spectralSortMap2 hYX hfix hk⟩ }
private lemma posDef_fin_two_of_trace_three_det_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hHerm : A.IsHermitian) (htr : A.trace = 3) (hdet : A.det = 2) : A.PosDef := by
  have h10 : A 1 0 = A 0 1 := (by simpa using congrFun (congrFun hHerm.eq 1) 0 : A 0 1 = A 1 0).symm
  have htr' : A 0 0 + A 1 1 = 3 := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : A 0 0 * A 1 1 - A 0 1 ^ 2 = 2 := by simpa [Matrix.det_fin_two, h10, sq] using hdet
  have h00_pos : 0 < A 0 0 := by nlinarith [sq_nonneg (A 0 1)]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ A.mulVec x =
      A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, h10]; ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext fun i ↦ by fin_cases i <;> simp [hall])
  have hmul : A 0 0 * (A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2) =
      (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + 2 * x 1 ^ 2 := by linear_combination x 1 ^ 2 * hdet'
  rcases hne with hx0 | hx1
  · have hpos : 0 < (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + 2 * x 1 ^ 2 := by
      by_cases hx1' : x 1 = 0
      · simp [hx1', mul_ne_zero h00_pos.ne' hx0, sq_pos_of_ne_zero]
      · nlinarith [sq_nonneg (A 0 0 * x 0 + A 0 1 * x 1), sq_pos_of_ne_zero hx1']
    nlinarith
  · have hpos : 0 < (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + 2 * x 1 ^ 2 := by
      nlinarith [sq_nonneg (A 0 0 * x 0 + A 0 1 * x 1), sq_pos_of_ne_zero hx1]
    nlinarith
private lemma qrIterStep_fin_two_step_ratio {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hHerm : A.IsHermitian) (htr : A.trace = 3) (hdet : A.det = 2)
    (h11_lt : A 1 1 < 2) (h11_gt : 1 < A 1 1) :
    (qrIterStep A) 1 1 < 2 ∧ 1 < (qrIterStep A) 1 1 ∧
      ((qrIterStep A) 1 1 - 1) / (2 - (qrIterStep A) 1 1) =
        (1 / 4 : ℝ) * ((A 1 1 - 1) / (2 - A 1 1)) := by
  have hPD : A.PosDef := posDef_fin_two_of_trace_three_det_two hHerm htr hdet
  have h10 : A 1 0 = A 0 1 := (by simpa using congrFun (congrFun hHerm.eq 1) 0 : A 0 1 = A 1 0).symm
  have htr' : A 0 0 + A 1 1 = 3 := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : A 0 0 * A 1 1 - A 0 1 ^ 2 = 2 := by simpa [Matrix.det_fin_two, h10, sq] using hdet
  have h00_eq : A 0 0 = 3 - A 1 1 := by linarith
  have hb_sq : A 0 1 ^ 2 = (A 1 1 - 1) * (2 - A 1 1) := by nlinarith
  have hden_eq : A 0 0 ^ 2 + A 0 1 ^ 2 = 7 - 3 * A 1 1 := by nlinarith
  have hden_pos : 0 < A 0 0 ^ 2 + A 0 1 ^ 2 := by linarith
  set r := Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hden_pos
  have hr_sq : r ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 := Real.sq_sqrt hden_pos.le
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then A 0 0 / r else -A 0 1 / r)
    else (if j = 0 then A 0 1 / r else A 0 0 / r)
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then r else 3 * A 0 1 / r) else (if j = 0 then 0 else 2 / r)
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    have h00 : A 0 0 / r * (A 0 0 / r) + -A 0 1 / r * (-A 0 1 / r) = 1 := by
      rw [show A 0 0 / r * (A 0 0 / r) + -A 0 1 / r * (-A 0 1 / r) =
        (A 0 0 ^ 2 + A 0 1 ^ 2) / r ^ 2 by ring, hr_sq, div_self hden_pos.ne']
    have h11 : A 0 1 / r * (A 0 1 / r) + A 0 0 / r * (A 0 0 / r) = 1 := by
      rw [show A 0 1 / r * (A 0 1 / r) + A 0 0 / r * (A 0 0 / r) =
        (A 0 0 ^ 2 + A 0 1 ^ 2) / r ^ 2 by ring, hr_sq, div_self hden_pos.ne']
    fin_cases i <;> fin_cases j
    · simpa [Q, Matrix.mul_apply] using h00
    · simpa [Q, Matrix.mul_apply] using (by ring :
        A 0 0 / r * (A 0 1 / r) + -A 0 1 / r * (A 0 0 / r) = 0)
    · simpa [Q, Matrix.mul_apply] using (by ring :
        A 0 1 / r * (A 0 0 / r) + A 0 0 / r * (-A 0 1 / r) = 0)
    · simpa [Q, Matrix.mul_apply] using h11
  have hR_tri : R.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR_nonneg : ∀ i : Fin 2, 0 ≤ R i i := fun i ↦ by
    fin_cases i <;> simp [R, hr_pos.le, div_nonneg]
  have hQR : A = Q * R := by
    have h00 : A 0 0 = A 0 0 / r * r + -A 0 1 / r * 0 := by
      rw [mul_zero, add_zero, div_mul_cancel₀ _ hr_pos.ne']
    have h01 : A 0 1 = A 0 0 / r * (3 * A 0 1 / r) + -A 0 1 / r * (2 / r) := by
      have hnum : A 0 1 * (A 0 0 ^ 2 + A 0 1 ^ 2) = A 0 1 * (3 * A 0 0 - 2) := by
        congr 1; nlinarith
      rw [show A 0 0 / r * (3 * A 0 1 / r) + -A 0 1 / r * (2 / r) =
        A 0 1 * (3 * A 0 0 - 2) / r ^ 2 by ring, ← hnum, hr_sq,
        mul_div_cancel_right₀ _ hden_pos.ne']
    have h10' : A 1 0 = A 0 1 / r * r + A 0 0 / r * 0 := by
      rw [h10, mul_zero, add_zero, div_mul_cancel₀ _ hr_pos.ne']
    have h11 : A 1 1 = A 0 1 / r * (3 * A 0 1 / r) + A 0 0 / r * (2 / r) := by
      have hnum : A 1 1 * (A 0 0 ^ 2 + A 0 1 ^ 2) = 3 * A 0 1 ^ 2 + 2 * A 0 0 := by nlinarith
      rw [show A 0 1 / r * (3 * A 0 1 / r) + A 0 0 / r * (2 / r) =
        (3 * A 0 1 ^ 2 + 2 * A 0 0) / r ^ 2 by ring, ← hnum, hr_sq,
        mul_div_cancel_right₀ _ hden_pos.ne']
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Q, R, Matrix.mul_apply] using h00
    · simpa [Q, R, Matrix.mul_apply] using h01
    · simpa [Q, R, Matrix.mul_apply] using h10'
    · simpa [Q, R, Matrix.mul_apply] using h11
  have h11_eq : (qrIterStep A) 1 1 = 2 * (3 - A 1 1) / (7 - 3 * A 1 1) := by
    rw [qrIterStep_def, qrFactorPair_eq_of_posDef hPD hQ_orth hR_tri hR_nonneg hQR]
    simp only [R, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
      one_ne_zero, zero_mul, zero_add]
    rw [show 2 / r * (A 0 0 / r) = 2 * A 0 0 / r ^ 2 by ring, hr_sq, hden_eq, h00_eq]
  rw [h11_eq]
  have h73 : 0 < 7 - 3 * A 1 1 := by linarith
  have hnum : 2 * (3 - A 1 1) / (7 - 3 * A 1 1) - 1 = (A 1 1 - 1) / (7 - 3 * A 1 1) := by
    rw [div_sub_one h73.ne']; congr 1; ring
  have hden : 2 - 2 * (3 - A 1 1) / (7 - 3 * A 1 1) = 4 * (2 - A 1 1) / (7 - 3 * A 1 1) := by
    rw [sub_div' h73.ne']; congr 1; ring
  refine ⟨by rw [div_lt_iff₀ h73]; linarith, by rw [lt_div_iff₀ h73]; linarith, ?_⟩
  rw [hnum, hden, div_div_div_cancel_right₀ h73.ne' _ _, div_mul_eq_div_div]; ring
private lemma lrCholeskyStep_fin_two_step_ratio {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hHerm : A.IsHermitian) (htr : A.trace = 3) (hdet : A.det = 2)
    (h11_lt : A 1 1 < 2) (h11_gt : 1 < A 1 1) :
    (lrCholeskyStep A) 1 1 < 2 ∧ 1 < (lrCholeskyStep A) 1 1 ∧
      ((lrCholeskyStep A) 1 1 - 1) / (2 - (lrCholeskyStep A) 1 1) =
        (1 / 2 : ℝ) * ((A 1 1 - 1) / (2 - A 1 1)) := by
  have hPD : A.PosDef := posDef_fin_two_of_trace_three_det_two hHerm htr hdet
  have h10 : A 1 0 = A 0 1 := (by simpa using congrFun (congrFun hHerm.eq 1) 0 : A 0 1 = A 1 0).symm
  have htr' : A 0 0 + A 1 1 = 3 := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : A 0 0 * A 1 1 - A 0 1 ^ 2 = 2 := by simpa [Matrix.det_fin_two, h10, sq] using hdet
  have h00_eq : A 0 0 = 3 - A 1 1 := by linarith
  have h00_pos : 0 < A 0 0 := by linarith
  set r0 := Real.sqrt (A 0 0); set r1 := Real.sqrt (2 / A 0 0)
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr h00_pos
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (div_pos (by norm_num) h00_pos)
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then r0 else 0) else (if j = 0 then A 0 1 / r0 else r1)
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hL_pos : ∀ i : Fin 2, 0 < L i i := fun i ↦ by fin_cases i <;> simp [L, hr0_pos, hr1_pos]
  have hLLt : L * Lᵀ = A := by
    have h00 : r0 * r0 + 0 * 0 = A 0 0 := by
      rw [mul_zero, add_zero]; exact Real.mul_self_sqrt h00_pos.le
    have h01 : r0 * (A 0 1 / r0) + 0 * r1 = A 0 1 := by
      rw [zero_mul, add_zero, mul_div_cancel₀ _ hr0_pos.ne']
    have h10' : A 0 1 / r0 * r0 + r1 * 0 = A 1 0 := by
      rw [h10, mul_zero, add_zero, div_mul_cancel₀ _ hr0_pos.ne']
    have h11 : A 0 1 / r0 * (A 0 1 / r0) + r1 * r1 = A 1 1 := by
      have hnum : A 0 1 ^ 2 = A 0 0 * A 1 1 - 2 := by linarith
      rw [show A 0 1 / r0 * (A 0 1 / r0) + r1 * r1 = A 0 1 ^ 2 / r0 ^ 2 + r1 ^ 2 by ring,
        Real.sq_sqrt h00_pos.le, Real.sq_sqrt (div_nonneg (by norm_num) h00_pos.le), hnum]
      field_simp [h00_pos.ne']; ring
    ext i j; fin_cases i <;> fin_cases j
    · simpa [L, Matrix.mul_apply] using h00
    · simpa [L, Matrix.mul_apply] using h01
    · simpa [L, Matrix.mul_apply] using h10'
    · simpa [L, Matrix.mul_apply] using h11
  have h11_eq : (lrCholeskyStep A) 1 1 = 2 / (3 - A 1 1) := by
    rw [lrCholeskyStep_def, lrCholeskyFactor_eq_of_posDef hPD hL_tri hL_pos hLLt]
    simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply,
      ↓reduceIte, one_ne_zero, zero_mul, zero_add]
    rw [← sq, Real.sq_sqrt (div_nonneg (by norm_num) h00_pos.le), h00_eq]
  rw [h11_eq]
  have h3d : 0 < 3 - A 1 1 := by linarith
  have h2d : 2 - A 1 1 ≠ 0 := by linarith
  have hnum : 2 / (3 - A 1 1) - 1 = (A 1 1 - 1) / (3 - A 1 1) := by
    rw [div_sub_one h3d.ne']; congr 1; ring
  have hden : 2 - 2 / (3 - A 1 1) = 2 * (2 - A 1 1) / (3 - A 1 1) := by
    rw [sub_div' h3d.ne']; congr 1; ring
  refine ⟨by rw [div_lt_iff₀ h3d]; linarith, by rw [lt_div_iff₀ h3d]; linarith, ?_⟩
  rw [hnum, hden]; field_simp [h3d.ne', h2d]
private lemma tendsto_diag_stable_of_ratio_decay {step : Matrix (Fin 2) (Fin 2) ℝ →
    Matrix (Fin 2) (Fin 2) ℝ}
    (hstep_sim : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef → OrthogonallySimilar A (step A))
    (hstep_ratio : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsHermitian → A.trace = 3 → A.det = 2 →
      A 1 1 < 2 → 1 < A 1 1 → (step A) 1 1 < 2 ∧ 1 < (step A) 1 1 ∧
        (((step A) 1 1 - 1) / (2 - (step A) 1 1) = (1 / 2 : ℝ) * ((A 1 1 - 1) / (2 - A 1 1)) ∨
         ((step A) 1 1 - 1) / (2 - (step A) 1 1) = (1 / 4 : ℝ) * ((A 1 1 - 1) / (2 - A 1 1))))
    {M₀ : Matrix (Fin 2) (Fin 2) ℝ} (hM₀ : M₀.PosDef)
    (htr₀ : M₀.trace = 3) (hdet₀ : M₀.det = 2) (h11_lt₀ : M₀ 1 1 < 2) (h11_gt₀ : 1 < M₀ 1 1) :
    Filter.Tendsto (fun m ↦ step^[m] M₀) Filter.atTop
      (nhds (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1)) := by
  have hiter_props : ∀ m : ℕ, (step^[m] M₀).PosSemidef ∧ (step^[m] M₀).trace = 3 ∧
      (step^[m] M₀).det = 2 ∧ (step^[m] M₀) 1 1 < 2 ∧ 1 < (step^[m] M₀) 1 1 ∧
      0 ≤ ((step^[m] M₀) 1 1 - 1) / (2 - (step^[m] M₀) 1 1) ∧
      ((step^[m] M₀) 1 1 - 1) / (2 - (step^[m] M₀) 1 1) ≤
        (1 / 2 : ℝ) ^ m * ((M₀ 1 1 - 1) / (2 - M₀ 1 1)) := by
    intro m; induction m with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨hM₀.posSemidef, htr₀, hdet₀, h11_lt₀, h11_gt₀,
        div_nonneg (by linarith) (by linarith), le_rfl⟩
    | succ m ih =>
      obtain ⟨hpsd, htr, hdet, hlt, hgt, _, hbound⟩ := ih
      have hsim := hstep_sim (step^[m] M₀) hpsd
      have hr := hstep_ratio (step^[m] M₀) hpsd.isHermitian htr hdet hlt hgt
      rw [Function.iterate_succ_apply']
      refine ⟨hsim.posSemidef hpsd, hsim.trace_eq.symm.trans htr, hsim.det_eq.symm.trans hdet,
        hr.1, hr.2.1, div_nonneg (by linarith [hr.2.1]) (by linarith [hr.1]), ?_⟩
      rcases hr.2.2 with hhalf | hquarter
      · rw [hhalf, pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      · rw [hquarter, pow_succ', mul_assoc]
        exact (by nlinarith : (1 / 4 : ℝ) * (((step^[m] M₀) 1 1 - 1) / (2 - (step^[m] M₀) 1 1)) ≤
          (1 / 2 : ℝ) * (((step^[m] M₀) 1 1 - 1) / (2 - (step^[m] M₀) 1 1))).trans
          (mul_le_mul_of_nonneg_left hbound (by norm_num))
  have h11_tend : Filter.Tendsto (fun m ↦ (step^[m] M₀) 1 1) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦
        (1 / 2 : ℝ) ^ m * ((M₀ 1 1 - 1) / (2 - M₀ 1 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const ((M₀ 1 1 - 1) / (2 - M₀ 1 1))
    have hratio_tend : Filter.Tendsto
        (fun m ↦ ((step^[m] M₀) 1 1 - 1) / (2 - (step^[m] M₀) 1 1)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun m ↦ (hiter_props m).2.2.2.2.2.1) (fun m ↦ (hiter_props m).2.2.2.2.2.2)
    have h11_eq : (fun m ↦ (step^[m] M₀) 1 1) = fun m ↦
        1 + (((step^[m] M₀) 1 1 - 1) / (2 - (step^[m] M₀) 1 1)) /
          (1 + ((step^[m] M₀) 1 1 - 1) / (2 - (step^[m] M₀) 1 1)) := by
      ext m; have h2d : 2 - (step^[m] M₀) 1 1 ≠ 0 := by linarith [(hiter_props m).2.2.2.1]
      field_simp [h2d]; ring
    rw [h11_eq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (hratio_tend.div ((tendsto_const_nhds (x := (1 : ℝ))).add hratio_tend) (by norm_num))
  have h00_tend : Filter.Tendsto (fun m ↦ (step^[m] M₀) 0 0) Filter.atTop (nhds 2) := by
    have h00_eq : (fun m ↦ (step^[m] M₀) 0 0) = fun m ↦ 3 - (step^[m] M₀) 1 1 := funext fun m ↦ by
      have htr := (hiter_props m).2.1; rw [Matrix.trace_fin_two] at htr; linarith
    rw [h00_eq]; have hlim := (tendsto_const_nhds (x := (3 : ℝ))).sub h11_tend
    norm_num at hlim; exact hlim
  have h01_sq_tend : Filter.Tendsto (fun m ↦ (step^[m] M₀) 0 1 ^ 2) Filter.atTop (nhds 0) := by
    have h01_eq : (fun m ↦ (step^[m] M₀) 0 1 ^ 2) = fun m ↦
        ((step^[m] M₀) 1 1 - 1) * (2 - (step^[m] M₀) 1 1) := funext fun m ↦ by
      have htr := (hiter_props m).2.1; have hdet := (hiter_props m).2.2.1
      have h10 : (step^[m] M₀) 1 0 = (step^[m] M₀) 0 1 :=
        (by simpa using congrFun (congrFun (hiter_props m).1.isHermitian.eq 1) 0 :
          (step^[m] M₀) 0 1 = (step^[m] M₀) 1 0).symm
      rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two, h10, ← sq] at hdet
      have h00 : (step^[m] M₀) 0 0 = 3 - (step^[m] M₀) 1 1 := by linarith
      rw [h00] at hdet; linarith
    rw [h01_eq]; simpa using (h11_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).sub h11_tend)
  have h01_tend : Filter.Tendsto (fun m ↦ (step^[m] M₀) 0 1) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun m ↦ ‖(step^[m] M₀) 0 1‖) = fun m ↦ Real.sqrt ((step^[m] M₀) 0 1 ^ 2) from
        funext fun m ↦ by rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]]
    simpa using h01_sq_tend.sqrt
  have h10_tend : Filter.Tendsto (fun m ↦ (step^[m] M₀) 1 0) Filter.atTop (nhds 0) :=
    h01_tend.congr fun m ↦ by simpa using congrFun (congrFun (hiter_props m).1.isHermitian.eq 1) 0
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [h00_tend, h01_tend, h10_tend, h11_tend]

/-- **QR and LR axiom satisfaction and unstable fixed-point witnesses on `2 × 2` PSD matrices**:
1. `qrIterStep` preserves the PSD cone (Axiom 1) and orthogonal similarity (Axiom 2), has only
   diagonal PSD fixed points (Axiom 4), and fixes every PSD diagonal matrix;
2. `lrCholeskyStep` satisfies the exact same four properties;
3. Along the sequence of positive-definite matrices `M_k → diag(1, 2)` obtained by small planar
   rotations of `diag(1, 2)`, both `qrIterStep^[m] M_k` and `lrCholeskyStep^[m] M_k` converge to
   `diag(2, 1) ≠ diag(1, 2)` for every `k : ℕ`, witnessing the instability of `diag(1, 2)`. -/
theorem exists_qr_lr_axioms_witnesses :
    ((∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosSemidef → (qrIterStep M).PosSemidef) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosSemidef → OrthogonallySimilar M (qrIterStep M)) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosSemidef → qrIterStep M = M → M.IsDiag) ∧
      (∀ D : Matrix (Fin 2) (Fin 2) ℝ, D.PosSemidef → D.IsDiag → qrIterStep D = D)) ∧
    ((∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosSemidef → (lrCholeskyStep M).PosSemidef) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosSemidef → OrthogonallySimilar M (lrCholeskyStep M)) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosSemidef → lrCholeskyStep M = M → M.IsDiag) ∧
      (∀ D : Matrix (Fin 2) (Fin 2) ℝ, D.PosSemidef → D.IsDiag → lrCholeskyStep D = D)) ∧
    (∃ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      let D_unstable : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 2
      let D_stable : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
      D_stable ≠ D_unstable ∧
      (∀ k : ℕ, (M k).PosDef) ∧
      Filter.Tendsto M Filter.atTop (nhds D_unstable) ∧
      (∀ k : ℕ, Filter.Tendsto (fun m ↦ qrIterStep^[m] (M k)) Filter.atTop (nhds D_stable)) ∧
      (∀ k : ℕ, Filter.Tendsto (fun m ↦ lrCholeskyStep^[m] (M k))
        Filter.atTop (nhds D_stable))) := by
  refine ⟨⟨fun _ hM ↦ qrIterStep_posSemidef hM, fun M _ ↦ qrIterStep_orthogonallySimilar M,
      fun _ hM hfix ↦ (qrIterStep_eq_self_iff_isDiag hM).mp hfix,
      fun _ hD hdiag ↦ qrIterStep_of_isDiag hD hdiag⟩,
    ⟨fun M _ ↦ lrCholeskyStep_posSemidef M, fun _ hM ↦ lrCholeskyStep_orthogonallySimilar hM,
      fun _ hM hfix ↦ (lrCholeskyStep_eq_self_iff_isDiag hM).mp hfix,
      fun _ hD hdiag ↦ lrCholeskyStep_of_isDiag hD hdiag⟩, ?_⟩
  let D_unstable : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 2
  let D_stable : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos (θ k) else -Real.sin (θ k))
    else (if j = 0 then Real.sin (θ k) else Real.cos (θ k))
  let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ (Q k)ᵀ * D_unstable * Q k
  have hQ_orth : ∀ k : ℕ, Q k ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    intro k; rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j
    · simpa [Q, Matrix.mul_apply] using
        (by linear_combination Real.cos_sq_add_sin_sq (θ k) :
          Real.cos (θ k) * Real.cos (θ k) + -Real.sin (θ k) * (-Real.sin (θ k)) = 1)
    · simpa [Q, Matrix.mul_apply] using (by ring :
        Real.cos (θ k) * Real.sin (θ k) + -Real.sin (θ k) * Real.cos (θ k) = 0)
    · simpa [Q, Matrix.mul_apply] using (by ring :
        Real.sin (θ k) * Real.cos (θ k) + Real.cos (θ k) * (-Real.sin (θ k)) = 0)
    · simpa [Q, Matrix.mul_apply] using
        (by linear_combination Real.sin_sq_add_cos_sq (θ k) :
          Real.sin (θ k) * Real.sin (θ k) + Real.cos (θ k) * Real.cos (θ k) = 1)
  have hD_pd : D_unstable.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hsim : ∀ k : ℕ, OrthogonallySimilar D_unstable (M k) := fun k ↦
    orthogonallySimilar_iff.mpr ⟨Q k, hQ_orth k, rfl⟩
  have hM_pd : ∀ k : ℕ, (M k).PosDef := fun k ↦ (hsim k).posDef hD_pd
  have htr_M : ∀ k : ℕ, (M k).trace = 3 := fun k ↦ by
    rw [← (hsim k).trace_eq]; simp [D_unstable]; norm_num
  have hdet_M : ∀ k : ℕ, (M k).det = 2 := fun k ↦ by
    rw [← (hsim k).det_eq]; simp [D_unstable]
  have hθ_tend : Filter.Tendsto θ Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hQ_tend : Filter.Tendsto Q Filter.atTop (nhds 1) := by
    have hcos : Filter.Tendsto (fun k ↦ Real.cos (θ k)) Filter.atTop (nhds 1) :=
      by simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hθ_tend
    have hsin : Filter.Tendsto (fun k ↦ Real.sin (θ k)) Filter.atTop (nhds 0) :=
      by simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp hθ_tend
    have hneg : Filter.Tendsto (fun k ↦ -Real.sin (θ k)) Filter.atTop (nhds 0) :=
      by simpa using hsin.neg
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Q, hcos, hsin, hneg]
  have hM_tend : Filter.Tendsto M Filter.atTop (nhds D_unstable) := by
    have hcont_conj : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ Xᵀ * D_unstable * X) :=
      continuous_matrix_mul_fun (continuous_matrix_mul_fun continuous_id.matrix_transpose
        continuous_const) continuous_id
    simpa [M, Function.comp_def] using (hcont_conj.tendsto 1).comp hQ_tend
  have h11_bounds : ∀ k : ℕ, (M k) 1 1 < 2 ∧ 1 < (M k) 1 1 := by
    intro k; have hθ_pos : 0 < θ k := div_pos zero_lt_one (by positivity)
    have hθ_lt : θ k < Real.pi / 2 := by
      have h1 : θ k ≤ 1 / 2 := by
        dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      linarith [Real.pi_gt_three]
    have hsin_pos : 0 < Real.sin (θ k) := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
    have hcos_pos : 0 < Real.cos (θ k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
    have h11_eq : (M k) 1 1 = Real.sin (θ k) ^ 2 + 2 * Real.cos (θ k) ^ 2 := by
      simp only [M, Q, D_unstable, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero]; ring
    have hcs : Real.sin (θ k) ^ 2 + Real.cos (θ k) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ k)
    rw [h11_eq]; refine ⟨?_, ?_⟩ <;> nlinarith [sq_pos_of_pos hsin_pos, sq_pos_of_pos hcos_pos]
  refine ⟨M, fun heq ↦ by have h00 := congrFun (congrFun heq 0) 0; simp at h00,
    hM_pd, hM_tend, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact tendsto_diag_stable_of_ratio_decay (fun _ hA ↦ qrIterStep_orthogonallySimilar _)
      (fun A hHerm htr hdet hlt hgt ↦
        let r := qrIterStep_fin_two_step_ratio hHerm htr hdet hlt hgt; ⟨r.1, r.2.1, Or.inr r.2.2⟩)
      (hM_pd k) (htr_M k) (hdet_M k) (h11_bounds k).1 (h11_bounds k).2
  · exact tendsto_diag_stable_of_ratio_decay (fun _ hA ↦ lrCholeskyStep_orthogonallySimilar hA)
      (fun A hHerm htr hdet hlt hgt ↦
        let r := lrCholeskyStep_fin_two_step_ratio hHerm htr hdet hlt hgt
        ⟨r.1, r.2.1, Or.inl r.2.2⟩)
      (hM_pd k) (htr_M k) (hdet_M k) (h11_bounds k).1 (h11_bounds k).2

end CounterexampleAndWitnesses
end Papers.arxiv_2204_00383
