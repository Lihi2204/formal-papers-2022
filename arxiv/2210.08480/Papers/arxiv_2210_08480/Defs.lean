module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Controllable Zonotopes and Analytical Volume Factors

This module formalizes the core geometric, dynamical, and algebraic objects from Sections 2–4 of
`arXiv:2210.08480v1`:

- **Matrix zonotopes and submatrix determinant sums** (`matrixZonotope`, `zonotopeDetSum`): the
  column-spanned `[0, 1]`-zonotope `C_q(Z_m)` of a generator matrix `Z ∈ ℝ^{n × m}`, built on
  `Convex.zonotope`, its unit-cube image `(Z *ᵥ ·) '' [0, 1]^m`, and the sum of absolute
  determinants of ordered `n × n` column submatrices.
- **Linear discrete-time (LDT) systems and controllable/reachable regions** (`ldtNextState`,
  `reachableRegion`, `controllabilityZonotope`, `narrowControllableRegion`,
  `infiniteReachableRegion`, `singleInputMatrix`, `singleInputControllabilityMatrix`,
  `singleInputReachableRegion`, `singleInputNarrowRegion`, `singleInputInfiniteReachableRegion`):
  the state transition `x_{k+1} = A x_k + B u_k`, equivalence with `Matrix.controlTrajectory` under
  `[-1, 1]`-bounded inputs, `[0, 1]`-parameterized controllability zonotopes, narrow controllable
  regions, infinite-horizon reachable unions, and single-input (`r = 1`) bridges.
- **Quasi-Vandermonde matrices and analytical subset factors** (`quasiVandermondeMatrix`,
  `quasiVandermondeDet`, `volumeFactorSum`, `upsilonProd`, `upsilonPow`, `upsilonZPow`,
  `phiFactor`, `phiFull`, `phiAbsFull`, `signCoeff`, `analyticalVolumeSum`, `crossFactor`): the
  quasi-Vandermonde determinant `F_{λ_1 ⋯ λ_n}^{k_1 ⋯ k_n}`, the ordered-tuple determinant sum
  `V_N^{λ_1 ⋯ λ_n}`, field-polymorphic subset products `Υ_J` and rational distribution factors `Φ_J`
  (covering both `ℂ` in Lemma 2 and `ℝ` throughout the volume theorems), the sign coefficients
  `c_J^{(n)}`, the closed-form subset sum, and the cross-subset factor `F_J^K`.

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2210_08480.matrixZonotope`, `Papers.arxiv_2210_08480.zonotopeDetSum`:
  column-spanned `[0, 1]`-zonotope and ordered `n × n` minor sum.
- `Papers.arxiv_2210_08480.reachableRegion`,
  `Papers.arxiv_2210_08480.mem_reachableRegion_iff_exists_controlTrajectory`,
  `Papers.arxiv_2210_08480.controllabilityZonotope`,
  `Papers.arxiv_2210_08480.narrowControllableRegion`,
  `Papers.arxiv_2210_08480.infiniteReachableRegion`,
  `Papers.arxiv_2210_08480.singleInputControllabilityMatrix`,
  `Papers.arxiv_2210_08480.singleInputReachableRegion`: finite-time and infinite-time
  reachable/controllable regions and trajectory characterization.
- `Papers.arxiv_2210_08480.quasiVandermondeMatrix`,
  `Papers.arxiv_2210_08480.quasiVandermondeDet`,
  `Papers.arxiv_2210_08480.volumeFactorSum`,
  `Papers.arxiv_2210_08480.phiFactor`, `Papers.arxiv_2210_08480.signCoeff`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum`, `Papers.arxiv_2210_08480.crossFactor`:
  quasi-Vandermonde determinants and closed-form subset-sum volume factors.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{de:d22020101}`, `\label{eq:e220202}`:
  `Papers.arxiv_2210_08480.matrixZonotope`,
  `Papers.arxiv_2210_08480.matrixZonotope_eq_image_Icc`,
  `Papers.arxiv_2210_08480.zonotopeDetSum`.
- `\label{eq:e220204}`, `\label{th:t22020103}`:
  `Papers.arxiv_2210_08480.ldtNextState`, `Papers.arxiv_2210_08480.reachableRegion`,
  `Papers.arxiv_2210_08480.mem_reachableRegion_iff_exists_controlTrajectory`,
  `Papers.arxiv_2210_08480.controllabilityZonotope`,
  `Papers.arxiv_2210_08480.narrowControllableRegion`,
  `Papers.arxiv_2210_08480.infiniteReachableRegion`,
  `Papers.arxiv_2210_08480.singleInputMatrix`,
  `Papers.arxiv_2210_08480.singleInputControllabilityMatrix`,
  `Papers.arxiv_2210_08480.singleInputReachableRegion`,
  `Papers.arxiv_2210_08480.singleInputNarrowRegion`,
  `Papers.arxiv_2210_08480.singleInputInfiniteReachableRegion`,
  `Papers.arxiv_2210_08480.singleInputControllabilityZonotope_eq_matrixZonotope`,
  `Papers.arxiv_2210_08480.singleInputReachableRegion_eq_image_Icc`,
  `Papers.arxiv_2210_08480.singleInputReachableRegion_eq_vadd_smul_matrixZonotope`.
- `\label{eq:e220218}`, `\label{eq:e220243}`–`\label{eq:e220248}`:
  `Papers.arxiv_2210_08480.quasiVandermondeMatrix`,
  `Papers.arxiv_2210_08480.quasiVandermondeDet`, `Papers.arxiv_2210_08480.volumeFactorSum`,
  `Papers.arxiv_2210_08480.upsilonProd`, `Papers.arxiv_2210_08480.upsilonPow`,
  `Papers.arxiv_2210_08480.upsilonZPow`, `Papers.arxiv_2210_08480.phiFactor`,
  `Papers.arxiv_2210_08480.phiFull`, `Papers.arxiv_2210_08480.phiAbsFull`,
  `Papers.arxiv_2210_08480.signCoeff`, `Papers.arxiv_2210_08480.analyticalVolumeSum`,
  `Papers.arxiv_2210_08480.crossFactor`.

## Formalization Notes

- In `\label{de:d22020102}`, the display writes the `[-1, 1]`-bounded
  reachable region `R_N^d(A)` and the `[0, 1]`-parameterized zonotope `C(P_N^d)` as equal sets,
  whereas `R_N^d(A)` is the translate of `2 • C(P_N^d)` by `-P_N^d 1` (producing the factor `2^n`
  in `\label{eq:e220214}` and `\label{eq:e220242}`); both sets and their affine scaling bridge are
  defined explicitly here, and a concrete counterexample to direct set equality is proved in
  `Papers.arxiv_2210_08480.ZonotopeVolume`.
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix
open scoped Pointwise

/-! ### 1. Matrix zonotopes and determinant sums -/

/-- The matrix zonotope `C_q(Z_m) = {∑ j, c_j z_j | ∀ j, c_j ∈ [0, 1]}` spanned by the columns of a
matrix `Z : Matrix (Fin n) (Fin m) ℝ`. -/
def matrixZonotope {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) : Set (Fin n → ℝ) :=
  Convex.zonotope Finset.univ (fun j : Fin m ↦ Z.col j)

/-- Definitional unfolding of `matrixZonotope`. -/
theorem matrixZonotope_def {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    matrixZonotope Z = Convex.zonotope Finset.univ (fun j : Fin m ↦ Z.col j) := by rfl

/-- Membership criterion for `matrixZonotope`. -/
@[simp, grind =]
theorem mem_matrixZonotope_iff {n m : ℕ} {Z : Matrix (Fin n) (Fin m) ℝ} {x : Fin n → ℝ} :
    x ∈ matrixZonotope Z ↔
      ∃ c : Fin m → ℝ, (∀ j : Fin m, 0 ≤ c j ∧ c j ≤ 1) ∧ ∑ j : Fin m, c j • Z.col j = x := by
  simp [matrixZonotope_def]

/-- The linear combination `∑ j, c j • Z.col j` of the columns of `Z` coincides with `Z *ᵥ c`. -/
theorem sum_smul_col_eq_mulVec {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (c : Fin m → ℝ) :
    ∑ j : Fin m, c j • Z.col j = Z *ᵥ c := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The matrix zonotope `matrixZonotope Z` equals the linear image `(fun c ↦ Z *ᵥ c) '' Set.Icc 0 1`
of the unit cube `[0, 1]^m`. -/
theorem matrixZonotope_eq_image_Icc {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    matrixZonotope Z = (fun c : Fin m → ℝ ↦ Z *ᵥ c) '' Set.Icc 0 1 := by
  ext x
  simp only [mem_matrixZonotope_iff, Set.mem_image, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply, sum_smul_col_eq_mulVec, forall_and]

/-- The sum `∑_{ι : Fin n ↪o Fin m} |det(Z_{·, ι})|` of the absolute determinants of all ordered
`n × n` column submatrices of `Z : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def zonotopeDetSum {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ ι : Fin n ↪o Fin m, |(Z.submatrix id ι).det|

/-- Definitional unfolding of `zonotopeDetSum`. -/
theorem zonotopeDetSum_def {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    zonotopeDetSum Z = ∑ ι : Fin n ↪o Fin m, |(Z.submatrix id ι).det| := by rfl

/-- The determinant sum `zonotopeDetSum Z` is always nonnegative. -/
theorem zonotopeDetSum_nonneg {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ zonotopeDetSum Z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-! ### 2. Linear discrete-time (LDT) systems and controllable/reachable regions -/

/-- One-step state transition `x_{k+1} = A x_k + B u_k` of a linear discrete-time (LDT) system with
state matrix `A` and input matrix `B`. -/
def ldtNextState {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (x : Fin n → ℝ) (u : Fin r → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Definitional unfolding of `ldtNextState`. -/
theorem ldtNextState_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (x : Fin n → ℝ) (u : Fin r → ℝ) :
    ldtNextState A B x u = A *ᵥ x + B *ᵥ u := by rfl

/-- Coordinatewise evaluation of `ldtNextState`. -/
@[simp, grind =]
theorem ldtNextState_apply {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (x : Fin n → ℝ) (u : Fin r → ℝ) (i : Fin n) :
    ldtNextState A B x u i = (A *ᵥ x) i + (B *ᵥ u) i := by rfl

/-- Compatibility of `ldtNextState` with `Matrix.controlTrajectory`. -/
theorem controlTrajectory_succ_eq_ldtNextState {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin r → ℝ) (k : ℕ) :
    Matrix.controlTrajectory A B x₀ u (k + 1) =
      ldtNextState A B (Matrix.controlTrajectory A B x₀ u k) (u k) := by
  rw [Matrix.controlTrajectory_succ, ldtNextState_def]

/-- The `N`-step reachable (broad controllable) region
`R_N^d(A, B) = {∑_{k=0}^{N-1} A^k B u_k | ∀ k, ‖u_k‖_∞ ≤ 1}` generated by the matrix pair `(A, B)`
with `[-1, 1]`-bounded inputs. -/
def reachableRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (N : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ u : Fin N → Fin r → ℝ, (∀ k j, |u k j| ≤ 1) ∧
    ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ u k = x}

/-- Definitional unfolding of `reachableRegion`. -/
theorem reachableRegion_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (N : ℕ) :
    reachableRegion A B N =
      {x | ∃ u : Fin N → Fin r → ℝ, (∀ k j, |u k j| ≤ 1) ∧
        ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ u k = x} := by rfl

/-- Membership criterion for `reachableRegion`. -/
@[simp, grind =]
theorem mem_reachableRegion_iff {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {N : ℕ} {x : Fin n → ℝ} :
    x ∈ reachableRegion A B N ↔
      ∃ u : Fin N → Fin r → ℝ, (∀ k j, |u k j| ≤ 1) ∧
        ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ u k = x := by rfl

/-- Dynamical characterization of `reachableRegion A B N`: `x ∈ reachableRegion A B N` if and only
if `x` is reached at step `N` from initial state `0` along `Matrix.controlTrajectory A B 0 u` for
some `[-1, 1]`-bounded control sequence `u : ℕ → Fin r → ℝ`. -/
theorem mem_reachableRegion_iff_exists_controlTrajectory {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin r) ℝ} {N : ℕ} {x : Fin n → ℝ} :
    x ∈ reachableRegion A B N ↔
      ∃ u : ℕ → Fin r → ℝ, (∀ k < N, ∀ j, |u k j| ≤ 1) ∧
        Matrix.controlTrajectory A B 0 u N = x := by
  rw [mem_reachableRegion_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun k ↦ if hk : k < N then u ⟨N - 1 - k, by omega⟩ else 0,
      fun k hk j ↦ by simp [hk, hu], ?_⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
      ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (Fin.rev k : ℕ) < N := (Fin.rev k).2
    have hidx : N - 1 - (Fin.rev k : ℕ) = (k : ℕ) := by
      have := k.2; rw [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply, hk, ↓reduceDIte]
    congr 2
    · exact congrArg (A ^ ·) hidx
    · ext; exact hidx
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun k ↦ u (N - 1 - (k : ℕ)),
      fun k j ↦ hu (N - 1 - (k : ℕ)) (by have := k.2; omega) j, ?_⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
      ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : N - 1 - (Fin.rev k : ℕ) = (k : ℕ) := by
      have := k.2; rw [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply]
    rw [hidx, Fin.val_rev, show N - ((k : ℕ) + 1) = N - 1 - (k : ℕ) by omega]

/-- Monotonicity of `reachableRegion A B` with respect to the horizon `N`: every state reachable in
`N` steps is also reachable in `M` steps when `N ≤ M` (by zero-padding the input sequence). -/
theorem reachableRegion_mono {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) : Monotone (reachableRegion A B) := by
  intro N M hNM x hx
  rcases mem_reachableRegion_iff.mp hx with ⟨u, hu, rfl⟩
  refine mem_reachableRegion_iff.mpr
    ⟨fun k ↦ if hk : (k : ℕ) < N then u ⟨(k : ℕ), hk⟩ else 0,
     fun k j ↦ by
       dsimp only
       split_ifs with hk
       · exact hu ⟨(k : ℕ), hk⟩ j
       · simp,
     ?_⟩
  let e : Fin N ↪ Fin M :=
    ⟨fun k ↦ ⟨(k : ℕ), Nat.lt_of_lt_of_le k.2 hNM⟩,
     fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hval : ((e k : Fin M) : ℕ) = (k : ℕ) := rfl
    simp only [hval, k.2, ↓reduceDIte, Fin.eta]
  · intro k _ hk
    have hnot : ¬ (k : ℕ) < N := fun hlt ↦
      hk (Finset.mem_map.mpr ⟨⟨(k : ℕ), hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hnot]

/-- The `[0, 1]`-parameterized `N`-step controllability zonotope
`{∑_{k=0}^{N-1} A^k B c_k | ∀ k j, c_{k,j} ∈ [0, 1]}` generated by the matrix pair `(A, B)`. -/
def controllabilityZonotope {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (N : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ c : Fin N → Fin r → ℝ, (∀ k j, 0 ≤ c k j ∧ c k j ≤ 1) ∧
    ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ c k = x}

/-- Definitional unfolding of `controllabilityZonotope`. -/
theorem controllabilityZonotope_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    controllabilityZonotope A B N =
      {x | ∃ c : Fin N → Fin r → ℝ, (∀ k j, 0 ≤ c k j ∧ c k j ≤ 1) ∧
        ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ c k = x} := by rfl

/-- Membership criterion for `controllabilityZonotope`. -/
@[simp, grind =]
theorem mem_controllabilityZonotope_iff {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {N : ℕ} {x : Fin n → ℝ} :
    x ∈ controllabilityZonotope A B N ↔
      ∃ c : Fin N → Fin r → ℝ, (∀ k j, 0 ≤ c k j ∧ c k j ≤ 1) ∧
        ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ c k = x := by rfl

/-- The `N`-step narrow controllable (recovery) region
`R_N^c(A, B) = {∑_{k=0}^{N-1} (A⁻¹)^{N-k} B u_k | ∀ k, ‖u_k‖_∞ ≤ 1}` generated by `(A, B)`. -/
def narrowControllableRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ u : Fin N → Fin r → ℝ, (∀ k j, |u k j| ≤ 1) ∧
    ∑ k : Fin N, ((A⁻¹) ^ (N - (k : ℕ)) * B) *ᵥ u k = x}

/-- Definitional unfolding of `narrowControllableRegion`. -/
theorem narrowControllableRegion_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (N : ℕ) :
    narrowControllableRegion A B N =
      {x | ∃ u : Fin N → Fin r → ℝ, (∀ k j, |u k j| ≤ 1) ∧
        ∑ k : Fin N, ((A⁻¹) ^ (N - (k : ℕ)) * B) *ᵥ u k = x} := by rfl

/-- Membership criterion for `narrowControllableRegion`. -/
@[simp, grind =]
theorem mem_narrowControllableRegion_iff {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {N : ℕ} {x : Fin n → ℝ} :
    x ∈ narrowControllableRegion A B N ↔
      ∃ u : Fin N → Fin r → ℝ, (∀ k j, |u k j| ≤ 1) ∧
        ∑ k : Fin N, ((A⁻¹) ^ (N - (k : ℕ)) * B) *ᵥ u k = x := by rfl

/-- The infinite-time reachable region `R_∞^d(A, B) = ⋃_{N : ℕ} R_N^d(A, B)` consisting of all
states reachable from the origin in finitely many steps under `[-1, 1]`-bounded inputs. -/
def infiniteReachableRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) : Set (Fin n → ℝ) :=
  ⋃ N : ℕ, reachableRegion A B N

/-- Definitional unfolding of `infiniteReachableRegion`. -/
theorem infiniteReachableRegion_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    infiniteReachableRegion A B = ⋃ N : ℕ, reachableRegion A B N := by rfl

/-- Membership criterion for `infiniteReachableRegion`. -/
@[simp, grind =]
theorem mem_infiniteReachableRegion_iff {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} :
    x ∈ infiniteReachableRegion A B ↔ ∃ N : ℕ, x ∈ reachableRegion A B N := by
  rw [infiniteReachableRegion_def, Set.mem_iUnion]

/-- The `n × 1` single-input matrix associated with an input vector `b : Fin n → ℝ`. -/
def singleInputMatrix {n : ℕ} (b : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ b i

/-- Definitional unfolding of `singleInputMatrix`. -/
theorem singleInputMatrix_def {n : ℕ} (b : Fin n → ℝ) :
    singleInputMatrix b = Matrix.of fun i _ ↦ b i := by rfl

/-- Entrywise evaluation of `singleInputMatrix`. -/
@[simp, grind =]
theorem singleInputMatrix_apply {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    singleInputMatrix b i j = b i := by rfl

/-- The single-input `N`-step controllability generator matrix
`P_N^d = [b, A b, …, A^{N-1} b] ∈ ℝ^{n × N}`. -/
def singleInputControllabilityMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (N : ℕ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i (k : Fin N) ↦ ((A ^ (k : ℕ)) *ᵥ b) i

/-- Definitional unfolding of `singleInputControllabilityMatrix`. -/
theorem singleInputControllabilityMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (N : ℕ) :
    singleInputControllabilityMatrix A b N =
      Matrix.of fun i (k : Fin N) ↦ ((A ^ (k : ℕ)) *ᵥ b) i := by rfl

/-- Entrywise evaluation of `singleInputControllabilityMatrix`. -/
@[simp, grind =]
theorem singleInputControllabilityMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (N : ℕ) (i : Fin n) (k : Fin N) :
    singleInputControllabilityMatrix A b N i k = ((A ^ (k : ℕ)) *ᵥ b) i := by rfl

/-- The `k`-th column of `singleInputControllabilityMatrix A b N` is `A^k *ᵥ b`. -/
@[simp]
theorem singleInputControllabilityMatrix_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (N : ℕ) (k : Fin N) :
    (singleInputControllabilityMatrix A b N).col k = (A ^ (k : ℕ)) *ᵥ b := by rfl

/-- The `N`-step reachable region `R_N^d(A, b)` of a single-input LDT system `(A, b)`. -/
def singleInputReachableRegion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (N : ℕ) : Set (Fin n → ℝ) :=
  reachableRegion A (singleInputMatrix b) N

/-- Definitional unfolding of `singleInputReachableRegion`. -/
theorem singleInputReachableRegion_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (N : ℕ) :
    singleInputReachableRegion A b N = reachableRegion A (singleInputMatrix b) N := by rfl

/-- Monotonicity of `singleInputReachableRegion A b` in the horizon `N`. -/
theorem singleInputReachableRegion_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Monotone (singleInputReachableRegion A b) :=
  reachableRegion_mono A (singleInputMatrix b)

/-- The `N`-step narrow controllable region `R_N^c(A, b)` of a single-input LDT system `(A, b)`. -/
def singleInputNarrowRegion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (N : ℕ) : Set (Fin n → ℝ) :=
  narrowControllableRegion A (singleInputMatrix b) N

/-- Definitional unfolding of `singleInputNarrowRegion`. -/
theorem singleInputNarrowRegion_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (N : ℕ) :
    singleInputNarrowRegion A b N = narrowControllableRegion A (singleInputMatrix b) N := by rfl

/-- The infinite-time reachable region `R_∞^d(A, b) = ⋃_{N : ℕ} R_N^d(A, b)` of a single-input LDT
system `(A, b)`. -/
def singleInputInfiniteReachableRegion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  infiniteReachableRegion A (singleInputMatrix b)

/-- Definitional unfolding of `singleInputInfiniteReachableRegion`. -/
theorem singleInputInfiniteReachableRegion_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) :
    singleInputInfiniteReachableRegion A b =
      infiniteReachableRegion A (singleInputMatrix b) := by rfl

/-- `singleInputInfiniteReachableRegion A b` equals `⋃ N : ℕ, singleInputReachableRegion A b N`. -/
theorem singleInputInfiniteReachableRegion_eq_iUnion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) :
    singleInputInfiniteReachableRegion A b = ⋃ N : ℕ, singleInputReachableRegion A b N := by rfl

private lemma mul_singleInputMatrix_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (v : Fin 1 → ℝ) :
    (M * singleInputMatrix b) *ᵥ v = v 0 • (M *ᵥ b) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, Finset.mul_sum]

private lemma neg_mulVec_one_add_two_smul {n N : ℕ} (P : Matrix (Fin n) (Fin N) ℝ)
    (c : Fin N → ℝ) :
    -(P *ᵥ 1) + (2 : ℝ) • (P *ᵥ c) = P *ᵥ fun k ↦ 2 * c k - 1 := by
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Pi.one_apply, mul_one, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a single-input system `(A, b)`, the `[0, 1]`-parameterized controllability zonotope
`controllabilityZonotope A (singleInputMatrix b) N` equals the matrix zonotope of
`singleInputControllabilityMatrix A b N`. -/
theorem singleInputControllabilityZonotope_eq_matrixZonotope {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (N : ℕ) :
    controllabilityZonotope A (singleInputMatrix b) N =
      matrixZonotope (singleInputControllabilityMatrix A b N) := by
  ext x
  simp only [mem_controllabilityZonotope_iff, mem_matrixZonotope_iff,
    mul_singleInputMatrix_mulVec, singleInputControllabilityMatrix_col]
  exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨fun k ↦ c k 0, fun k ↦ hc k 0, hx⟩,
    fun ⟨c, hc, hx⟩ ↦ ⟨fun k _ ↦ c k, fun k _ ↦ hc k, hx⟩⟩

/-- The single-input reachable region `singleInputReachableRegion A b N` equals the linear image
`(fun u ↦ singleInputControllabilityMatrix A b N *ᵥ u) '' Set.Icc (-1) 1` of `[-1, 1]^N`. -/
theorem singleInputReachableRegion_eq_image_Icc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (N : ℕ) :
    singleInputReachableRegion A b N =
      (fun u : Fin N → ℝ ↦ singleInputControllabilityMatrix A b N *ᵥ u) '' Set.Icc (-1) 1 := by
  ext x
  simp only [singleInputReachableRegion_def, mem_reachableRegion_iff, Set.mem_image, Set.mem_Icc,
    Pi.le_def, Pi.neg_apply, Pi.one_apply, mul_singleInputMatrix_mulVec, ← abs_le, ← forall_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun k ↦ u k 0, fun k ↦ hu k 0, by rw [← sum_smul_col_eq_mulVec]; rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun k _ ↦ u k, fun k _ ↦ hu k, by rw [← sum_smul_col_eq_mulVec]; rfl⟩

/-- The single-input reachable region `singleInputReachableRegion A b N` is the translate by
`-(P_N *ᵥ 1)` of the factor-`2` dilation `(2 : ℝ) • matrixZonotope P_N`, where
`P_N = singleInputControllabilityMatrix A b N`. -/
theorem singleInputReachableRegion_eq_vadd_smul_matrixZonotope {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (N : ℕ) :
    singleInputReachableRegion A b N =
      (-(singleInputControllabilityMatrix A b N *ᵥ 1)) +ᵥ
        (2 : ℝ) • matrixZonotope (singleInputControllabilityMatrix A b N) := by
  set P := singleInputControllabilityMatrix A b N
  rw [singleInputReachableRegion_eq_image_Icc, matrixZonotope_eq_image_Icc]
  ext x
  simp only [Set.mem_image, Set.mem_Icc, Pi.le_def, Pi.neg_apply, Pi.one_apply, Pi.zero_apply,
    Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine ⟨(2 : ℝ) • (P *ᵥ fun k ↦ (u k + 1) / 2),
      ⟨P *ᵥ fun k ↦ (u k + 1) / 2, ⟨fun k ↦ (u k + 1) / 2,
        ⟨fun k ↦ by linarith [hu1 k], fun k ↦ by linarith [hu2 k]⟩, rfl⟩, rfl⟩, ?_⟩
    rw [neg_mulVec_one_add_two_smul]
    congr 1; ext k; ring
  · rintro ⟨_, ⟨_, ⟨c, ⟨hc0, hc1⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨fun k ↦ 2 * c k - 1,
      ⟨fun k ↦ by linarith [hc0 k], fun k ↦ by linarith [hc1 k]⟩,
      (neg_mulVec_one_add_two_smul P c).symm⟩

/-! ### 3. Quasi-Vandermonde matrices and analytical subset factors -/

/-- The `n × n` quasi-Vandermonde matrix `[λ_i^{k_j}]_{i, j}` associated with an eigenvalue tuple
`lam : Fin n → R` and an exponent tuple `k : Fin n → ℕ`. -/
def quasiVandermondeMatrix {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R)
    (k : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ lam i ^ k j

/-- Definitional unfolding of `quasiVandermondeMatrix`. -/
theorem quasiVandermondeMatrix_def {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R)
    (k : Fin n → ℕ) :
    quasiVandermondeMatrix lam k = Matrix.of fun i j ↦ lam i ^ k j := by rfl

/-- Entrywise evaluation of `quasiVandermondeMatrix`. -/
@[simp, grind =]
theorem quasiVandermondeMatrix_apply {R : Type*} [CommSemiring R] {n : ℕ} (lam : Fin n → R)
    (k : Fin n → ℕ) (i j : Fin n) :
    quasiVandermondeMatrix lam k i j = lam i ^ k j := by rfl

/-- The quasi-Vandermonde determinant `F_{λ_1 ⋯ λ_n}^{k_1 ⋯ k_n} = det [λ_i^{k_j}]_{i, j}`. -/
def quasiVandermondeDet {R : Type*} [CommRing R] {n : ℕ} (lam : Fin n → R) (k : Fin n → ℕ) : R :=
  (quasiVandermondeMatrix lam k).det

/-- Definitional unfolding of `quasiVandermondeDet`. -/
theorem quasiVandermondeDet_def {R : Type*} [CommRing R] {n : ℕ} (lam : Fin n → R)
    (k : Fin n → ℕ) :
    quasiVandermondeDet lam k = (quasiVandermondeMatrix lam k).det := by rfl

/-- For `n = 0`, `quasiVandermondeDet lam k = 1`. -/
@[simp]
theorem quasiVandermondeDet_fin_zero {R : Type*} [CommRing R] (lam : Fin 0 → R) (k : Fin 0 → ℕ) :
    quasiVandermondeDet lam k = 1 := by
  simp [quasiVandermondeDet_def]

/-- The sum `V_N^{λ_1 ⋯ λ_n} = ∑_{0 ≤ k_1 < ⋯ < k_n < N} F_{λ_1 ⋯ λ_n}^{k_1 ⋯ k_n}` of
quasi-Vandermonde determinants over all strictly increasing `n`-tuples in `Fin N`. -/
noncomputable def volumeFactorSum {R : Type*} [CommRing R] {n : ℕ} (N : ℕ) (lam : Fin n → R) : R :=
  ∑ ι : Fin n ↪o Fin N, quasiVandermondeDet lam (fun j ↦ (ι j : ℕ))

/-- Definitional unfolding of `volumeFactorSum`. -/
theorem volumeFactorSum_def {R : Type*} [CommRing R] {n : ℕ} (N : ℕ) (lam : Fin n → R) :
    volumeFactorSum N lam = ∑ ι : Fin n ↪o Fin N, quasiVandermondeDet lam (fun j ↦ (ι j : ℕ)) := by
  rfl

/-- The product `Υ_J = ∏_{i ∈ J} λ_i` of the elements indexed by `J ⊆ Fin n`. -/
def upsilonProd {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R) (J : Finset (Fin n)) : R :=
  ∏ i ∈ J, lam i

/-- Definitional unfolding of `upsilonProd`. -/
theorem upsilonProd_def {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R)
    (J : Finset (Fin n)) :
    upsilonProd lam J = ∏ i ∈ J, lam i := by rfl

@[simp]
theorem upsilonProd_empty {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R) :
    upsilonProd lam ∅ = 1 := by simp [upsilonProd_def]

@[simp]
theorem upsilonProd_singleton {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R) (i : Fin n) :
    upsilonProd lam {i} = lam i := by simp [upsilonProd_def]

/-- The `N`-th power product `Υ_J^N = ∏_{i ∈ J} λ_i^N` over `J ⊆ Fin n`. -/
def upsilonPow {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R) (J : Finset (Fin n))
    (N : ℕ) : R :=
  ∏ i ∈ J, lam i ^ N

/-- Definitional unfolding of `upsilonPow`. -/
theorem upsilonPow_def {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R)
    (J : Finset (Fin n)) (N : ℕ) :
    upsilonPow lam J N = ∏ i ∈ J, lam i ^ N := by rfl

@[simp]
theorem upsilonPow_empty {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R) (N : ℕ) :
    upsilonPow lam ∅ N = 1 := by simp [upsilonPow_def]

@[simp]
theorem upsilonPow_zero {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R)
    (J : Finset (Fin n)) :
    upsilonPow lam J 0 = 1 := by simp [upsilonPow_def]

/-- `upsilonPow lam J N` equals `(upsilonProd lam J) ^ N`. -/
theorem upsilonPow_eq_upsilonProd_pow {R : Type*} [CommMonoid R] {n : ℕ} (lam : Fin n → R)
    (J : Finset (Fin n)) (N : ℕ) :
    upsilonPow lam J N = upsilonProd lam J ^ N := by
  rw [upsilonPow_def, upsilonProd_def, Finset.prod_pow]

/-- The integer-exponent eigenvalue product `Υ_J^z = ∏_{i ∈ J} λ_i^z` over `J ⊆ Fin n`. -/
def upsilonZPow {K : Type*} [CommGroupWithZero K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) (z : ℤ) : K :=
  ∏ i ∈ J, lam i ^ z

/-- Definitional unfolding of `upsilonZPow`. -/
theorem upsilonZPow_def {K : Type*} [CommGroupWithZero K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) (z : ℤ) :
    upsilonZPow lam J z = ∏ i ∈ J, lam i ^ z := by rfl

@[simp]
theorem upsilonZPow_empty {K : Type*} [CommGroupWithZero K] {n : ℕ} (lam : Fin n → K) (z : ℤ) :
    upsilonZPow lam ∅ z = 1 := by simp [upsilonZPow_def]

@[simp]
theorem upsilonZPow_natCast {K : Type*} [CommGroupWithZero K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) (N : ℕ) :
    upsilonZPow lam J (N : ℤ) = upsilonPow lam J N := by simp [upsilonZPow_def, upsilonPow_def]

/-- The rational eigenvalue distribution factor
`Φ_J = (∏_{i < k in J} (λ_k - λ_i) / (1 - λ_i λ_k)) (∏_{i ∈ J} 1 / (1 - λ_i))` over any field `K`
for an index subset `J ⊆ Fin n`. -/
def phiFactor {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) (J : Finset (Fin n)) : K :=
  (∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)) *
    (∏ i ∈ J, 1 / (1 - lam i))

/-- Definitional unfolding of `phiFactor`. -/
theorem phiFactor_def {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) (J : Finset (Fin n)) :
    phiFactor lam J =
      (∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (1 - lam i * lam k)) *
        (∏ i ∈ J, 1 / (1 - lam i)) := by rfl

@[simp]
theorem phiFactor_empty {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) :
    phiFactor lam ∅ = 1 := by simp [phiFactor_def]

@[simp]
theorem phiFactor_singleton {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) (i : Fin n) :
    phiFactor lam {i} = 1 / (1 - lam i) := by
  rw [phiFactor_def, Finset.prod_singleton, Finset.prod_singleton]
  have hfilt : ({i} : Finset (Fin n)).filter (fun k ↦ i < k) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact lt_irrefl _
  rw [hfilt, Finset.prod_empty, one_mul]

/-- The full rational distribution factor `Φ_{λ_1 ⋯ λ_n} = phiFactor lam Finset.univ`. -/
def phiFull {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) : K := phiFactor lam Finset.univ

/-- Definitional unfolding of `phiFull`. -/
theorem phiFull_def {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) :
    phiFull lam = phiFactor lam Finset.univ := by rfl

/-- The infinite-time volume factor
`Φ_{λ_1 ⋯ λ_n}^{|·|} = (∏_{i < k} (λ_k - λ_i) / (1 - λ_i λ_k)) (∏_i 1 / (1 - |λ_i|))` with
`|λ_i|` in the single-eigenvalue denominators. -/
noncomputable def phiAbsFull {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
    (lam k - lam i) / (1 - lam i * lam k)) * (∏ i : Fin n, 1 / (1 - |lam i|))

/-- Definitional unfolding of `phiAbsFull`. -/
theorem phiAbsFull_def {n : ℕ} (lam : Fin n → ℝ) :
    phiAbsFull lam =
      (∏ i : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        (lam k - lam i) / (1 - lam i * lam k)) * (∏ i : Fin n, 1 / (1 - |lam i|)) := by rfl

/-- When all eigenvalues `lam i` are nonnegative, `phiAbsFull lam` coincides with `phiFull lam`. -/
theorem phiAbsFull_eq_phiFull_of_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    phiAbsFull lam = phiFull lam := by
  simp only [phiAbsFull_def, phiFull_def, phiFactor_def]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hlam i)]

/-- For any subset `J ⊆ Fin n`, the sum of 1-based indices `∑_{i ∈ J} (i + 1)` is bounded above by
`(n + 1) * J.card`. -/
theorem sum_index_le_mul_card {n : ℕ} (J : Finset (Fin n)) :
    ∑ i ∈ J, ((i : ℕ) + 1) ≤ (n + 1) * J.card := by
  calc ∑ i ∈ J, ((i : ℕ) + 1)
      ≤ ∑ _i ∈ J, (n + 1) := Finset.sum_le_sum fun i _ ↦ by omega
    _ = (n + 1) * J.card := by simp [mul_comm]

/-- The sign coefficient `c_J^{(n)} = (-1)^{(n + 1) |J| - ∑_{i ∈ J} (i + 1)}` associated with a
subset `J ⊆ Fin n`. -/
def signCoeff (n : ℕ) (J : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1))

/-- Definitional unfolding of `signCoeff`. -/
theorem signCoeff_def (n : ℕ) (J : Finset (Fin n)) :
    signCoeff n J = (-1 : ℝ) ^ ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1)) := by rfl

@[simp]
theorem signCoeff_empty (n : ℕ) : signCoeff n ∅ = 1 := by simp [signCoeff_def]

@[simp]
theorem abs_signCoeff (n : ℕ) (J : Finset (Fin n)) : |signCoeff n J| = 1 := by
  simp [signCoeff_def]

/-- The closed-form analytical volume sum
`∑_{J ⊆ Fin n} c_J^{(n)} Υ_J^N Φ_J Φ_{Jᶜ}`. -/
noncomputable def analyticalVolumeSum {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ J : Finset (Fin n), signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ

/-- Definitional unfolding of `analyticalVolumeSum`. -/
theorem analyticalVolumeSum_def {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) :
    analyticalVolumeSum N lam =
      ∑ J : Finset (Fin n),
        signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ := by rfl

/-- The cross-subset factor `F_J^K = ∏_{i ∈ J} ∏_{k ∈ K} (1 - λ_i λ_k) / (λ_k - λ_i)` between two
index subsets `J, K ⊆ Fin n`. -/
def crossFactor {F : Type*} [Field F] {n : ℕ} (lam : Fin n → F) (J K : Finset (Fin n)) : F :=
  ∏ i ∈ J, ∏ k ∈ K, (1 - lam i * lam k) / (lam k - lam i)

/-- Definitional unfolding of `crossFactor`. -/
theorem crossFactor_def {F : Type*} [Field F] {n : ℕ} (lam : Fin n → F)
    (J K : Finset (Fin n)) :
    crossFactor lam J K = ∏ i ∈ J, ∏ k ∈ K, (1 - lam i * lam k) / (lam k - lam i) := by rfl

@[simp]
theorem crossFactor_empty_left {F : Type*} [Field F] {n : ℕ} (lam : Fin n → F)
    (K : Finset (Fin n)) :
    crossFactor lam ∅ K = 1 := by simp [crossFactor_def]

@[simp]
theorem crossFactor_empty_right {F : Type*} [Field F] {n : ℕ} (lam : Fin n → F)
    (J : Finset (Fin n)) :
    crossFactor lam J ∅ = 1 := by simp [crossFactor_def]

end Papers.arxiv_2210_08480
