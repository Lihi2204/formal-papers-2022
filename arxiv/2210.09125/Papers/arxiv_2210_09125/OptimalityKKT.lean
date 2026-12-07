module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhong-Heng Tan and Zhenyue Zhang, "Stable Discrete Minimization of Conformal Energy for Disk
Conformal Parameterization", arXiv:2210.09125 (v1), https://arxiv.org/abs/2210.09125. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2210_09125.EnergySchur

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Karush–Kuhn–Tucker First-Order Optimality Conditions for Disk SDMCE

First-order Karush–Kuhn–Tucker (KKT) optimality conditions for both the full unit-disk SDMCE
optimization problem and its Schur-complement boundary reduction from Section 3.1
(, –, , lines
253–313) of Zhong-Heng Tan and Zhenyue Zhang, *Stable Discrete Minimization of Conformal Energy for
Disk Conformal Parameterization* (`arXiv:2210.09125v1`):

1. **Matrix KKT predicates, Schur equivalence, and algebraic properties**:
   `IsReducedKKTPoint`, `IsFullKKTPoint`, exact equivalence
   `isFullKKTPoint_iff_harmonicExt` under `IsUnit Lii`, unique closed-form Lagrange multiplier
   recovery `multiplier_eq_of_isReducedKKTPoint` / `unique_multiplier_of_isReducedKKTPoint`,
   tangential stationarity `rdot_mul_thetaMat_eq_zero_of_isReducedKKTPoint`, and the exact KKT
   objective identity `reducedSdmceObj_of_isReducedKKTPoint`.
2. **Strict Fréchet differentiability and Frobenius dual functionals on coordinate space**:
   Working on the canonical finite-dimensional Banach space `m → n → ℝ` (whose product topology
   coincides definitionally with `TopologicalSpace (Matrix m n ℝ)`), explicit strict Fréchet
   derivatives (`HasStrictFDerivAt`) for `dirichletEnergy`, `diskArea`, `reducedSdmceObj`,
   `fullDiskSdmceObj`, and the normalized unit-circle constraints
   `unitCircleCon i Fb = (1 / 2) * (rdot Fb Fb i - 1)` represented via `frobInnerCLM`.
3. **Unconditional LICQ and `Optimization.NonlinearProgram` bridge**:
   `reducedSdmceProgram`, `fullDiskSdmceProgram`, unconditional LICQ at every unit-circle boundary
   `hasLICQ_reducedSdmceProgram` / `hasLICQ_fullDiskSdmceProgram`, and exact equivalence between
   the abstract Banach-space `NonlinearProgram.IsKKTPoint` predicate and the matrix equations
   `IsReducedKKTPoint` / `IsFullKKTPoint`.
4. **First-order KKT necessity and existence of KKT global minimizers**:
   `existsUnique_isReducedKKTPoint_of_isLocalMinOn`,
   `existsUnique_isFullKKTPoint_of_isLocalMinOn`,
   `exists_minimizer_isReducedKKTPoint`, and `exists_minimizer_isFullKKTPoint`, requiring no
   external constraint qualification beyond symmetry of `S` (or `Lbbᵀ = Lbb` and `Lii.PosDef`).
5. **Concrete 5-vertex wheel-triangulation KKT witness (`Fin 4 ⊕ Fin 1`)**:
   Exact analytical verification (`wheel4_square_isReducedKKTPoint`,
   `wheel4_square_isFullKKTPoint`) that the regular inscribed square with zero harmonic center is
   a KKT point of both the reduced and full problems for every `μ : ℝ`, with constant Lagrange
   multiplier `λ_i = 3 - μ (π - 2)`.

## Main declarations

* `Papers.arxiv_2210_09125.reducedSdmceGrad`, `Papers.arxiv_2210_09125.IsReducedKKTPoint`,
  `Papers.arxiv_2210_09125.IsFullKKTPoint`,
  `Papers.arxiv_2210_09125.isFullKKTPoint_iff_harmonicExt`,
  `Papers.arxiv_2210_09125.multiplier_eq_of_isReducedKKTPoint`,
  `Papers.arxiv_2210_09125.unique_multiplier_of_isReducedKKTPoint`,
  `Papers.arxiv_2210_09125.rdot_mul_thetaMat_eq_zero_of_isReducedKKTPoint`,
  `Papers.arxiv_2210_09125.reducedSdmceObj_of_isReducedKKTPoint`.
* `Papers.arxiv_2210_09125.frobInnerCLM`,
  `Papers.arxiv_2210_09125.unitCircleCon`,
  `Papers.arxiv_2210_09125.unitCircleCon_eq_zero_iff`,
  `Papers.arxiv_2210_09125.forall_unitCircleCon_eq_zero_iff`,
  `Papers.arxiv_2210_09125.hasStrictFDerivAt_dirichletEnergy`,
  `Papers.arxiv_2210_09125.hasStrictFDerivAt_diskArea`,
  `Papers.arxiv_2210_09125.hasStrictFDerivAt_reducedSdmceObj`,
  `Papers.arxiv_2210_09125.hasStrictFDerivAt_unitCircleCon`,
  `Papers.arxiv_2210_09125.hasStrictFDerivAt_fullDiskSdmceObj`.
* `Papers.arxiv_2210_09125.reducedSdmceProgram`,
  `Papers.arxiv_2210_09125.hasLICQ_reducedSdmceProgram`,
  `Papers.arxiv_2210_09125.isKKTPoint_reducedSdmceProgram_iff`,
  `Papers.arxiv_2210_09125.fullDiskSdmceProgram`,
  `Papers.arxiv_2210_09125.hasLICQ_fullDiskSdmceProgram`,
  `Papers.arxiv_2210_09125.isKKTPoint_fullDiskSdmceProgram_iff`.
* `Papers.arxiv_2210_09125.existsUnique_isReducedKKTPoint_of_isLocalMinOn`,
  `Papers.arxiv_2210_09125.existsUnique_isFullKKTPoint_of_isLocalMinOn`,
  `Papers.arxiv_2210_09125.exists_minimizer_isReducedKKTPoint`,
  `Papers.arxiv_2210_09125.exists_minimizer_isFullKKTPoint`.
* `Papers.arxiv_2210_09125.wheel4_square_isReducedKKTPoint`,
  `Papers.arxiv_2210_09125.wheel4_square_isFullKKTPoint`.

## Source correspondence

* `SMDCE_R.tex` (`arXiv:2210.09125v1`):
  - Section 3.1, eqs. , , ,
     (lines 253–313): `reducedSdmceGrad`, `IsReducedKKTPoint`,
    `IsFullKKTPoint`, `isFullKKTPoint_iff_harmonicExt`, `multiplier_eq_of_isReducedKKTPoint`,
    `unique_multiplier_of_isReducedKKTPoint`, `rdot_mul_thetaMat_eq_zero_of_isReducedKKTPoint`,
    `reducedSdmceObj_of_isReducedKKTPoint`, `unitCircleCon`,
    `hasStrictFDerivAt_reducedSdmceObj`, `hasStrictFDerivAt_fullDiskSdmceObj`,
    `reducedSdmceProgram`, `hasLICQ_reducedSdmceProgram`,
    `isKKTPoint_reducedSdmceProgram_iff`, `fullDiskSdmceProgram`, `hasLICQ_fullDiskSdmceProgram`,
    `isKKTPoint_fullDiskSdmceProgram_iff`, `existsUnique_isReducedKKTPoint_of_isLocalMinOn`,
    `existsUnique_isFullKKTPoint_of_isLocalMinOn`, `exists_minimizer_isReducedKKTPoint`,
    `exists_minimizer_isFullKKTPoint`.

## Formalization Notes

None.
-/

public section

open Matrix Optimization
open scoped Topology

namespace Papers.arxiv_2210_09125

/-! ### Section 1: Matrix KKT Conditions, Schur Equivalence, and Multiplier Formula -/

section MatrixKKT

/-- Euclidean (Frobenius) gradient of `reducedSdmceObj S μ` at a boundary matrix `Fb`:
$S F_b - \frac{\mu \eta(F_b)}{2} D_2 F_b \Theta$. -/
noncomputable def reducedSdmceGrad {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  S * Fb - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat)

/-- Definitional expansion of `Papers.arxiv_2210_09125.reducedSdmceGrad`. -/
theorem reducedSdmceGrad_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    reducedSdmceGrad S μ Fb =
      S * Fb - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat) := by rfl

/-- First-order Karush–Kuhn–Tucker optimality condition for the Schur-reduced disk SDMCE problem
at boundary coordinates `Fb` with Lagrange multiplier vector `lam : Fin n → ℝ`:
$$S F_b - \frac{\mu \eta(F_b)}{2} D_2 F_b \Theta = \mathrm{diag}(\lambda) F_b, \qquad
  \mathrm{rdot}(F_b, F_b) = e.$$ -/
def IsReducedKKTPoint {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (lam : Fin n → ℝ) : Prop :=
  reducedSdmceGrad S μ Fb = Matrix.diagonal lam * Fb ∧ IsUnitBoundary Fb

/-- Definitional expansion of `Papers.arxiv_2210_09125.IsReducedKKTPoint`. -/
theorem isReducedKKTPoint_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (lam : Fin n → ℝ) :
    IsReducedKKTPoint S μ Fb lam =
      (S * Fb - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat) =
        Matrix.diagonal lam * Fb ∧ IsUnitBoundary Fb) := by rfl

/-- Equivalence unfolding `IsReducedKKTPoint` into its stationarity and boundary equations. -/
@[simp, grind =]
theorem isReducedKKTPoint_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (lam : Fin n → ℝ) :
    IsReducedKKTPoint S μ Fb lam ↔
      S * Fb - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat) =
        Matrix.diagonal lam * Fb ∧ IsUnitBoundary Fb := Iff.rfl

/-- First-order Karush–Kuhn–Tucker optimality conditions for the full unit-disk SDMCE problem on a
`2 × 2` partitioned matrix with blocks `(Lbb, Lbi, Lib, Lii)`, boundary coordinates `Fb`, interior
coordinates `Fi`, and Lagrange multiplier vector `lam : Fin n → ℝ`:
$$L_{\Gamma,\Gamma} F_b + L_{\Gamma,\Gamma_c} F_i - \frac{\mu \eta(F_b)}{2} D_2 F_b \Theta
    = \mathrm{diag}(\lambda) F_b, \quad
  L_{\Gamma_c,\Gamma} F_b + L_{\Gamma_c,\Gamma_c} F_i = 0, \quad
  \mathrm{rdot}(F_b, F_b) = e.$$ -/
def IsFullKKTPoint {n : ℕ} {Γc : Type*} [Fintype Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    (Lib : Matrix Γc (Fin n) ℝ) (Lii : Matrix Γc Γc ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) (lam : Fin n → ℝ) : Prop :=
  Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat) =
      Matrix.diagonal lam * Fb ∧
    Lib * Fb + Lii * Fi = 0 ∧
    IsUnitBoundary Fb

/-- Definitional expansion of `Papers.arxiv_2210_09125.IsFullKKTPoint`. -/
theorem isFullKKTPoint_def {n : ℕ} {Γc : Type*} [Fintype Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    (Lib : Matrix Γc (Fin n) ℝ) (Lii : Matrix Γc Γc ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) (lam : Fin n → ℝ) :
    IsFullKKTPoint Lbb Lbi Lib Lii μ Fb Fi lam =
      (Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat) =
        Matrix.diagonal lam * Fb ∧ Lib * Fb + Lii * Fi = 0 ∧ IsUnitBoundary Fb) := by rfl

/-- Equivalence unfolding `IsFullKKTPoint` into boundary stationarity, interior harmonicity, and
unit-circle feasibility. -/
@[simp, grind =]
theorem isFullKKTPoint_iff {n : ℕ} {Γc : Type*} [Fintype Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    (Lib : Matrix Γc (Fin n) ℝ) (Lii : Matrix Γc Γc ℝ) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) (lam : Fin n → ℝ) :
    IsFullKKTPoint Lbb Lbi Lib Lii μ Fb Fi lam ↔
      Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat) =
        Matrix.diagonal lam * Fb ∧ Lib * Fb + Lii * Fi = 0 ∧ IsUnitBoundary Fb := Iff.rfl

/-- **Exact Schur-complement KKT equivalence**: when `IsUnit Lii`, a triple `(Fb, Fi, lam)` is a
full disk SDMCE KKT point if and only if `Fi = harmonicExt Lii Lib Fb` and `(Fb, lam)` is a
reduced KKT point for `schurMat Lbb Lbi Lib Lii`. -/
theorem isFullKKTPoint_iff_harmonicExt {n : ℕ} {Γc : Type*} [Fintype Γc] [DecidableEq Γc]
    (Lbb : Matrix (Fin n) (Fin n) ℝ) (Lbi : Matrix (Fin n) Γc ℝ)
    (Lib : Matrix Γc (Fin n) ℝ) {Lii : Matrix Γc Γc ℝ} (hLii : IsUnit Lii) (μ : ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) (Fi : Matrix Γc (Fin 2) ℝ) (lam : Fin n → ℝ) :
    IsFullKKTPoint Lbb Lbi Lib Lii μ Fb Fi lam ↔
      Fi = harmonicExt Lii Lib Fb ∧ IsReducedKKTPoint (schurMat Lbb Lbi Lib Lii) μ Fb lam := by
  have htop : Lbb * Fb + Lbi * harmonicExt Lii Lib Fb = schurMat Lbb Lbi Lib Lii * Fb := by
    rw [harmonicExt_def, Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc Lbi,
      ← Matrix.mul_assoc Lbi, ← Matrix.sub_mul, schurMat_def]
  constructor
  · rintro ⟨hstat, hint, hunit⟩
    have hFi : Fi = harmonicExt Lii Lib Fb := (eq_harmonicExt_iff hLii Lib Fb Fi).mp hint
    subst hFi
    rw [htop] at hstat
    exact ⟨rfl, hstat, hunit⟩
  · rintro ⟨rfl, hstat, hunit⟩
    exact ⟨by rwa [htop], harmonicExt_satisfies_interior_eq hLii Lib Fb, hunit⟩

/-- **Closed-form KKT multiplier formula**: at any reduced KKT point `(Fb, lam)`, the multiplier
vector is given explicitly by `lam = rdot (reducedSdmceGrad S μ Fb) Fb`. -/
theorem multiplier_eq_of_isReducedKKTPoint {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {Fb : Matrix (Fin n) (Fin 2) ℝ} {lam : Fin n → ℝ} (h : IsReducedKKTPoint S μ Fb lam) :
    lam = rdot (reducedSdmceGrad S μ Fb) Fb := by
  ext i
  have hdot : rdot (reducedSdmceGrad S μ Fb) Fb i = rdot (Matrix.diagonal lam * Fb) Fb i := by
    rw [h.1]
  rw [hdot, rdot_diagonal_mul_left, (isUnitBoundary_iff Fb).mp h.2 i, mul_one]

/-- **Uniqueness of the Lagrange multiplier** at any reduced KKT point `Fb`. -/
theorem unique_multiplier_of_isReducedKKTPoint {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {Fb : Matrix (Fin n) (Fin 2) ℝ} {lam₁ lam₂ : Fin n → ℝ}
    (h₁ : IsReducedKKTPoint S μ Fb lam₁) (h₂ : IsReducedKKTPoint S μ Fb lam₂) :
    lam₁ = lam₂ := by
  rw [multiplier_eq_of_isReducedKKTPoint h₁, multiplier_eq_of_isReducedKKTPoint h₂]

/-- **Tangential stationarity**: at any reduced KKT point `(Fb, lam)`, the reduced gradient is
rowwise orthogonal to the unit-circle tangent field `Fb * thetaMat`. -/
theorem rdot_mul_thetaMat_eq_zero_of_isReducedKKTPoint {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℝ} {Fb : Matrix (Fin n) (Fin 2) ℝ} {lam : Fin n → ℝ}
    (h : IsReducedKKTPoint S μ Fb lam) :
    rdot (reducedSdmceGrad S μ Fb) (Fb * thetaMat) = 0 := by
  ext i
  rw [h.1, rdot_diagonal_mul_left, rdot_comm, rdot_mul_thetaMat_self, Pi.zero_apply, mul_zero]

/-- **KKT objective evaluation identity**: at any reduced KKT point `(Fb, lam)`, the reduced SDMCE
objective equals `(1 / 2) * ∑ i, lam i - π + μ * η(Fb) * (π - (1 / 2) * η(Fb))`. -/
theorem reducedSdmceObj_of_isReducedKKTPoint {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {Fb : Matrix (Fin n) (Fin 2) ℝ} {lam : Fin n → ℝ} (h : IsReducedKKTPoint S μ Fb lam) :
    reducedSdmceObj S μ Fb =
      (1 / 2 : ℝ) * (∑ i, lam i) - Real.pi +
        μ * diskAreaDeviation Fb * (Real.pi - (1 / 2 : ℝ) * diskAreaDeviation Fb) := by
  have hdiag : frobInner (Matrix.diagonal lam * Fb) Fb = ∑ i, lam i := by
    rw [← sum_rdot_eq_frobInner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rdot_diagonal_mul_left, (isUnitBoundary_iff Fb).mp h.2 i, mul_one]
  have harea : frobInner (diffMat2 n * Fb * thetaMat) Fb = 4 * diskArea Fb := by
    rw [diskArea_def, frobInner_comm]
    ring
  have hfrob : frobInner (S * Fb) Fb -
      ((μ * diskAreaDeviation Fb) / 2) * (4 * diskArea Fb) = ∑ i, lam i := by
    have heq := congrArg (fun M ↦ frobInner M Fb) h.1
    rw [reducedSdmceGrad_def, frobInner_sub_left, frobInner_smul_left, hdiag, harea] at heq
    exact heq
  rw [diskAreaDeviation_def] at hfrob
  rw [reducedSdmceObj_def, dirichletEnergy_def, diskAreaDeviation_def]
  nlinarith

end MatrixKKT

/-! ### Section 2: Frobenius Dual Functionals and Strict Fréchet Derivatives -/

section MatrixCalculus

private lemma frobInner_pi_norm_le {m p : Type*} [Fintype m] [Fintype p]
    (G H : m → p → ℝ) :
    ‖frobInner (Matrix.of G) (Matrix.of H)‖ ≤
      ((Fintype.card m * Fintype.card p : ℕ) : ℝ) * ‖G‖ * ‖H‖ := by
  have hbound : ∀ i : m, ∀ j : p, ‖G i j * H i j‖ ≤ ‖G‖ * ‖H‖ := fun i j ↦ by
    rw [norm_mul]
    have hG : ‖G i j‖ ≤ ‖G‖ := (norm_le_pi_norm (G i) j).trans (norm_le_pi_norm G i)
    have hH : ‖H i j‖ ≤ ‖H‖ := (norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)
    exact mul_le_mul hG hH (norm_nonneg _) (norm_nonneg _)
  calc
    ‖frobInner (Matrix.of G) (Matrix.of H)‖ = ‖∑ i : m, ∑ j : p, G i j * H i j‖ := by
      rw [frobInner_def]; rfl
    _ ≤ ∑ i : m, ‖∑ j : p, G i j * H i j‖ := norm_sum_le _ _
    _ ≤ ∑ _i : m, ∑ _j : p, ‖G‖ * ‖H‖ :=
      Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ hbound i j)
    _ = ((Fintype.card m * Fintype.card p : ℕ) : ℝ) * ‖G‖ * ‖H‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
      ring

/-- Continuous linear functional `H ↦ frobInner G (Matrix.of H)` on the canonical finite-dimensional
Banach space `m → p → ℝ` of real `m × p` coordinate tables. -/
noncomputable def frobInnerCLM {m p : Type*} [Fintype m] [Fintype p]
    (G : Matrix m p ℝ) : StrongDual ℝ (m → p → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ frobInner G (Matrix.of H)
      map_add' := fun H₁ H₂ ↦ frobInner_add_right G (Matrix.of H₁) (Matrix.of H₂)
      map_smul' := fun c H ↦ by
        change frobInner G (c • Matrix.of H) = c * frobInner G (Matrix.of H)
        rw [frobInner_smul_right] }
    (((Fintype.card m * Fintype.card p : ℕ) : ℝ) * ‖(Matrix.of.symm G : m → p → ℝ)‖)
    (fun H ↦ by
      have h := frobInner_pi_norm_le (Matrix.of.symm G) H
      rwa [Equiv.apply_symm_apply] at h)

/-- Evaluation of `frobInnerCLM G` at `H` equals `frobInner G (Matrix.of H)`. -/
@[simp, grind =]
theorem frobInnerCLM_apply {m p : Type*} [Fintype m] [Fintype p]
    (G : Matrix m p ℝ) (H : m → p → ℝ) :
    frobInnerCLM G H = frobInner G (Matrix.of H) := by rfl

/-- Linearity of `frobInnerCLM` in its matrix argument: addition. -/
@[simp, grind =]
theorem frobInnerCLM_add {m p : Type*} [Fintype m] [Fintype p]
    (G₁ G₂ : Matrix m p ℝ) : frobInnerCLM (G₁ + G₂) = frobInnerCLM G₁ + frobInnerCLM G₂ := by
  ext H
  simp

/-- Linearity of `frobInnerCLM` in its matrix argument: subtraction. -/
@[simp, grind =]
theorem frobInnerCLM_sub {m p : Type*} [Fintype m] [Fintype p]
    (G₁ G₂ : Matrix m p ℝ) : frobInnerCLM (G₁ - G₂) = frobInnerCLM G₁ - frobInnerCLM G₂ := by
  ext H
  simp

/-- Linearity of `frobInnerCLM` in its matrix argument: scalar multiplication. -/
@[simp, grind =]
theorem frobInnerCLM_smul {m p : Type*} [Fintype m] [Fintype p]
    (c : ℝ) (G : Matrix m p ℝ) : frobInnerCLM (c • G) = c • frobInnerCLM G := by
  ext H
  simp

/-- Zero absorption for `frobInnerCLM`. -/
@[simp, grind =]
theorem frobInnerCLM_zero {m p : Type*} [Fintype m] [Fintype p] :
    frobInnerCLM (0 : Matrix m p ℝ) = 0 := by
  ext H
  simp

/-- Injectivity of the Frobenius Riesz map `frobInnerCLM`: `frobInnerCLM G = 0 ↔ G = 0`. -/
@[simp, grind =]
theorem frobInnerCLM_eq_zero_iff {m p : Type*} [Fintype m] [Fintype p]
    (G : Matrix m p ℝ) : frobInnerCLM G = 0 ↔ G = 0 := by
  constructor
  · intro h
    have h0 : frobInner G G = 0 := by
      have hG := DFunLike.congr_fun h (Matrix.of.symm G)
      simpa only [frobInnerCLM_apply, Equiv.apply_symm_apply, zero_apply] using hG
    exact (frobInner_self_eq_zero_iff G).mp h0
  · rintro rfl
    exact frobInnerCLM_zero

/-- Injectivity of `frobInnerCLM`: `frobInnerCLM G₁ = frobInnerCLM G₂ ↔ G₁ = G₂`. -/
theorem frobInnerCLM_inj {m p : Type*} [Fintype m] [Fintype p]
    {G₁ G₂ : Matrix m p ℝ} : frobInnerCLM G₁ = frobInnerCLM G₂ ↔ G₁ = G₂ := by
  rw [← sub_eq_zero, ← frobInnerCLM_sub, frobInnerCLM_eq_zero_iff, sub_eq_zero]

private noncomputable def evalCoordCLM {m p : Type*} [Fintype m] [Fintype p]
    (i : m) (j : p) : StrongDual ℝ (m → p → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun H : m → p → ℝ ↦ H i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun H ↦ by
      rw [one_mul]
      exact (norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i))

private lemma hasStrictFDerivAt_symm_frobQuad {m p : Type*} [Fintype m] [Fintype p]
    (T : (m → p → ℝ) →L[ℝ] (m → p → ℝ))
    (hTsymm : ∀ X Y : m → p → ℝ,
      frobInner (Matrix.of (T X)) (Matrix.of Y) = frobInner (Matrix.of X) (Matrix.of (T Y)))
    (X : m → p → ℝ) :
    HasStrictFDerivAt (fun Z : m → p → ℝ ↦ (1 / 2 : ℝ) * frobInner (Matrix.of (T Z)) (Matrix.of Z))
      (frobInnerCLM (Matrix.of (T X))) X := by
  have hterm : ∀ i : m, ∀ j : p,
      HasStrictFDerivAt (fun Z : m → p → ℝ ↦ T Z i j * Z i j)
        ((T X i j) • evalCoordCLM i j + (X i j) • ((evalCoordCLM i j).comp T)) X := fun i j ↦
    (((evalCoordCLM i j).comp T).hasStrictFDerivAt (x := X)).mul
      ((evalCoordCLM i j).hasStrictFDerivAt (x := X))
  have hrow : ∀ i : m,
      HasStrictFDerivAt (fun Z : m → p → ℝ ↦ ∑ j : p, T Z i j * Z i j)
        (∑ j : p, ((T X i j) • evalCoordCLM i j + (X i j) • ((evalCoordCLM i j).comp T))) X :=
    fun i ↦ HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset p)) fun j _ ↦ hterm i j
  have hsum :
      HasStrictFDerivAt
        (fun Z : m → p → ℝ ↦ (1 / 2 : ℝ) * ∑ i : m, ∑ j : p, T Z i j * Z i j)
        ((1 / 2 : ℝ) • ∑ i : m, ∑ j : p,
          ((T X i j) • evalCoordCLM i j + (X i j) • ((evalCoordCLM i j).comp T))) X :=
    (HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset m)) fun i _ ↦ hrow i).const_mul
      (1 / 2 : ℝ)
  have hderiv :
      ((1 / 2 : ℝ) • ∑ i : m, ∑ j : p,
          ((T X i j) • evalCoordCLM i j + (X i j) • ((evalCoordCLM i j).comp T))) =
        frobInnerCLM (Matrix.of (T X)) := by
    ext H
    simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, Finset.sum_add_distrib, frobInnerCLM_apply]
    have h1 : ∑ i : m, ∑ j : p, T X i j * evalCoordCLM i j H =
        frobInner (Matrix.of (T X)) (Matrix.of H) := by rw [frobInner_def]; rfl
    have h2 : ∑ i : m, ∑ j : p, X i j * evalCoordCLM i j (T H) =
        frobInner (Matrix.of X) (Matrix.of (T H)) := by rw [frobInner_def]; rfl
    rw [h1, h2, ← hTsymm X H]
    ring
  have hfun : (fun Z : m → p → ℝ ↦ (1 / 2 : ℝ) * ∑ i : m, ∑ j : p, T Z i j * Z i j) =
      fun Z : m → p → ℝ ↦ (1 / 2 : ℝ) * frobInner (Matrix.of (T Z)) (Matrix.of Z) := by
    ext Z
    rw [frobInner_def]
    rfl
  rw [hfun, hderiv] at hsum
  exact hsum

private noncomputable def mulLeftCLM {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m m ℝ) : (m → p → ℝ) →L[ℝ] (m → p → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ Matrix.of.symm (A * Matrix.of X)
      map_add' := fun X Y ↦ by
        ext i j
        exact congrFun (congrFun (Matrix.mul_add A (Matrix.of X) (Matrix.of Y)) i) j
      map_smul' := fun c X ↦ by
        ext i j
        exact congrFun (congrFun (Matrix.mul_smul A c (Matrix.of X)) i) j }
    ((Fintype.card m : ℝ) * ‖(Matrix.of.symm A : m → m → ℝ)‖)
    (fun X ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      calc
        ‖(A * Matrix.of X) i j‖ = ‖∑ k : m, A i k * X k j‖ := by rfl
        _ ≤ ∑ k : m, ‖A i k * X k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : m, ‖(Matrix.of.symm A : m → m → ℝ)‖ * ‖X‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]
          have hA : ‖A i k‖ ≤ ‖(Matrix.of.symm A : m → m → ℝ)‖ :=
            (norm_le_pi_norm (Matrix.of.symm A i) k).trans (norm_le_pi_norm (Matrix.of.symm A) i)
          have hX : ‖X k j‖ ≤ ‖X‖ := (norm_le_pi_norm (X k) j).trans (norm_le_pi_norm X k)
          exact mul_le_mul hA hX (norm_nonneg _) (norm_nonneg _)
        _ = (Fintype.card m : ℝ) * ‖(Matrix.of.symm A : m → m → ℝ)‖ * ‖X‖ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring)

private noncomputable def diffThetaCLM (n : ℕ) :
    (Fin n → Fin 2 → ℝ) →L[ℝ] (Fin n → Fin 2 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ Matrix.of.symm (diffMat2 n * Matrix.of X * thetaMat)
      map_add' := fun X Y ↦ by
        ext i j
        have h : diffMat2 n * (Matrix.of X + Matrix.of Y) * thetaMat =
            diffMat2 n * Matrix.of X * thetaMat + diffMat2 n * Matrix.of Y * thetaMat := by
          rw [Matrix.mul_add, Matrix.add_mul]
        exact congrFun (congrFun h i) j
      map_smul' := fun c X ↦ by
        ext i j
        have h : diffMat2 n * (c • Matrix.of X) * thetaMat =
            c • (diffMat2 n * Matrix.of X * thetaMat) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
        exact congrFun (congrFun h i) j }
    2
    (fun X ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hle : ∀ (a : Fin n) (b : Fin 2), ‖X a b‖ ≤ ‖X‖ := fun a b ↦
        (norm_le_pi_norm (X a) b).trans (norm_le_pi_norm X a)
      fin_cases j
      · change ‖(diffMat2 n * Matrix.of X * thetaMat) i 0‖ ≤ 2 * ‖X‖
        rw [mul_thetaMat_apply_zero, diffMat2_mul_apply]
        calc
          ‖X (finRotate n i) 1 - X ((finRotate n).symm i) 1‖
              ≤ ‖X (finRotate n i) 1‖ + ‖X ((finRotate n).symm i) 1‖ := norm_sub_le _ _
          _ ≤ ‖X‖ + ‖X‖ := add_le_add (hle _ 1) (hle _ 1)
          _ = 2 * ‖X‖ := by ring
      · change ‖(diffMat2 n * Matrix.of X * thetaMat) i 1‖ ≤ 2 * ‖X‖
        rw [mul_thetaMat_apply_one, diffMat2_mul_apply, norm_neg]
        calc
          ‖X (finRotate n i) 0 - X ((finRotate n).symm i) 0‖
              ≤ ‖X (finRotate n i) 0‖ + ‖X ((finRotate n).symm i) 0‖ := norm_sub_le _ _
          _ ≤ ‖X‖ + ‖X‖ := add_le_add (hle _ 0) (hle _ 0)
          _ = 2 * ‖X‖ := by ring)

private noncomputable def rowSelectCLM {n : ℕ} (i : Fin n) :
    (Fin n → Fin 2 → ℝ) →L[ℝ] (Fin n → Fin 2 → ℝ) :=
  mulLeftCLM (Matrix.diagonal (Pi.single i (1 : ℝ)))

private noncomputable def submatrixInlCLM {n : ℕ} {Γc : Type*} [Fintype Γc] :
    ((Fin n ⊕ Γc) → Fin 2 → ℝ) →L[ℝ] (Fin n → Fin 2 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ Matrix.of.symm ((Matrix.of F).submatrix Sum.inl id)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun F ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg F)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg F)]
      intro j
      exact (norm_le_pi_norm (F (Sum.inl i)) j).trans (norm_le_pi_norm F (Sum.inl i)))

/-- **Strict Fréchet derivative of `dirichletEnergy L`**: for any symmetric matrix `Lᵀ = L`,
the strict Fréchet derivative of `F ↦ (1 / 2) * frobInner (L * F) F` at `F` is
`frobInnerCLM (L * F)`. -/
theorem hasStrictFDerivAt_dirichletEnergy {V : Type*} [Fintype V]
    {L : Matrix V V ℝ} (hL : Lᵀ = L) (F : V → Fin 2 → ℝ) :
    HasStrictFDerivAt (fun Z : V → Fin 2 → ℝ ↦ dirichletEnergy L (Matrix.of Z))
      (frobInnerCLM (L * Matrix.of F)) F := by
  have hsymm : ∀ X Y : V → Fin 2 → ℝ,
      frobInner (Matrix.of (mulLeftCLM L X)) (Matrix.of Y) =
        frobInner (Matrix.of X) (Matrix.of (mulLeftCLM L Y)) := fun X Y ↦ by
    change frobInner (L * Matrix.of X) (Matrix.of Y) = frobInner (Matrix.of X) (L * Matrix.of Y)
    rw [frobInner_mul_left, hL]
  have hq := hasStrictFDerivAt_symm_frobQuad (mulLeftCLM L) hsymm F
  have hfun : (fun Z : V → Fin 2 → ℝ ↦
      (1 / 2 : ℝ) * frobInner (Matrix.of (mulLeftCLM L Z)) (Matrix.of Z)) =
      fun Z ↦ dirichletEnergy L (Matrix.of Z) := by
    ext Z
    rw [dirichletEnergy_def]
    rfl
  rw [hfun] at hq
  exact hq

/-- **Strict Fréchet derivative of `diskArea`**: at any boundary coordinate matrix `Fb`, the strict
Fréchet derivative of `diskArea` is
`frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Matrix.of Fb * thetaMat))`. -/
theorem hasStrictFDerivAt_diskArea {n : ℕ} (Fb : Fin n → Fin 2 → ℝ) :
    HasStrictFDerivAt (fun Z : Fin n → Fin 2 → ℝ ↦ diskArea (Matrix.of Z))
      (frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Matrix.of Fb * thetaMat))) Fb := by
  have hq := (hasStrictFDerivAt_symm_frobQuad (diffThetaCLM n)
    (fun X Y ↦ frobInner_diffMat2_thetaMat_symm (Matrix.of X) (Matrix.of Y)) Fb).const_mul
      (1 / 2 : ℝ)
  have hfun : (fun Z : Fin n → Fin 2 → ℝ ↦
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * frobInner (Matrix.of (diffThetaCLM n Z)) (Matrix.of Z))) =
      fun Z : Fin n → Fin 2 → ℝ ↦ diskArea (Matrix.of Z) := by
    ext Z
    rw [diskArea_def]
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * frobInner (diffMat2 n * Matrix.of Z * thetaMat)
        (Matrix.of Z)) =
      (1 / 4 : ℝ) * frobInner (Matrix.of Z) (diffMat2 n * Matrix.of Z * thetaMat)
    rw [frobInner_comm]
    ring
  have hderiv : (1 / 2 : ℝ) • frobInnerCLM (Matrix.of (diffThetaCLM n Fb)) =
      frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Matrix.of Fb * thetaMat)) := by
    rw [← frobInnerCLM_smul]
    rfl
  rw [hfun, hderiv] at hq
  exact hq

/-- **Strict Fréchet derivative of `reducedSdmceObj S μ`**: for symmetric `Sᵀ = S`, the strict
Fréchet derivative at `Fb` is `frobInnerCLM (reducedSdmceGrad S μ (Matrix.of Fb))`. -/
theorem hasStrictFDerivAt_reducedSdmceObj {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (μ : ℝ) (Fb : Fin n → Fin 2 → ℝ) :
    HasStrictFDerivAt (fun Z : Fin n → Fin 2 → ℝ ↦ reducedSdmceObj S μ (Matrix.of Z))
      (frobInnerCLM (reducedSdmceGrad S μ (Matrix.of Fb))) Fb := by
  have hdir := hasStrictFDerivAt_dirichletEnergy hS Fb
  have hdev : HasStrictFDerivAt (fun Z : Fin n → Fin 2 → ℝ ↦ diskAreaDeviation (Matrix.of Z))
      ((0 : StrongDual ℝ (Fin n → Fin 2 → ℝ)) -
        frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Matrix.of Fb * thetaMat))) Fb := by
    have hsub := (hasStrictFDerivAt_const Real.pi Fb).fun_sub (hasStrictFDerivAt_diskArea Fb)
    rwa [show (fun Z : Fin n → Fin 2 → ℝ ↦ Real.pi - diskArea (Matrix.of Z)) =
        fun Z ↦ diskAreaDeviation (Matrix.of Z) from
      funext fun Z ↦ (diskAreaDeviation_def (Matrix.of Z)).symm] at hsub
  have hobj := (hdir.fun_sub (hasStrictFDerivAt_const Real.pi Fb)).fun_add
    ((hdev.pow 2).const_mul (μ / 2))
  have hderiv :
      (frobInnerCLM (S * Matrix.of Fb) - 0) +
        (μ / 2) •
          ((2 • diskAreaDeviation (Matrix.of Fb) ^ (2 - 1)) •
            ((0 : StrongDual ℝ (Fin n → Fin 2 → ℝ)) -
              frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Matrix.of Fb * thetaMat)))) =
        frobInnerCLM (reducedSdmceGrad S μ (Matrix.of Fb)) := by
    ext H
    simp only [add_apply, sub_apply, smul_apply, zero_apply, frobInnerCLM_apply,
      reducedSdmceGrad_def, frobInner_sub_left, frobInner_smul_left, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  rw [show (fun Z : Fin n → Fin 2 → ℝ ↦
      dirichletEnergy S (Matrix.of Z) - Real.pi + μ / 2 * diskAreaDeviation (Matrix.of Z) ^ 2) =
      fun Z ↦ reducedSdmceObj S μ (Matrix.of Z) from
    funext fun Z ↦ (reducedSdmceObj_def S μ (Matrix.of Z)).symm, hderiv] at hobj
  exact hobj

/-- Normalized unit-circle boundary equality constraint at vertex `i`:
`unitCircleCon i Fb = (1 / 2) * (rdot Fb Fb i - 1)`. -/
noncomputable def unitCircleCon {n : ℕ} (i : Fin n) (Fb : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (rdot Fb Fb i - 1)

/-- Definitional expansion of `Papers.arxiv_2210_09125.unitCircleCon`. -/
theorem unitCircleCon_def {n : ℕ} (i : Fin n) (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    unitCircleCon i Fb = (1 / 2 : ℝ) * (rdot Fb Fb i - 1) := by rfl

/-- `unitCircleCon i Fb = 0` holds if and only if `rdot Fb Fb i = 1`. -/
@[simp, grind =]
theorem unitCircleCon_eq_zero_iff {n : ℕ} (i : Fin n) (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    unitCircleCon i Fb = 0 ↔ rdot Fb Fb i = 1 := by
  rw [unitCircleCon_def]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-- Simultaneous vanishing of `unitCircleCon i Fb` for all `i` is equivalent to
`IsUnitBoundary Fb`. -/
theorem forall_unitCircleCon_eq_zero_iff {n : ℕ} (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    (∀ i, unitCircleCon i Fb = 0) ↔ IsUnitBoundary Fb := by
  simp only [unitCircleCon_eq_zero_iff, isUnitBoundary_iff]

/-- **Strict Fréchet derivative of `unitCircleCon i`**: at any `Fb`, the strict Fréchet
derivative of `unitCircleCon i` is
`frobInnerCLM (Matrix.diagonal (Pi.single i 1) * Matrix.of Fb)`. -/
theorem hasStrictFDerivAt_unitCircleCon {n : ℕ} (i : Fin n) (Fb : Fin n → Fin 2 → ℝ) :
    HasStrictFDerivAt (fun Z : Fin n → Fin 2 → ℝ ↦ unitCircleCon i (Matrix.of Z))
      (frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of Fb)) Fb := by
  have hsymm : ∀ X Y : Fin n → Fin 2 → ℝ,
      frobInner (Matrix.of (rowSelectCLM i X)) (Matrix.of Y) =
        frobInner (Matrix.of X) (Matrix.of (rowSelectCLM i Y)) := fun X Y ↦ by
    change frobInner (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of X) (Matrix.of Y) =
      frobInner (Matrix.of X) (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of Y)
    rw [frobInner_mul_left, Matrix.diagonal_transpose]
  have hq := (hasStrictFDerivAt_symm_frobQuad (rowSelectCLM i) hsymm Fb).fun_sub
    (hasStrictFDerivAt_const (1 / 2 : ℝ) Fb)
  have hfun : (fun Z : Fin n → Fin 2 → ℝ ↦
      (1 / 2 : ℝ) * frobInner (Matrix.of (rowSelectCLM i Z)) (Matrix.of Z) - (1 / 2 : ℝ)) =
      fun Z : Fin n → Fin 2 → ℝ ↦ unitCircleCon i (Matrix.of Z) := by
    ext Z
    rw [unitCircleCon_def, ← sum_rdot_eq_frobInner]
    have hsum : ∑ k : Fin n, rdot (Matrix.of (rowSelectCLM i Z)) (Matrix.of Z) k =
        rdot (Matrix.of Z) (Matrix.of Z) i := by
      have hterm : ∀ k : Fin n,
          rdot (Matrix.of (rowSelectCLM i Z)) (Matrix.of Z) k =
            (Pi.single i (1 : ℝ) : Fin n → ℝ) k * rdot (Matrix.of Z) (Matrix.of Z) k :=
        fun k ↦ rdot_diagonal_mul_left (Pi.single i (1 : ℝ)) (Matrix.of Z) (Matrix.of Z) k
      simp_rw [hterm, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
      simp
    rw [hsum]
    ring
  have hderiv : frobInnerCLM (Matrix.of (rowSelectCLM i Fb)) - 0 =
      frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of Fb) := by
    rw [sub_zero]
    rfl
  rw [hfun, hderiv] at hq
  exact hq

/-- **Strict Fréchet derivative of `fullDiskSdmceObj`**: for a symmetric `2 × 2` block matrix
`L = fromBlocks Lbb Lbi Lbiᵀ Lii` (with `Lbbᵀ = Lbb` and `Liiᵀ = Lii`), the strict Fréchet
derivative of `fullDiskSdmceObj L μ` at `F` is represented via `frobInnerCLM` by the two-block
matrix with boundary block
`Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat)` and
interior block `Lbiᵀ * Fb + Lii * Fi`. -/
theorem hasStrictFDerivAt_fullDiskSdmceObj {n : ℕ} {Γc : Type*} [Fintype Γc]
    {Lbb : Matrix (Fin n) (Fin n) ℝ} {Lbi : Matrix (Fin n) Γc ℝ} {Lii : Matrix Γc Γc ℝ}
    (hLbb : Lbbᵀ = Lbb) (hLii : Liiᵀ = Lii) (μ : ℝ) (F : (Fin n ⊕ Γc) → Fin 2 → ℝ) :
    let Fb := (Matrix.of F).submatrix Sum.inl id
    let Fi := (Matrix.of F).submatrix Sum.inr id
    HasStrictFDerivAt
      (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
        fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ (Matrix.of G))
      (frobInnerCLM (Matrix.fromRows
        (Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat))
        (Lbiᵀ * Fb + Lii * Fi))) F := by
  dsimp only
  set Fb := (Matrix.of F).submatrix Sum.inl id
  set Fi := (Matrix.of F).submatrix Sum.inr id
  have hLsymm : (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii)ᵀ = Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii := by
    rw [Matrix.fromBlocks_transpose, hLbb, hLii, Matrix.transpose_transpose]
  have hdir := hasStrictFDerivAt_dirichletEnergy hLsymm F
  have harea : HasStrictFDerivAt (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
        diskArea ((Matrix.of G).submatrix Sum.inl id))
      ((frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Fb * thetaMat))).comp submatrixInlCLM) F := by
    have hc := (hasStrictFDerivAt_diskArea (Matrix.of.symm Fb)).comp F
      (submatrixInlCLM (n := n) (Γc := Γc)).hasStrictFDerivAt
    have hfun : (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
        diskArea (Matrix.of (submatrixInlCLM G))) =
        fun G ↦ diskArea ((Matrix.of G).submatrix Sum.inl id) := by rfl
    rw [Equiv.apply_symm_apply] at hc
    exact hc
  have hdev : HasStrictFDerivAt (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
        diskAreaDeviation ((Matrix.of G).submatrix Sum.inl id))
      ((0 : StrongDual ℝ ((Fin n ⊕ Γc) → Fin 2 → ℝ)) -
        ((frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Fb * thetaMat))).comp submatrixInlCLM)) F := by
    have hsub := (hasStrictFDerivAt_const Real.pi F).fun_sub harea
    rwa [show (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
          Real.pi - diskArea ((Matrix.of G).submatrix Sum.inl id)) =
        fun G ↦ diskAreaDeviation ((Matrix.of G).submatrix Sum.inl id) from
      funext fun G ↦ (diskAreaDeviation_def _).symm] at hsub
  have hobj := (hdir.fun_sub (hasStrictFDerivAt_const Real.pi F)).fun_add
    ((hdev.pow 2).const_mul (μ / 2))
  have hderiv :
      (frobInnerCLM (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii * Matrix.of F) - 0) +
        (μ / 2) •
          ((2 • diskAreaDeviation Fb ^ (2 - 1)) •
            ((0 : StrongDual ℝ ((Fin n ⊕ Γc) → Fin 2 → ℝ)) -
              ((frobInnerCLM ((1 / 2 : ℝ) • (diffMat2 n * Fb * thetaMat))).comp
                submatrixInlCLM))) =
        frobInnerCLM (Matrix.fromRows
          (Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat))
          (Lbiᵀ * Fb + Lii * Fi)) := by
    ext H
    have hFsplit : Matrix.fromRows Fb Fi = Matrix.of F := by ext (i | i) j <;> rfl
    have hHsplit :
        Matrix.fromRows ((Matrix.of H).submatrix Sum.inl id) ((Matrix.of H).submatrix Sum.inr id) =
          Matrix.of H := by
      ext (i | i) j <;> rfl
    have hLF : Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii * Matrix.of F =
        Matrix.fromRows (Lbb * Fb + Lbi * Fi) (Lbiᵀ * Fb + Lii * Fi) := by
      rw [← hFsplit, Matrix.fromBlocks_mul_fromRows]
    have htop_inner : frobInner
        (Matrix.fromRows
          (Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat))
          (Lbiᵀ * Fb + Lii * Fi)) (Matrix.of H) =
        frobInner (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii * Matrix.of F) (Matrix.of H) -
          ((μ * diskAreaDeviation Fb) / 2) *
            frobInner (diffMat2 n * Fb * thetaMat) ((Matrix.of H).submatrix Sum.inl id) := by
      have hL1 : frobInner
          (Matrix.fromRows
            (Lbb * Fb + Lbi * Fi -
              ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat))
            (Lbiᵀ * Fb + Lii * Fi)) (Matrix.of H) =
          frobInner (Lbb * Fb + Lbi * Fi -
              ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat))
              ((Matrix.of H).submatrix Sum.inl id) +
            frobInner (Lbiᵀ * Fb + Lii * Fi) ((Matrix.of H).submatrix Sum.inr id) := by
        conv_lhs => rw [← hHsplit]
        rw [frobInner_fromRows]
      have hR1 : frobInner (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii * Matrix.of F) (Matrix.of H) =
          frobInner (Lbb * Fb + Lbi * Fi) ((Matrix.of H).submatrix Sum.inl id) +
            frobInner (Lbiᵀ * Fb + Lii * Fi) ((Matrix.of H).submatrix Sum.inr id) := by
        rw [hLF]
        conv_lhs => rw [← hHsplit]
        rw [frobInner_fromRows]
      rw [hL1, hR1, frobInner_sub_left, frobInner_smul_left]
      ring
    simp only [add_apply, sub_apply, smul_apply, zero_apply,
      ContinuousLinearMap.comp_apply, frobInnerCLM_apply, smul_eq_mul, nsmul_eq_mul]
    have hsub : Matrix.of (submatrixInlCLM H) = (Matrix.of H).submatrix Sum.inl id := by rfl
    rw [hsub, htop_inner, frobInner_smul_left]
    norm_num
    ring
  rw [show (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
      dirichletEnergy (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) (Matrix.of G) - Real.pi +
        μ / 2 * diskAreaDeviation ((Matrix.of G).submatrix Sum.inl id) ^ 2) =
      fun G ↦ fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ (Matrix.of G) from
    funext fun G ↦ (fullDiskSdmceObj_def _ μ (Matrix.of G)).symm, hderiv] at hobj
  exact hobj

end MatrixCalculus

/-! ### Section 3: Unconditional LICQ and `Optimization.NonlinearProgram` Bridge -/

section NonlinearProgramBridge

/-- Equality-constrained `Optimization.NonlinearProgram` for the Schur-reduced disk SDMCE problem
on `Fin n → Fin 2 → ℝ` with objective `reducedSdmceObj S μ` and boundary constraints
`unitCircleCon i (Matrix.of Fb) = 0`. -/
noncomputable def reducedSdmceProgram {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    NonlinearProgram (Fin n → Fin 2 → ℝ) (Fin n) PEmpty.{1} where
  obj := fun Fb ↦ reducedSdmceObj S μ (Matrix.of Fb)
  eqCon := fun i Fb ↦ unitCircleCon i (Matrix.of Fb)
  ineqCon := PEmpty.elim

/-- Definitional expansion of `Papers.arxiv_2210_09125.reducedSdmceProgram`. -/
theorem reducedSdmceProgram_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    reducedSdmceProgram S μ =
      { obj := fun Fb ↦ reducedSdmceObj S μ (Matrix.of Fb)
        eqCon := fun i Fb ↦ unitCircleCon i (Matrix.of Fb)
        ineqCon := PEmpty.elim } := by rfl

/-- Feasibility in `reducedSdmceProgram S μ` coincides with `IsUnitBoundary (Matrix.of Fb)`. -/
@[grind =]
theorem isFeasible_reducedSdmceProgram_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (Fb : Fin n → Fin 2 → ℝ) :
    (reducedSdmceProgram S μ).IsFeasible Fb ↔ IsUnitBoundary (Matrix.of Fb) := by
  rw [NonlinearProgram.isFeasible_iff]
  constructor
  · intro h
    exact (forall_unitCircleCon_eq_zero_iff (Matrix.of Fb)).mp h.1
  · intro h
    exact ⟨(forall_unitCircleCon_eq_zero_iff (Matrix.of Fb)).mpr h, fun j ↦ PEmpty.elim j⟩

/-- The feasible set of `reducedSdmceProgram S μ` equals `{Fb | IsUnitBoundary (Matrix.of Fb)}`. -/
@[simp]
theorem feasibleSet_reducedSdmceProgram {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    (reducedSdmceProgram S μ).feasibleSet =
      {Fb : Fin n → Fin 2 → ℝ | IsUnitBoundary (Matrix.of Fb)} := by
  ext Fb
  rw [NonlinearProgram.mem_feasibleSet_iff, isFeasible_reducedSdmceProgram_iff]
  rfl

private lemma sum_smul_frobInnerCLM_rowSelect {n : ℕ} (c : Fin n → ℝ)
    (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    (∑ i : Fin n, c i • frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Fb)) =
      frobInnerCLM (Matrix.diagonal c * Fb) := by
  ext H
  rw [sum_apply, frobInnerCLM_apply, ← sum_rdot_eq_frobInner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, frobInnerCLM_apply, smul_eq_mul, ← sum_rdot_eq_frobInner,
    rdot_diagonal_mul_left]
  congr 1
  simp_rw [rdot_diagonal_mul_left, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  simp

private lemma linearIndependent_unitCircleCon_derivs {n : ℕ} {Fb : Matrix (Fin n) (Fin 2) ℝ}
    (hFb : IsUnitBoundary Fb) :
    LinearIndependent ℝ
      (fun i : Fin n ↦ frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Fb)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [sum_smul_frobInnerCLM_rowSelect, frobInnerCLM_eq_zero_iff] at hc
  have hdot : rdot (Matrix.diagonal c * Fb) Fb i = 0 := by rw [hc, rdot_zero_left, Pi.zero_apply]
  rw [rdot_diagonal_mul_left, (isUnitBoundary_iff Fb).mp hFb i, mul_one] at hdot
  exact hdot

/-- **Unconditional LICQ for `reducedSdmceProgram`**: every unit-circle boundary matrix `Fb`
automatically satisfies the Linear Independence Constraint Qualification because the `n` rowwise
constraint gradients live on disjoint rows and each row has unit Euclidean norm. -/
theorem hasLICQ_reducedSdmceProgram {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    {Fb : Fin n → Fin 2 → ℝ} (hFb : IsUnitBoundary (Matrix.of Fb)) :
    (reducedSdmceProgram S μ).HasLICQ Fb := by
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  intro c lam _ hsum
  have hlam0 : lam = 0 := funext fun j ↦ PEmpty.elim j
  have hfd : ∀ i : Fin n, fderiv ℝ ((reducedSdmceProgram S μ).eqCon i) Fb =
      frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of Fb) :=
    fun i ↦ (hasStrictFDerivAt_unitCircleCon i Fb).hasFDerivAt.fderiv
  have hineq0 : (∑ j : PEmpty, lam j • fderiv ℝ ((reducedSdmceProgram S μ).ineqCon j) Fb) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ PEmpty.elim j
  rw [hineq0, add_zero] at hsum
  have hsum' : ∑ i : Fin n,
      c i • frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of Fb) = 0 := by
    have heq : (∑ i : Fin n, c i • fderiv ℝ ((reducedSdmceProgram S μ).eqCon i) Fb) =
        ∑ i : Fin n, c i • frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of Fb) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hfd i]
    exact heq.symm.trans hsum
  exact ⟨funext (Fintype.linearIndependent_iff.mp (linearIndependent_unitCircleCon_derivs hFb) c
    hsum'), hlam0⟩

/-- **Exact bridge between Banach-space KKT and matrix KKT (reduced problem)**: for symmetric
`Sᵀ = S`, `(Fb, lam, PEmpty.elim)` is a `NonlinearProgram.IsKKTPoint` of `reducedSdmceProgram S μ`
if and only if `IsReducedKKTPoint S μ (Matrix.of Fb) lam`. -/
theorem isKKTPoint_reducedSdmceProgram_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (μ : ℝ) (Fb : Fin n → Fin 2 → ℝ) (lam : Fin n → ℝ) :
    (reducedSdmceProgram S μ).IsKKTPoint Fb lam PEmpty.elim ↔
      IsReducedKKTPoint S μ (Matrix.of Fb) lam := by
  have hobj : fderiv ℝ (reducedSdmceProgram S μ).obj Fb =
      frobInnerCLM (reducedSdmceGrad S μ (Matrix.of Fb)) :=
    (hasStrictFDerivAt_reducedSdmceObj hS μ Fb).hasFDerivAt.fderiv
  have hcon : ∀ i : Fin n, fderiv ℝ ((reducedSdmceProgram S μ).eqCon i) Fb =
      frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) * Matrix.of Fb) :=
    fun i ↦ (hasStrictFDerivAt_unitCircleCon i Fb).hasFDerivAt.fderiv
  have hsum_con : (∑ i : Fin n, lam i • fderiv ℝ ((reducedSdmceProgram S μ).eqCon i) Fb) =
      frobInnerCLM (Matrix.diagonal lam * Matrix.of Fb) := by
    rw [← sum_smul_frobInnerCLM_rowSelect]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcon i]
  have hineq0 :
      (∑ j : PEmpty, (PEmpty.elim j : ℝ) •
          fderiv ℝ ((reducedSdmceProgram S μ).ineqCon j) Fb) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ PEmpty.elim j
  rw [NonlinearProgram.isKKTPoint_iff, isFeasible_reducedSdmceProgram_iff, hobj, hsum_con,
    hineq0, sub_zero, sub_eq_zero, frobInnerCLM_inj]
  exact ⟨fun ⟨hfeas, _, _, hst⟩ ↦ ⟨hst, hfeas⟩,
    fun ⟨hst, hfeas⟩ ↦ ⟨hfeas, fun j ↦ PEmpty.elim j, fun j ↦ PEmpty.elim j, hst⟩⟩

/-- Equality-constrained `Optimization.NonlinearProgram` for the full unit-disk SDMCE problem on
`(Fin n ⊕ Γc) → Fin 2 → ℝ` with unit-circle boundary constraints on
`(Matrix.of F).submatrix Sum.inl id`. -/
noncomputable def fullDiskSdmceProgram {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ) :
    NonlinearProgram ((Fin n ⊕ Γc) → Fin 2 → ℝ) (Fin n) PEmpty.{1} where
  obj := fun F ↦ fullDiskSdmceObj L μ (Matrix.of F)
  eqCon := fun i F ↦ unitCircleCon i ((Matrix.of F).submatrix Sum.inl id)
  ineqCon := PEmpty.elim

/-- Definitional expansion of `Papers.arxiv_2210_09125.fullDiskSdmceProgram`. -/
theorem fullDiskSdmceProgram_def {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ) :
    fullDiskSdmceProgram L μ =
      { obj := fun F ↦ fullDiskSdmceObj L μ (Matrix.of F)
        eqCon := fun i F ↦ unitCircleCon i ((Matrix.of F).submatrix Sum.inl id)
        ineqCon := PEmpty.elim } := by rfl

/-- Feasibility in `fullDiskSdmceProgram L μ` coincides with
`IsUnitBoundary ((Matrix.of F).submatrix Sum.inl id)`. -/
@[grind =]
theorem isFeasible_fullDiskSdmceProgram_iff {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ) (F : (Fin n ⊕ Γc) → Fin 2 → ℝ) :
    (fullDiskSdmceProgram L μ).IsFeasible F ↔
      IsUnitBoundary ((Matrix.of F).submatrix Sum.inl id) := by
  rw [NonlinearProgram.isFeasible_iff]
  constructor
  · intro h
    exact (forall_unitCircleCon_eq_zero_iff ((Matrix.of F).submatrix Sum.inl id)).mp h.1
  · intro h
    exact ⟨(forall_unitCircleCon_eq_zero_iff ((Matrix.of F).submatrix Sum.inl id)).mpr h,
      fun j ↦ PEmpty.elim j⟩

/-- The feasible set of `fullDiskSdmceProgram L μ` equals
`{F | IsUnitBoundary ((Matrix.of F).submatrix Sum.inl id)}`. -/
@[simp]
theorem feasibleSet_fullDiskSdmceProgram {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ) :
    (fullDiskSdmceProgram L μ).feasibleSet =
      {F : (Fin n ⊕ Γc) → Fin 2 → ℝ | IsUnitBoundary ((Matrix.of F).submatrix Sum.inl id)} := by
  ext F
  rw [NonlinearProgram.mem_feasibleSet_iff, isFeasible_fullDiskSdmceProgram_iff]
  rfl

private lemma hasStrictFDerivAt_fullDiskUnitCircleCon {n : ℕ} {Γc : Type*} [Fintype Γc]
    (i : Fin n) (F : (Fin n ⊕ Γc) → Fin 2 → ℝ) :
    HasStrictFDerivAt (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
        unitCircleCon i ((Matrix.of G).submatrix Sum.inl id))
      (frobInnerCLM (Matrix.fromRows
        (Matrix.diagonal (Pi.single i (1 : ℝ)) * (Matrix.of F).submatrix Sum.inl id) 0)) F := by
  have hcomp :
      HasStrictFDerivAt (fun G : (Fin n ⊕ Γc) → Fin 2 → ℝ ↦
          unitCircleCon i ((Matrix.of G).submatrix Sum.inl id))
        ((frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) *
            (Matrix.of F).submatrix Sum.inl id)).comp (submatrixInlCLM (n := n) (Γc := Γc))) F := by
    have hc := (hasStrictFDerivAt_unitCircleCon i
      (Matrix.of.symm ((Matrix.of F).submatrix Sum.inl id))).comp F
        (submatrixInlCLM (n := n) (Γc := Γc)).hasStrictFDerivAt
    rw [Equiv.apply_symm_apply] at hc
    exact hc
  have hderiv :
      (frobInnerCLM (Matrix.diagonal (Pi.single i (1 : ℝ)) *
          (Matrix.of F).submatrix Sum.inl id)).comp (submatrixInlCLM (n := n) (Γc := Γc)) =
        frobInnerCLM (Matrix.fromRows
          (Matrix.diagonal (Pi.single i (1 : ℝ)) * (Matrix.of F).submatrix Sum.inl id) 0) := by
    ext H
    have hHsplit :
        Matrix.fromRows ((Matrix.of H).submatrix Sum.inl id) ((Matrix.of H).submatrix Sum.inr id) =
          Matrix.of H := by
      ext (k | k) j <;> rfl
    rw [ContinuousLinearMap.comp_apply, frobInnerCLM_apply, frobInnerCLM_apply]
    conv_rhs => rw [← hHsplit]
    rw [frobInner_fromRows, frobInner_zero_left, add_zero]
    rfl
  rw [hderiv] at hcomp
  exact hcomp

private lemma sum_smul_frobInnerCLM_fullRowSelect {n : ℕ} {Γc : Type*} [Fintype Γc]
    (c : Fin n → ℝ) (Fb : Matrix (Fin n) (Fin 2) ℝ) :
    (∑ i : Fin n, c i • frobInnerCLM (Matrix.fromRows
        (Matrix.diagonal (Pi.single i (1 : ℝ)) * Fb) (0 : Matrix Γc (Fin 2) ℝ))) =
      frobInnerCLM (Matrix.fromRows (Matrix.diagonal c * Fb) (0 : Matrix Γc (Fin 2) ℝ)) := by
  ext H
  have hHsplit :
      Matrix.fromRows ((Matrix.of H).submatrix Sum.inl id) ((Matrix.of H).submatrix Sum.inr id) =
        Matrix.of H := by
    ext (k | k) j <;> rfl
  have hred := DFunLike.congr_fun (sum_smul_frobInnerCLM_rowSelect c Fb)
    (Matrix.of.symm ((Matrix.of H).submatrix Sum.inl id))
  rw [sum_apply, frobInnerCLM_apply] at hred
  rw [sum_apply, frobInnerCLM_apply]
  conv_rhs => rw [← hHsplit, frobInner_fromRows, frobInner_zero_left, add_zero]
  rw [Equiv.apply_symm_apply] at hred
  rw [← hred]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_apply, frobInnerCLM_apply, frobInnerCLM_apply, smul_eq_mul, smul_eq_mul]
  conv_lhs => rw [← hHsplit, frobInner_fromRows, frobInner_zero_left, add_zero]
  rfl

/-- **Unconditional LICQ for `fullDiskSdmceProgram`**: every full coordinate matrix `F` with
unit-circle boundary satisfies LICQ automatically. -/
theorem hasLICQ_fullDiskSdmceProgram {n : ℕ} {Γc : Type*} [Fintype Γc]
    (L : Matrix (Fin n ⊕ Γc) (Fin n ⊕ Γc) ℝ) (μ : ℝ)
    {F : (Fin n ⊕ Γc) → Fin 2 → ℝ} (hF : IsUnitBoundary ((Matrix.of F).submatrix Sum.inl id)) :
    (fullDiskSdmceProgram L μ).HasLICQ F := by
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  intro c lam _ hsum
  have hlam0 : lam = 0 := funext fun j ↦ PEmpty.elim j
  have hfd : ∀ i : Fin n, fderiv ℝ ((fullDiskSdmceProgram L μ).eqCon i) F =
      frobInnerCLM (Matrix.fromRows
        (Matrix.diagonal (Pi.single i (1 : ℝ)) * (Matrix.of F).submatrix Sum.inl id) 0) :=
    fun i ↦ (hasStrictFDerivAt_fullDiskUnitCircleCon i F).hasFDerivAt.fderiv
  have hineq0 : (∑ j : PEmpty, lam j • fderiv ℝ ((fullDiskSdmceProgram L μ).ineqCon j) F) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ PEmpty.elim j
  rw [hineq0, add_zero] at hsum
  have hsum' : ∑ i : Fin n, c i • frobInnerCLM (Matrix.fromRows
      (Matrix.diagonal (Pi.single i (1 : ℝ)) * (Matrix.of F).submatrix Sum.inl id)
      (0 : Matrix Γc (Fin 2) ℝ)) = 0 := by
    have heq : (∑ i : Fin n, c i • fderiv ℝ ((fullDiskSdmceProgram L μ).eqCon i) F) =
        ∑ i : Fin n, c i • frobInnerCLM (Matrix.fromRows
          (Matrix.diagonal (Pi.single i (1 : ℝ)) * (Matrix.of F).submatrix Sum.inl id)
          (0 : Matrix Γc (Fin 2) ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hfd i]
    exact heq.symm.trans hsum
  rw [sum_smul_frobInnerCLM_fullRowSelect, frobInnerCLM_eq_zero_iff] at hsum'
  have htop : Matrix.diagonal c * (Matrix.of F).submatrix Sum.inl id = 0 := by
    ext i j
    simpa using congrFun (congrFun hsum' (Sum.inl i)) j
  refine ⟨funext fun i ↦ ?_, hlam0⟩
  have hdot : rdot (Matrix.diagonal c * (Matrix.of F).submatrix Sum.inl id)
      ((Matrix.of F).submatrix Sum.inl id) i = 0 := by
    rw [htop, rdot_zero_left, Pi.zero_apply]
  rw [rdot_diagonal_mul_left, (isUnitBoundary_iff _).mp hF i, mul_one] at hdot
  exact hdot

/-- **Exact bridge between Banach-space KKT and matrix KKT (full problem)**: for symmetric
`Lbbᵀ = Lbb` and `Liiᵀ = Lii`, `(F, lam, PEmpty.elim)` is a `NonlinearProgram.IsKKTPoint` of
`fullDiskSdmceProgram (fromBlocks Lbb Lbi Lbiᵀ Lii) μ` if and only if
`IsFullKKTPoint Lbb Lbi Lbiᵀ Lii μ ((Matrix.of F).submatrix Sum.inl id)
((Matrix.of F).submatrix Sum.inr id) lam`. -/
theorem isKKTPoint_fullDiskSdmceProgram_iff {n : ℕ} {Γc : Type*} [Fintype Γc]
    {Lbb : Matrix (Fin n) (Fin n) ℝ} (Lbi : Matrix (Fin n) Γc ℝ) {Lii : Matrix Γc Γc ℝ}
    (hLbb : Lbbᵀ = Lbb) (hLii : Liiᵀ = Lii) (μ : ℝ)
    (F : (Fin n ⊕ Γc) → Fin 2 → ℝ) (lam : Fin n → ℝ) :
    (fullDiskSdmceProgram (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ).IsKKTPoint F lam PEmpty.elim ↔
      IsFullKKTPoint Lbb Lbi Lbiᵀ Lii μ
        ((Matrix.of F).submatrix Sum.inl id) ((Matrix.of F).submatrix Sum.inr id) lam := by
  set Fb := (Matrix.of F).submatrix Sum.inl id
  set Fi := (Matrix.of F).submatrix Sum.inr id
  have hobj : fderiv ℝ (fullDiskSdmceProgram (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ).obj F =
      frobInnerCLM (Matrix.fromRows
        (Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat))
        (Lbiᵀ * Fb + Lii * Fi)) :=
    (hasStrictFDerivAt_fullDiskSdmceObj hLbb hLii μ F).hasFDerivAt.fderiv
  have hcon : ∀ i : Fin n,
      fderiv ℝ ((fullDiskSdmceProgram (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ).eqCon i) F =
        frobInnerCLM (Matrix.fromRows
          (Matrix.diagonal (Pi.single i (1 : ℝ)) * Fb) 0) :=
    fun i ↦ (hasStrictFDerivAt_fullDiskUnitCircleCon i F).hasFDerivAt.fderiv
  have hsum_con :
      (∑ i : Fin n, lam i •
          fderiv ℝ ((fullDiskSdmceProgram (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ).eqCon i) F) =
        frobInnerCLM (Matrix.fromRows (Matrix.diagonal lam * Fb) (0 : Matrix Γc (Fin 2) ℝ)) := by
    rw [← sum_smul_frobInnerCLM_fullRowSelect]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcon i]
  have hineq0 :
      (∑ j : PEmpty, (PEmpty.elim j : ℝ) •
          fderiv ℝ ((fullDiskSdmceProgram (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ).ineqCon j) F) =
        0 :=
    Finset.sum_eq_zero fun j _ ↦ PEmpty.elim j
  rw [NonlinearProgram.isKKTPoint_iff, isFeasible_fullDiskSdmceProgram_iff, hobj, hsum_con,
    hineq0, sub_zero, sub_eq_zero, frobInnerCLM_inj, isFullKKTPoint_iff]
  have hrows :
      Matrix.fromRows
        (Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat))
        (Lbiᵀ * Fb + Lii * Fi) =
      Matrix.fromRows (Matrix.diagonal lam * Fb) (0 : Matrix Γc (Fin 2) ℝ) ↔
        Lbb * Fb + Lbi * Fi - ((μ * diskAreaDeviation Fb) / 2) • (diffMat2 n * Fb * thetaMat) =
          Matrix.diagonal lam * Fb ∧ Lbiᵀ * Fb + Lii * Fi = 0 := by
    constructor
    · intro h
      refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
      · simpa using congrFun (congrFun h (Sum.inl i)) j
      · simpa using congrFun (congrFun h (Sum.inr i)) j
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  rw [hrows]
  exact ⟨fun ⟨hfeas, _, _, h1, h2⟩ ↦ ⟨h1, h2, hfeas⟩,
    fun ⟨h1, h2, hfeas⟩ ↦ ⟨hfeas, fun j ↦ PEmpty.elim j, fun j ↦ PEmpty.elim j, h1, h2⟩⟩

end NonlinearProgramBridge

/-! ### Section 4: First-Order KKT Necessity and Global KKT Minimizers -/

section KKTNecessity

/-- **First-order KKT necessity (reduced disk SDMCE)**: every local minimizer `Fb` of
`reducedSdmceObj S μ` on `{Fb' | IsUnitBoundary Fb'}` (for symmetric `Sᵀ = S`) admits a unique
Lagrange multiplier vector `lam : Fin n → ℝ` satisfying `IsReducedKKTPoint S μ Fb lam`. -/
theorem existsUnique_isReducedKKTPoint_of_isLocalMinOn {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (μ : ℝ) {Fb : Matrix (Fin n) (Fin 2) ℝ} (hFb : IsUnitBoundary Fb)
    (hmin : IsLocalMinOn (reducedSdmceObj S μ) {Fb' | IsUnitBoundary Fb'} Fb) :
    ∃! lam : Fin n → ℝ, IsReducedKKTPoint S μ Fb lam := by
  let Fb' : Fin n → Fin 2 → ℝ := Matrix.of.symm Fb
  have hFb'_eq : Matrix.of Fb' = Fb := Equiv.apply_symm_apply Matrix.of Fb
  have hFeq : {Z : Fin n → Fin 2 → ℝ | ∀ i : Fin n, unitCircleCon i (Matrix.of Z) =
      unitCircleCon i (Matrix.of Fb')} =
      {Z : Fin n → Fin 2 → ℝ | IsUnitBoundary (Matrix.of Z)} := by
    ext Z
    simp only [Set.mem_ofPred_eq, hFb'_eq,
      show ∀ i, unitCircleCon i Fb = 0 from (forall_unitCircleCon_eq_zero_iff Fb).mpr hFb,
      forall_unitCircleCon_eq_zero_iff]
  have hextr : IsLocalExtrOn (fun Z : Fin n → Fin 2 → ℝ ↦ reducedSdmceObj S μ (Matrix.of Z))
      {Z : Fin n → Fin 2 → ℝ | ∀ i : Fin n, unitCircleCon i (Matrix.of Z) =
        unitCircleCon i (Matrix.of Fb')} Fb' := by
    rw [hFeq]
    exact Or.inl hmin
  obtain ⟨Λ, Λ₀, hne, hlin⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt
    (fun i ↦ hasStrictFDerivAt_unitCircleCon i Fb')
    (hasStrictFDerivAt_reducedSdmceObj hS μ Fb')
  rw [hFb'_eq] at hlin
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hlin
    have hΛ0 : Λ = 0 :=
      funext (Fintype.linearIndependent_iff.mp (linearIndependent_unitCircleCon_derivs hFb) Λ hlin)
    exact hne (Prod.ext hΛ0 h0)
  let lam : Fin n → ℝ := fun i ↦ -(Λ i / Λ₀)
  have hstat : reducedSdmceGrad S μ Fb = Matrix.diagonal lam * Fb := by
    rw [← frobInnerCLM_inj]
    rw [sum_smul_frobInnerCLM_rowSelect] at hlin
    have hscaled : (Λ₀⁻¹) • (frobInnerCLM (Matrix.diagonal Λ * Fb) +
        Λ₀ • frobInnerCLM (reducedSdmceGrad S μ Fb)) = 0 := by
      simpa only [smul_zero] using congrArg (Λ₀⁻¹ • ·) hlin
    rw [smul_add, smul_smul, inv_mul_cancel₀ hΛ₀_ne, one_smul, ← frobInnerCLM_smul] at hscaled
    have hmat : reducedSdmceGrad S μ Fb = -(Λ₀⁻¹ • (Matrix.diagonal Λ * Fb)) := by
      have h0 := (frobInnerCLM_eq_zero_iff _).mp (by
        rwa [← frobInnerCLM_add] at hscaled)
      exact eq_neg_of_add_eq_zero_right h0
    have hlam_eq : -(Λ₀⁻¹ • (Matrix.diagonal Λ * Fb)) = Matrix.diagonal lam * Fb := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, lam]
      ring
    rw [hmat, hlam_eq]
  exact ⟨lam, ⟨hstat, hFb⟩, fun lam' h' ↦ unique_multiplier_of_isReducedKKTPoint h' ⟨hstat, hFb⟩⟩

/-- **First-order KKT necessity (full disk SDMCE)**: every local minimizer `F` of
`fullDiskSdmceObj (fromBlocks Lbb Lbi Lbiᵀ Lii) μ` on
`{G | IsUnitBoundary (G.submatrix Sum.inl id)}` (with `Lbbᵀ = Lbb` and `Lii.PosDef`) admits a
unique Lagrange multiplier vector `lam : Fin n → ℝ` satisfying both KKT equations
`IsFullKKTPoint Lbb Lbi Lbiᵀ Lii μ (F.submatrix Sum.inl id) (F.submatrix Sum.inr id) lam`. -/
theorem existsUnique_isFullKKTPoint_of_isLocalMinOn {n : ℕ} {Γc : Type*} [Fintype Γc]
    {Lbb : Matrix (Fin n) (Fin n) ℝ} (Lbi : Matrix (Fin n) Γc ℝ)
    {Lii : Matrix Γc Γc ℝ} (hLbb : Lbbᵀ = Lbb) (hLii : Lii.PosDef) (μ : ℝ)
    {F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ} (hF : IsUnitBoundary (F.submatrix Sum.inl id))
    (hmin : IsLocalMinOn (fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ)
      {G | IsUnitBoundary (G.submatrix Sum.inl id)} F) :
    ∃! lam : Fin n → ℝ,
      IsFullKKTPoint Lbb Lbi Lbiᵀ Lii μ (F.submatrix Sum.inl id) (F.submatrix Sum.inr id) lam := by
  classical
  obtain ⟨hFi, hred_min⟩ := (isLocalMinOn_fullDiskSdmceObj_iff Lbb Lbi hLii μ hF).mp hmin
  have hS : (schurMat Lbb Lbi Lbiᵀ Lii)ᵀ = schurMat Lbb Lbi Lbiᵀ Lii :=
    schurMat_transpose hLbb hLii.isHermitian.isSymm.eq rfl
  obtain ⟨lam, hlam, huniq⟩ := existsUnique_isReducedKKTPoint_of_isLocalMinOn hS μ hF hred_min
  refine ⟨lam,
    (isFullKKTPoint_iff_harmonicExt Lbb Lbi Lbiᵀ hLii.isUnit μ _ _ lam).mpr ⟨hFi, hlam⟩,
    fun lam' hlam' ↦ ?_⟩
  exact huniq lam' ((isFullKKTPoint_iff_harmonicExt Lbb Lbi Lbiᵀ hLii.isUnit μ _ _ lam').mp hlam').2

/-- **Existence of a reduced global minimizer satisfying KKT**: for every symmetric `Sᵀ = S` and
penalty `μ`, there exists a unit-circle global minimizer `Fb` of `reducedSdmceObj S μ` together
with a Lagrange multiplier vector `lam` satisfying `IsReducedKKTPoint S μ Fb lam`. -/
theorem exists_minimizer_isReducedKKTPoint {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (μ : ℝ) :
    ∃ (Fb : Matrix (Fin n) (Fin 2) ℝ) (lam : Fin n → ℝ),
      IsMinOn (reducedSdmceObj S μ) {Fb' | IsUnitBoundary Fb'} Fb ∧
        IsReducedKKTPoint S μ Fb lam := by
  obtain ⟨Fb, hFb, hmin⟩ := exists_minimizer_reducedSdmceObj S μ
  obtain ⟨lam, hlam, _⟩ :=
    existsUnique_isReducedKKTPoint_of_isLocalMinOn hS μ hFb hmin.isLocalMinOn
  exact ⟨Fb, lam, hmin, hlam⟩

/-- **Existence of a full global minimizer satisfying KKT**: for `Lbbᵀ = Lbb`, `Lii.PosDef`, and
any penalty `μ`, there exists a global minimizer `F` of
`fullDiskSdmceObj (fromBlocks Lbb Lbi Lbiᵀ Lii) μ` on
`{G | IsUnitBoundary (G.submatrix Sum.inl id)}` together with a Lagrange multiplier `lam`
satisfying
`IsFullKKTPoint Lbb Lbi Lbiᵀ Lii μ (F.submatrix Sum.inl id) (F.submatrix Sum.inr id) lam`. -/
theorem exists_minimizer_isFullKKTPoint {n : ℕ} {Γc : Type*} [Fintype Γc]
    {Lbb : Matrix (Fin n) (Fin n) ℝ} (Lbi : Matrix (Fin n) Γc ℝ) {Lii : Matrix Γc Γc ℝ}
    (hLbb : Lbbᵀ = Lbb) (hLii : Lii.PosDef) (μ : ℝ) :
    ∃ (F : Matrix (Fin n ⊕ Γc) (Fin 2) ℝ) (lam : Fin n → ℝ),
      IsMinOn (fullDiskSdmceObj (Matrix.fromBlocks Lbb Lbi Lbiᵀ Lii) μ)
          {G | IsUnitBoundary (G.submatrix Sum.inl id)} F ∧
        IsFullKKTPoint Lbb Lbi Lbiᵀ Lii μ
          (F.submatrix Sum.inl id) (F.submatrix Sum.inr id) lam := by
  classical
  obtain ⟨F, hF, _, hmin⟩ := exists_minimizer_fullDiskSdmceObj Lbb Lbi hLii μ
  obtain ⟨lam, hlam, _⟩ :=
    existsUnique_isFullKKTPoint_of_isLocalMinOn Lbi hLbb hLii μ hF hmin.isLocalMinOn
  exact ⟨F, lam, hmin, hlam⟩

end KKTNecessity

/-! ### Section 5: Concrete 5-Vertex Wheel Triangulation KKT Witness (`Fin 4 ⊕ Fin 1`) -/

section Wheel4Witness

private lemma angleMatrix_regularAngles_four_entries (i : Fin 4) (j : Fin 2) :
    angleMatrix (regularAngles 4) i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
      | 2, 0 => -1 | 2, 1 => 0 | 3, 0 => 0 | 3, 1 => -1 := by
  fin_cases i <;> fin_cases j <;> dsimp only
  · change angleMatrix (regularAngles 4) 0 0 = 1
    simp [angleMatrix_apply_zero, regularAngles_apply]
  · change angleMatrix (regularAngles 4) 0 1 = 0
    simp [angleMatrix_apply_one, regularAngles_apply]
  · change angleMatrix (regularAngles 4) 1 0 = 0
    rw [angleMatrix_apply_zero, regularAngles_apply,
      show (2 * Real.pi * ((1 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
  · change angleMatrix (regularAngles 4) 1 1 = 1
    rw [angleMatrix_apply_one, regularAngles_apply,
      show (2 * Real.pi * ((1 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
      Real.sin_pi_div_two]
  · change angleMatrix (regularAngles 4) 2 0 = -1
    rw [angleMatrix_apply_zero, regularAngles_apply,
      show (2 * Real.pi * ((2 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi by norm_num; ring,
      Real.cos_pi]
  · change angleMatrix (regularAngles 4) 2 1 = 0
    rw [angleMatrix_apply_one, regularAngles_apply,
      show (2 * Real.pi * ((2 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi by norm_num; ring,
      Real.sin_pi]
  · change angleMatrix (regularAngles 4) 3 0 = 0
    rw [angleMatrix_apply_zero, regularAngles_apply,
      show (2 * Real.pi * ((3 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
        norm_num; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  · change angleMatrix (regularAngles 4) 3 1 = -1
    rw [angleMatrix_apply_one, regularAngles_apply,
      show (2 * Real.pi * ((3 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
        norm_num; ring, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma wheel4_schur_mul_square :
    schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii * angleMatrix (regularAngles 4) =
      (3 : ℝ) • angleMatrix (regularAngles 4) := by
  rw [wheel4SchurMat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, angleMatrix_regularAngles_four_entries] <;> norm_num

private lemma diffMat2_square_mul_thetaMat :
    diffMat2 4 * angleMatrix (regularAngles 4) * thetaMat =
      (2 : ℝ) • angleMatrix (regularAngles 4) := by
  have hsq : angleMatrix (regularAngles 4) = Matrix.of fun i : Fin 4 ↦ fun j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
      | 2, 0 => -1 | 2, 1 => 0 | 3, 0 => 0 | 3, 1 => -1 := by
    ext i j
    exact angleMatrix_regularAngles_four_entries i j
  rw [hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, diffMat2_def,
      cyclicShiftMat_apply, thetaMat_def] <;> norm_num [Fin.ext_iff]

/-- **Intended-domain reduced KKT witness (5-vertex wheel triangulation)**: for every penalty
parameter `μ : ℝ`, the regular unit-circle square `angleMatrix (regularAngles 4)` is an exact
reduced KKT point for the 5-vertex wheel Schur complement with constant Lagrange multiplier
`lam i = 3 - μ * (Real.pi - 2)`. -/
theorem wheel4_square_isReducedKKTPoint (μ : ℝ) :
    IsReducedKKTPoint (schurMat wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii) μ
      (angleMatrix (regularAngles 4)) (fun _ ↦ 3 - μ * (Real.pi - 2)) := by
  rw [isReducedKKTPoint_iff]
  refine ⟨?_, isUnitBoundary_angleMatrix _⟩
  rw [wheel4_schur_mul_square, diffMat2_square_mul_thetaMat, diskAreaDeviation_def,
    diskArea_angleMatrix_regularAngles_four]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- **Intended-domain full KKT witness (5-vertex wheel triangulation)**: for every penalty
parameter `μ : ℝ`, the regular unit-circle square paired with its zero harmonic interior lift
(`harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4)) = 0`) is an exact full disk
SDMCE KKT point with constant Lagrange multiplier `lam i = 3 - μ * (Real.pi - 2)`. -/
theorem wheel4_square_isFullKKTPoint (μ : ℝ) :
    IsFullKKTPoint wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii μ
      (angleMatrix (regularAngles 4))
      (harmonicExt wheel4Lii wheel4Lib (angleMatrix (regularAngles 4)))
      (fun _ ↦ 3 - μ * (Real.pi - 2)) :=
  (isFullKKTPoint_iff_harmonicExt wheel4Lbb wheel4Lbi wheel4Lib wheel4Lii_posDef.isUnit μ _ _ _).mpr
    ⟨rfl, wheel4_square_isReducedKKTPoint μ⟩

end Wheel4Witness

end Papers.arxiv_2210_09125
