module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.StructuredHermite.SecondOrderKrylov
public import Papers.arxiv_2201_06518.VibroAcoustic

/-!
# Petrov–Galerkin Projection and Second-Order Arnoldi Interpolation

Structure-preserving Petrov–Galerkin projection of frequency-domain vibro-acoustic systems,
frequency-affine realization preservation across the Case A–C model hierarchy, one-sided Galerkin
Hermitian and complex-symmetric structure preservation, multi-point matrix Hermite interpolation,
shifted quadratic dynamic stiffness representations, single-shift and multi-shift second-order
Arnoldi SISO moment matching, and a concrete `Fin 2` to `Fin 1` benchmark witness under standard
Lean axioms.

## Main declarations

* `projBilin`, `projBilin_def`, `projBilin_zero_left`, `projBilin_eq_structuredRedStiff`,
  `projInput`, `projInput_def`, `projInput_zero_left`,
  `projOutput`, `projOutput_def`, `projOutput_zero_left`,
  `vibroRedTransfer`, `vibroRedTransfer_def`, `vibroRedTransfer_zero_output`,
  `vibroDynStiff_projBilin`, `vibroRedTransfer_eq_structuredRedTransfer`.
* `projBilin_freqAffine`, `projInput_freqAffine`,
  `vibroRedTransfer_const_eq_sotfTransfer`,
  `vibroRedTransfer_caseA_eq`, `vibroRedTransfer_caseB_eq`, `vibroRedTransfer_caseC_eq`,
  `isHermitian_projBilin_self`, `isSymm_real_conjTranspose_mul_mul`,
  `isSymm_projBilin_map_ofReal_self`.
* `SatisfiesHermiteInterp`, `satisfiesHermiteInterp_iff`,
  `sotfDynStiff_eq_shifted`, `sotfTransfer_eq_shifted`,
  `sotfTransfer_secondOrderKrylov_moment_match_shifted`,
  `sotfTransfer_secondOrderKrylov_two_sided_shifted`,
  `sotfTransfer_secondOrderKrylov_moment_match_zero`,
  `sotfTransfer_secondOrderKrylov_two_sided_zero`,
  `sotfTransfer_satisfiesHermiteInterp_of_multiShift_krylov_right`,
  `sotfTransfer_satisfiesHermiteInterp_of_multiShift_krylov`,
  `sotfTransfer_secondOrderKrylov_witness_fin_two`.

## Source correspondence

Formalizes Section 3.1, Section 3.2, and Section 3.2.1 (plus the one-sided Galerkin symmetry
properties used in Section 4) of Q. Aumann and S. W. R. Werner, *Structured model order reduction
for vibro-acoustic problems using interpolation and balancing methods* (`arXiv:2201.06518v1`):
* Section 3.1 and Equations (9)–(11) (`sections/mor.tex`, lines 11–75):
  `projBilin`, `projInput`, `projOutput`, `vibroRedTransfer`, `vibroDynStiff_projBilin`,
  `vibroRedTransfer_eq_structuredRedTransfer`, `projBilin_freqAffine`, `projInput_freqAffine`,
  `vibroRedTransfer_const_eq_sotfTransfer`, `vibroRedTransfer_caseA_eq`,
  `vibroRedTransfer_caseB_eq`, `vibroRedTransfer_caseC_eq`, `isHermitian_projBilin_self`,
  `isSymm_real_conjTranspose_mul_mul`, `isSymm_projBilin_map_ofReal_self`.
* Section 3.2–3.2.1 and Equations (12)–(13) (`sections/mor.tex`, lines 79–170):
  `SatisfiesHermiteInterp`, `satisfiesHermiteInterp_iff`, `sotfDynStiff_eq_shifted`,
  `sotfTransfer_eq_shifted`, `sotfTransfer_secondOrderKrylov_moment_match_shifted`,
  `sotfTransfer_secondOrderKrylov_two_sided_shifted`,
  `sotfTransfer_secondOrderKrylov_moment_match_zero`,
  `sotfTransfer_secondOrderKrylov_two_sided_zero`,
  `sotfTransfer_satisfiesHermiteInterp_of_multiShift_krylov_right`,
  `sotfTransfer_satisfiesHermiteInterp_of_multiShift_krylov`,
  `sotfTransfer_secondOrderKrylov_witness_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06518

open Matrix
open scoped ContDiff Matrix Matrix.Norms.Operator

/-! ### 1. Petrov–Galerkin Projection and Frequency-Affine Structure Preservation -/

section Projection

/-- Hermitian Petrov–Galerkin bilinear matrix projection `Wᴴ * A(s) * V`. -/
def projBilin {n r : Type*} [Fintype n] (A : ℂ → Matrix n n ℂ) (V W : Matrix n r ℂ)
    (s : ℂ) : Matrix r r ℂ :=
  Wᴴ * A s * V

/-- Definitional expansion of `projBilin`. -/
theorem projBilin_def {n r : Type*} [Fintype n] (A : ℂ → Matrix n n ℂ) (V W : Matrix n r ℂ)
    (s : ℂ) : projBilin A V W s = Wᴴ * A s * V := by
  rfl

/-- Zero-matrix simplification for `projBilin`. -/
@[simp, grind =]
theorem projBilin_zero_left {n r : Type*} [Fintype n] (V W : Matrix n r ℂ) (s : ℂ) :
    projBilin (0 : ℂ → Matrix n n ℂ) V W s = 0 := by
  simp [projBilin_def]

/-- Identification of `projBilin` with `Matrix.structuredRedStiff`. -/
theorem projBilin_eq_structuredRedStiff {n r : Type*} [Fintype n]
    (A : ℂ → Matrix n n ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    projBilin A V W s = structuredRedStiff A V W s := by
  rw [projBilin_def, structuredRedStiff_def]

/-- Hermitian Petrov–Galerkin input matrix projection `Wᴴ * F(s)`. -/
def projInput {n m r : Type*} [Fintype n] (F : ℂ → Matrix n m ℂ) (W : Matrix n r ℂ)
    (s : ℂ) : Matrix r m ℂ :=
  Wᴴ * F s

/-- Definitional expansion of `projInput`. -/
theorem projInput_def {n m r : Type*} [Fintype n] (F : ℂ → Matrix n m ℂ) (W : Matrix n r ℂ)
    (s : ℂ) : projInput F W s = Wᴴ * F s := by
  rfl

/-- Zero-input simplification for `projInput`. -/
@[simp, grind =]
theorem projInput_zero_left {n m r : Type*} [Fintype n] (W : Matrix n r ℂ) (s : ℂ) :
    projInput (0 : ℂ → Matrix n m ℂ) W s = 0 := by
  simp [projInput_def]

/-- Petrov–Galerkin output matrix projection `G * V`. -/
def projOutput {p n r : Type*} [Fintype n] (G : Matrix p n ℂ) (V : Matrix n r ℂ) :
    Matrix p r ℂ :=
  G * V

/-- Definitional expansion of `projOutput`. -/
theorem projOutput_def {p n r : Type*} [Fintype n] (G : Matrix p n ℂ) (V : Matrix n r ℂ) :
    projOutput G V = G * V := by
  rfl

/-- Zero-output simplification for `projOutput`. -/
@[simp, grind =]
theorem projOutput_zero_left {p n r : Type*} [Fintype n] (V : Matrix n r ℂ) :
    projOutput (0 : Matrix p n ℂ) V = 0 := by
  simp [projOutput_def]

/-- Reduced-order vibro-acoustic transfer function obtained by Petrov–Galerkin projection of
`(M, C, K, F, G)` onto right subspace basis `V` and left subspace basis `W`. -/
noncomputable def vibroRedTransfer {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) : Matrix p m ℂ :=
  vibroTransfer (projBilin M V W) (projBilin C V W) (projBilin K V W)
    (projInput F W) (projOutput G V) s

/-- Definitional expansion of `vibroRedTransfer`. -/
theorem vibroRedTransfer_def {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    vibroRedTransfer M C K F G V W s =
      vibroTransfer (projBilin M V W) (projBilin C V W) (projBilin K V W)
        (projInput F W) (projOutput G V) s := by
  rfl

/-- Zero-output simplification for `vibroRedTransfer`. -/
@[simp, grind =]
theorem vibroRedTransfer_zero_output {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    vibroRedTransfer M C K F (0 : Matrix p n ℂ) V W s = 0 := by
  rw [vibroRedTransfer_def, vibroTransfer_eq_mul_inv_mul, projOutput_zero_left,
    Matrix.zero_mul, Matrix.zero_mul]

/-- Petrov–Galerkin projection commutes with assembly of the dynamic stiffness matrix:
`vibroDynStiff (projBilin M V W) (projBilin C V W) (projBilin K V W) s` equals
`Matrix.structuredRedStiff (vibroDynStiff M C K) V W s`. -/
theorem vibroDynStiff_projBilin {n r : Type*} [Fintype n]
    (M C K : ℂ → Matrix n n ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    vibroDynStiff (projBilin M V W) (projBilin C V W) (projBilin K V W) s =
      structuredRedStiff (vibroDynStiff M C K) V W s := by
  rw [vibroDynStiff_def, structuredRedStiff_def, vibroDynStiff_def,
    projBilin_def, projBilin_def, projBilin_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Equivalence between the projected vibro-acoustic transfer function `vibroRedTransfer` and
`Matrix.structuredRedTransfer` applied to `vibroDynStiff M C K`. -/
theorem vibroRedTransfer_eq_structuredRedTransfer {n m p r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    vibroRedTransfer M C K F G V W s =
      structuredRedTransfer (fun _ ↦ G) (vibroDynStiff M C K) F V W s := by
  rw [vibroRedTransfer_def, vibroTransfer_eq_mul_inv_mul, structuredRedTransfer_def,
    vibroDynStiff_projBilin, projOutput_def, projInput_def]

/-- **Frequency-affine bilinear structure preservation**: Petrov–Galerkin projection of a
frequency-affine matrix family `∑ k, g k s • A k` preserves the scalar frequency functions `g k`
with constant reduced matrices `Wᴴ * A k * V`. -/
theorem projBilin_freqAffine {n r κ : Type*} [Fintype n] [Fintype κ]
    (g : κ → ℂ → ℂ) (A : κ → Matrix n n ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    projBilin (fun s ↦ ∑ k : κ, g k s • A k) V W s =
      ∑ k : κ, g k s • (Wᴴ * A k * V) := by
  rw [projBilin_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Frequency-affine input structure preservation**: Petrov–Galerkin projection of a
frequency-affine input family `∑ k, g k s • F_k k` preserves the scalar frequency functions `g k`
with constant reduced input matrices `Wᴴ * F_k k`. -/
theorem projInput_freqAffine {n m r κ : Type*} [Fintype n] [Fintype κ]
    (g : κ → ℂ → ℂ) (F_k : κ → Matrix n m ℂ) (W : Matrix n r ℂ) (s : ℂ) :
    projInput (fun s ↦ ∑ k : κ, g k s • F_k k) W s =
      ∑ k : κ, g k s • (Wᴴ * F_k k) := by
  rw [projInput_def, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul]

/-- Petrov–Galerkin projection of a constant-coefficient second-order system yields a
constant-coefficient second-order transfer function with projected matrices
`(Wᴴ * M * V, Wᴴ * C * V, Wᴴ * K * V, Wᴴ * F, G * V)`. -/
theorem vibroRedTransfer_const_eq_sotfTransfer {n m p r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G V W s =
      sotfTransfer (Wᴴ * M * V) (Wᴴ * C * V) (Wᴴ * K * V) (Wᴴ * F) (G * V) s := by
  rw [vibroRedTransfer_def, sotfTransfer_def, vibroTransfer_eq_mul_inv_mul,
    vibroTransfer_eq_mul_inv_mul, vibroDynStiff_def, vibroDynStiff_def,
    projBilin_def, projBilin_def, projBilin_def, projInput_def, projOutput_def]

/-- **Case A structure preservation**: Petrov–Galerkin projection of a Case A system with
proportional damping `(d₁, d₂)` is again a Case A transfer function with the same damping
coefficients `(d₁, d₂)` and projected constant matrices. -/
theorem vibroRedTransfer_caseA_eq {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (d₁ d₂ : ℂ) (M K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    vibroRedTransfer (fun _ ↦ M) (fun _ ↦ rayleighDamping d₁ d₂ M K) (fun _ ↦ K)
        (fun _ ↦ F) G V W s =
      caseATransfer d₁ d₂ (Wᴴ * M * V) (Wᴴ * K * V) (Wᴴ * F) (G * V) s := by
  rw [vibroRedTransfer_const_eq_sotfTransfer, caseATransfer_def]
  have hray : Wᴴ * rayleighDamping d₁ d₂ M K * V =
      rayleighDamping d₁ d₂ (Wᴴ * M * V) (Wᴴ * K * V) := by
    rw [rayleighDamping_def, rayleighDamping_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hray]

/-- **Case B structure preservation**: Petrov–Galerkin projection of a Case B interior acoustic
system with wave speed `c` is again a Case B transfer function with the same wave speed `c` and
projected matrices. -/
theorem vibroRedTransfer_caseB_eq {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (c : ℂ) (M C K : Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    vibroRedTransfer (fun _ ↦ (c ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) F G V W s =
      caseBTransfer c (Wᴴ * M * V) (Wᴴ * C * V) (Wᴴ * K * V) (projInput F W) (G * V) s := by
  rw [vibroRedTransfer_def, caseBTransfer_def, acousticCavityTransfer_def]
  have hmass : projBilin (fun _ ↦ (c ^ 2)⁻¹ • M) V W =
      fun _ ↦ (c ^ 2)⁻¹ • (Wᴴ * M * V) := by
    funext w
    rw [projBilin_def, Matrix.mul_smul, Matrix.smul_mul]
  have hC : projBilin (fun _ ↦ C) V W = fun _ ↦ Wᴴ * C * V :=
    funext fun _ ↦ projBilin_def _ _ _ _
  have hK : projBilin (fun _ ↦ K) V W = fun _ ↦ Wᴴ * K * V :=
    funext fun _ ↦ projBilin_def _ _ _ _
  rw [hmass, hC, hK, projOutput_def]

/-- **Case C structure preservation**: Petrov–Galerkin projection of a Case C vibro-acoustic
system with frequency-dependent material functions `φ` and viscoelastic matrices `C_visc` is again
a Case C transfer function with the same scalar functions `φ` and projected matrices
`fun i ↦ Wᴴ * C_visc i * V`. -/
theorem vibroRedTransfer_caseC_eq {n m p r ι : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype ι]
    (M C K : Matrix n n ℂ) (φ : ι → ℂ → ℂ) (C_visc : ι → Matrix n n ℂ)
    (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun w ↦ K + ∑ i, φ i w • C_visc i) F G V W s =
      caseCTransfer (Wᴴ * M * V) (Wᴴ * C * V) (Wᴴ * K * V) φ
        (fun i ↦ Wᴴ * C_visc i * V) (projInput F W) (G * V) s := by
  rw [vibroRedTransfer_def, caseCTransfer_eq_vibroTransfer]
  have hM : projBilin (fun _ ↦ M) V W = fun _ ↦ Wᴴ * M * V :=
    funext fun _ ↦ projBilin_def _ _ _ _
  have hC : projBilin (fun _ ↦ C) V W = fun _ ↦ Wᴴ * C * V :=
    funext fun _ ↦ projBilin_def _ _ _ _
  have hstiff : projBilin (fun w ↦ K + ∑ i, φ i w • C_visc i) V W =
      fun w ↦ Wᴴ * K * V + ∑ i, φ i w • (Wᴴ * C_visc i * V) := by
    funext w
    have hsum := projBilin_freqAffine φ C_visc V W w
    rw [projBilin_def] at hsum
    rw [projBilin_def, Matrix.mul_add, Matrix.add_mul, hsum]
  rw [hM, hC, hstiff, projOutput_def]

/-- One-sided Galerkin projection (`W = V`) preserves Hermitian symmetry of `A s`. -/
theorem isHermitian_projBilin_self {n r : Type*} [Fintype n]
    {A : ℂ → Matrix n n ℂ} (V : Matrix n r ℂ) {s : ℂ} (hA : (A s).IsHermitian) :
    (projBilin A V V s).IsHermitian := by
  rw [projBilin_def]
  exact isHermitian_conjTranspose_mul_mul V hA

private lemma conjTranspose_map_ofReal {n r : Type*} (V_real : Matrix n r ℝ) :
    (V_real.map Complex.ofReal)ᴴ = (V_real.map Complex.ofReal)ᵀ := by
  ext i j
  simp [conjTranspose_apply]

/-- One-sided Galerkin projection by a real basis `V_real.map Complex.ofReal` preserves complex
transpose symmetry (`Matrix.IsSymm`). -/
theorem isSymm_real_conjTranspose_mul_mul {n r : Type*} [Fintype n]
    {A : Matrix n n ℂ} (V_real : Matrix n r ℝ) (hA : A.IsSymm) :
    ((V_real.map Complex.ofReal)ᴴ * A * (V_real.map Complex.ofReal)).IsSymm := by
  rw [IsSymm, conjTranspose_map_ofReal, transpose_mul, transpose_mul, transpose_transpose,
    hA.eq, Matrix.mul_assoc]

/-- One-sided Galerkin `projBilin` with a real basis `V_real.map Complex.ofReal` preserves complex
transpose symmetry of `A s`. -/
theorem isSymm_projBilin_map_ofReal_self {n r : Type*} [Fintype n]
    {A : ℂ → Matrix n n ℂ} (V_real : Matrix n r ℝ) {s : ℂ} (hA : (A s).IsSymm) :
    (projBilin A (V_real.map Complex.ofReal) (V_real.map Complex.ofReal) s).IsSymm := by
  rw [projBilin_def]
  exact isSymm_real_conjTranspose_mul_mul V_real hA

end Projection

/-! ### 2. Multi-Point Hermite Interpolation and Second-Order Arnoldi Moment Matching -/

section HermiteAndArnoldi

/-- Multi-point matrix Hermite interpolation condition: `H` and `H_r` have matching complex
derivatives of all orders `i ≤ ℓ j` at every interpolation shift `σ j`. -/
def SatisfiesHermiteInterp {p m ι : Type*} [Fintype p] [Fintype m]
    (H H_r : ℂ → Matrix p m ℂ) (σ : ι → ℂ) (ℓ : ι → ℕ) : Prop :=
  ∀ j : ι, ∀ i ≤ ℓ j, iteratedDeriv i H (σ j) = iteratedDeriv i H_r (σ j)

/-- Equivalence characterization of `SatisfiesHermiteInterp`. -/
@[simp, grind =]
theorem satisfiesHermiteInterp_iff {p m ι : Type*} [Fintype p] [Fintype m]
    (H H_r : ℂ → Matrix p m ℂ) (σ : ι → ℂ) (ℓ : ι → ℕ) :
    SatisfiesHermiteInterp H H_r σ ℓ ↔
      ∀ j : ι, ∀ i ≤ ℓ j, iteratedDeriv i H (σ j) = iteratedDeriv i H_r (σ j) := by
  exact Iff.rfl

/-- **Shifted quadratic dynamic stiffness identity**: expanding around a complex frequency shift
`s₀` rewrites `(s - s₀)^2 • M + (s - s₀) • ((2 * s₀) • M + C) + (s₀^2 • M + s₀ • C + K)` as the
constant-coefficient dynamic stiffness `vibroDynStiff (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) s`. -/
theorem sotfDynStiff_eq_shifted {n : Type*} (M C K : Matrix n n ℂ) (s s₀ : ℂ) :
    (s - s₀) ^ 2 • M + (s - s₀) • ((2 * s₀) • M + C) + ((s₀ ^ 2) • M + s₀ • C + K) =
      vibroDynStiff (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) s := by
  rw [vibroDynStiff_def, ← quadPencil_def M C K s₀, ← quadPencil_eq_shifted M C K s s₀,
    quadPencil_def]

/-- **Shifted second-order transfer-function representation**: evaluating `sotfTransfer M C K F G`
at `s` coincides with evaluating the shifted realization `(M, (2 * s₀) • M + C, s₀^2 • M + s₀ • C
+ K, F, G)` at `s - s₀`. -/
theorem sotfTransfer_eq_shifted {n m p : Type*} [Fintype n] [DecidableEq n]
    (M C K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) (s s₀ : ℂ) :
    sotfTransfer M C K F G s =
      sotfTransfer M ((2 * s₀) • M + C) ((s₀ ^ 2) • M + s₀ • C + K) F G (s - s₀) := by
  have h := sotfDynStiff_eq_shifted M C K s s₀
  rw [vibroDynStiff_def] at h
  rw [sotfTransfer_eq_mul_inv_mul, sotfTransfer_eq_mul_inv_mul, h]

private lemma sotfTransfer_iteratedDeriv_eq_of_quadSISO {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M C K : Matrix n n ℂ} {f g : n → ℂ} {V W : Matrix n r ℂ} {s₀ : ℂ} {d : ℕ}
    (hK₀ : IsUnit (quadPencil M C K s₀))
    (hred₀ : IsUnit (Wᴴ * quadPencil M C K s₀ * V))
    (hscalar : iteratedDeriv d (quadSISOTransfer M C K f g) s₀ =
      iteratedDeriv d (quadSISORedTransfer M C K f g V W) s₀) :
    iteratedDeriv d
        (sotfTransfer M C K (Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g)) s₀ =
      iteratedDeriv d
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
          (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W) s₀ := by
  have hpen : vibroDynStiff (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) = quadPencil M C K :=
    funext fun s ↦ by rw [vibroDynStiff_def, quadPencil_def]
  have hH_eq : sotfTransfer M C K (Matrix.replicateCol (Fin 1) f)
      (Matrix.replicateRow (Fin 1) g) =
      structuredTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g) (quadPencil M C K)
        (fun _ ↦ Matrix.replicateCol (Fin 1) f) :=
    funext fun s ↦ by rw [sotfTransfer_def, vibroTransfer_def, hpen]
  have hHr_eq : vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
      (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W =
      structuredRedTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g) (quadPencil M C K)
        (fun _ ↦ Matrix.replicateCol (Fin 1) f) V W :=
    funext fun s ↦ by rw [vibroRedTransfer_eq_structuredRedTransfer, hpen]
  have hK_an := analyticAt_quadPencil M C K s₀
  have hK_inv := (analyticAt_inv_of_isUnit hK_an hK₀).2
  have hred_an : AnalyticAt ℂ (structuredRedStiff (quadPencil M C K) V W) s₀ := by
    have hfun : structuredRedStiff (quadPencil M C K) V W =
        fun s ↦ Wᴴ * quadPencil M C K s * V :=
      funext fun s ↦ structuredRedStiff_def (quadPencil M C K) V W s
    rw [hfun]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hK_an) analyticAt_const
  have hred_inv := (analyticAt_inv_of_isUnit hred_an (by rwa [structuredRedStiff_def])).2
  have hH_fun : structuredTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g) (quadPencil M C K)
      (fun _ ↦ Matrix.replicateCol (Fin 1) f) =
      fun s ↦ Matrix.replicateRow (Fin 1) g * (quadPencil M C K s)⁻¹ *
        Matrix.replicateCol (Fin 1) f :=
    funext fun s ↦ structuredTransfer_def _ _ _ s
  have hH_an : AnalyticAt ℂ
      (structuredTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g) (quadPencil M C K)
        (fun _ ↦ Matrix.replicateCol (Fin 1) f)) s₀ := by
    rw [hH_fun]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hK_inv) analyticAt_const
  have hHr_fun : structuredRedTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g) (quadPencil M C K)
      (fun _ ↦ Matrix.replicateCol (Fin 1) f) V W =
      fun s ↦ (Matrix.replicateRow (Fin 1) g * V) *
        (structuredRedStiff (quadPencil M C K) V W s)⁻¹ *
        (Wᴴ * Matrix.replicateCol (Fin 1) f) :=
    funext fun s ↦ structuredRedTransfer_def _ _ _ V W s
  have hHr_an : AnalyticAt ℂ
      (structuredRedTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g) (quadPencil M C K)
        (fun _ ↦ Matrix.replicateCol (Fin 1) f) V W) s₀ := by
    rw [hHr_fun]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hred_inv) analyticAt_const
  rw [hH_eq, hHr_eq]
  ext a b
  obtain rfl : a = 0 := Subsingleton.elim a 0
  obtain rfl : b = 0 := Subsingleton.elim b 0
  rw [iteratedDeriv_apply hH_an.contDiffAt 0 0, iteratedDeriv_apply hHr_an.contDiffAt 0 0]
  simpa only [← quadSISOTransfer_eq_structuredTransfer,
    ← quadSISORedTransfer_eq_structuredRedTransfer] using hscalar

/-- **Shifted one-sided second-order Arnoldi SISO moment matching**: if `1 ≤ q_ord`, the shifted
stiffness `Matrix.quadPencil M C K s₀` and its reduced counterpart
`Wᴴ * Matrix.quadPencil M C K s₀ * V` are units, and the `q_ord`-th shifted second-order Krylov
subspace lies in `LinearMap.range V.mulVecLin`, then `sotfTransfer` and `vibroRedTransfer` match
derivatives of all orders `< q_ord` at `s₀`. -/
theorem sotfTransfer_secondOrderKrylov_moment_match_shifted {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M C K : Matrix n n ℂ} {f : n → ℂ} (g : n → ℂ) {V W : Matrix n r ℂ} {s₀ : ℂ} {q_ord : ℕ}
    (hq_ord : 1 ≤ q_ord) (hK₀ : IsUnit (quadPencil M C K s₀))
    (hred₀ : IsUnit (Wᴴ * quadPencil M C K s₀ * V))
    (hR : secondOrderKrylovSubspace (-(quadPencil M C K s₀)⁻¹ * ((2 * s₀) • M + C))
        (-(quadPencil M C K s₀)⁻¹ * M) ((quadPencil M C K s₀)⁻¹ *ᵥ f) q_ord ≤
      LinearMap.range V.mulVecLin)
    {j : ℕ} (hj : j < q_ord) :
    iteratedDeriv j
        (sotfTransfer M C K (Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g)) s₀ =
      iteratedDeriv j
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
          (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W) s₀ :=
  sotfTransfer_iteratedDeriv_eq_of_quadSISO hK₀ hred₀
    (quadSISOTransfer_iteratedDeriv_eq_of_right g hq_ord hK₀ hred₀ hR j hj)

/-- **Shifted two-sided second-order Arnoldi SISO moment matching**: under both the right
`r_ord`-step (`1 ≤ r_ord`) and adjoint left `q_ord`-step (`1 ≤ q_ord`) shifted second-order Krylov
subspace conditions at `s₀`, `sotfTransfer` and `vibroRedTransfer` match derivatives of all orders
`< r_ord + q_ord` at `s₀`. -/
theorem sotfTransfer_secondOrderKrylov_two_sided_shifted {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M C K : Matrix n n ℂ} {f g : n → ℂ} {V W : Matrix n r ℂ} {s₀ : ℂ} {r_ord q_ord : ℕ}
    (hr_ord : 1 ≤ r_ord) (hq_ord : 1 ≤ q_ord) (hK₀ : IsUnit (quadPencil M C K s₀))
    (hred₀ : IsUnit (Wᴴ * quadPencil M C K s₀ * V))
    (hR : secondOrderKrylovSubspace (-(quadPencil M C K s₀)⁻¹ * ((2 * s₀) • M + C))
        (-(quadPencil M C K s₀)⁻¹ * M) ((quadPencil M C K s₀)⁻¹ *ᵥ f) r_ord ≤
      LinearMap.range V.mulVecLin)
    (hL : secondOrderKrylovSubspace (-((quadPencil M C K s₀)ᴴ)⁻¹ * ((2 * s₀) • M + C)ᴴ)
        (-((quadPencil M C K s₀)ᴴ)⁻¹ * Mᴴ) (((quadPencil M C K s₀)ᴴ)⁻¹ *ᵥ star g) q_ord ≤
      LinearMap.range W.mulVecLin)
    {d : ℕ} (hd : d < r_ord + q_ord) :
    iteratedDeriv d
        (sotfTransfer M C K (Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g)) s₀ =
      iteratedDeriv d
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
          (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W) s₀ :=
  sotfTransfer_iteratedDeriv_eq_of_quadSISO hK₀ hred₀
    (quadSISOTransfer_iteratedDeriv_eq_of_two_sided hr_ord hq_ord hK₀ hred₀ hR hL d hd)

/-- **Second-order Arnoldi SISO moment matching around `s₀ = 0`**: when `1 ≤ q_ord`, `K` and
`Wᴴ * K * V` are units, and `Matrix.secondOrderKrylovSubspace (-K⁻¹ * C) (-K⁻¹ * M) (K⁻¹ *ᵥ f)
q_ord` lies in `LinearMap.range V.mulVecLin`, `sotfTransfer` and `vibroRedTransfer` match their
first `q_ord` moments (`∀ j < q_ord`) at `0`. -/
theorem sotfTransfer_secondOrderKrylov_moment_match_zero {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M C K : Matrix n n ℂ} {f : n → ℂ} (g : n → ℂ) {V W : Matrix n r ℂ} {q_ord : ℕ}
    (hq_ord : 1 ≤ q_ord) (hK : IsUnit K) (hred : IsUnit (Wᴴ * K * V))
    (hR : secondOrderKrylovSubspace (-K⁻¹ * C) (-K⁻¹ * M) (K⁻¹ *ᵥ f) q_ord ≤
      LinearMap.range V.mulVecLin)
    {j : ℕ} (hj : j < q_ord) :
    iteratedDeriv j
        (sotfTransfer M C K (Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g)) 0 =
      iteratedDeriv j
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
          (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W) 0 := by
  refine sotfTransfer_secondOrderKrylov_moment_match_shifted g hq_ord
    (by simpa only [quadPencil_zero] using hK)
    (by simpa only [quadPencil_zero] using hred)
    (by simpa only [quadPencil_zero, mul_zero, zero_smul, zero_add] using hR) hj

/-- **Two-sided second-order Arnoldi SISO moment matching around `s₀ = 0`**: when both the right
`r_ord`-step Krylov subspace generated by `(-K⁻¹ * C, -K⁻¹ * M; K⁻¹ *ᵥ f)` lies in
`LinearMap.range V.mulVecLin` and the adjoint `q_ord`-step Krylov subspace generated by
`(-(Kᴴ)⁻¹ * Cᴴ, -(Kᴴ)⁻¹ * Mᴴ; (Kᴴ)⁻¹ *ᵥ star g)` lies in `LinearMap.range W.mulVecLin`,
`sotfTransfer` and `vibroRedTransfer` match moments of all orders `< r_ord + q_ord` at `0`. -/
theorem sotfTransfer_secondOrderKrylov_two_sided_zero {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M C K : Matrix n n ℂ} {f g : n → ℂ} {V W : Matrix n r ℂ} {r_ord q_ord : ℕ}
    (hr_ord : 1 ≤ r_ord) (hq_ord : 1 ≤ q_ord) (hK : IsUnit K) (hred : IsUnit (Wᴴ * K * V))
    (hR : secondOrderKrylovSubspace (-K⁻¹ * C) (-K⁻¹ * M) (K⁻¹ *ᵥ f) r_ord ≤
      LinearMap.range V.mulVecLin)
    (hL : secondOrderKrylovSubspace (-(Kᴴ)⁻¹ * Cᴴ) (-(Kᴴ)⁻¹ * Mᴴ) ((Kᴴ)⁻¹ *ᵥ star g) q_ord ≤
      LinearMap.range W.mulVecLin)
    {d : ℕ} (hd : d < r_ord + q_ord) :
    iteratedDeriv d
        (sotfTransfer M C K (Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g)) 0 =
      iteratedDeriv d
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
          (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W) 0 := by
  refine sotfTransfer_secondOrderKrylov_two_sided_shifted hr_ord hq_ord
    (by simpa only [quadPencil_zero] using hK)
    (by simpa only [quadPencil_zero] using hred)
    (by simpa only [quadPencil_zero, mul_zero, zero_smul, zero_add] using hR)
    (by simpa only [quadPencil_zero, mul_zero, zero_smul, zero_add] using hL) hd

/-- **One-sided multi-shift global Krylov basis moment matching**: combining right `q_ord j`-step
shifted second-order Krylov subspaces (`1 ≤ q_ord j`) across shifts `σ : ι → ℂ` into a single
global basis `V` yields multi-point Hermite interpolation of `sotfTransfer` up to order
`fun j ↦ q_ord j - 1`. -/
theorem sotfTransfer_satisfiesHermiteInterp_of_multiShift_krylov_right {n r ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M C K : Matrix n n ℂ} {f : n → ℂ} (g : n → ℂ) {V W : Matrix n r ℂ}
    {σ : ι → ℂ} {q_ord : ι → ℕ}
    (hq_ord : ∀ j, 1 ≤ q_ord j)
    (hK₀ : ∀ j, IsUnit (quadPencil M C K (σ j)))
    (hred₀ : ∀ j, IsUnit (Wᴴ * quadPencil M C K (σ j) * V))
    (hR : ∀ j, secondOrderKrylovSubspace
        (-(quadPencil M C K (σ j))⁻¹ * ((2 * σ j) • M + C))
        (-(quadPencil M C K (σ j))⁻¹ * M) ((quadPencil M C K (σ j))⁻¹ *ᵥ f) (q_ord j) ≤
      LinearMap.range V.mulVecLin) :
    SatisfiesHermiteInterp
      (sotfTransfer M C K (Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g))
      (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
        (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W)
      σ (fun j ↦ q_ord j - 1) := by
  rw [satisfiesHermiteInterp_iff]
  intro j i hi
  have hlt : i < q_ord j := by have := hq_ord j; omega
  exact sotfTransfer_secondOrderKrylov_moment_match_shifted g (hq_ord j) (hK₀ j) (hred₀ j)
    (hR j) hlt

/-- **Multi-shift global Krylov basis moment matching**: combining right `r_ord j`-step and
adjoint left `q_ord j`-step shifted second-order Krylov subspaces (`1 ≤ r_ord j`, `1 ≤ q_ord j`)
across shifts `σ : ι → ℂ` into global bases `(V, W)` achieves multi-point Hermite interpolation
`SatisfiesHermiteInterp` of `sotfTransfer` up to order `fun j ↦ r_ord j + q_ord j - 1`. -/
theorem sotfTransfer_satisfiesHermiteInterp_of_multiShift_krylov {n r ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M C K : Matrix n n ℂ} {f g : n → ℂ} {V W : Matrix n r ℂ}
    {σ : ι → ℂ} {r_ord q_ord : ι → ℕ}
    (hr_ord : ∀ j, 1 ≤ r_ord j) (hq_ord : ∀ j, 1 ≤ q_ord j)
    (hK₀ : ∀ j, IsUnit (quadPencil M C K (σ j)))
    (hred₀ : ∀ j, IsUnit (Wᴴ * quadPencil M C K (σ j) * V))
    (hR : ∀ j, secondOrderKrylovSubspace
        (-(quadPencil M C K (σ j))⁻¹ * ((2 * σ j) • M + C))
        (-(quadPencil M C K (σ j))⁻¹ * M) ((quadPencil M C K (σ j))⁻¹ *ᵥ f) (r_ord j) ≤
      LinearMap.range V.mulVecLin)
    (hL : ∀ j, secondOrderKrylovSubspace
        (-((quadPencil M C K (σ j))ᴴ)⁻¹ * ((2 * σ j) • M + C)ᴴ)
        (-((quadPencil M C K (σ j))ᴴ)⁻¹ * Mᴴ)
        (((quadPencil M C K (σ j))ᴴ)⁻¹ *ᵥ star g) (q_ord j) ≤
      LinearMap.range W.mulVecLin) :
    SatisfiesHermiteInterp
      (sotfTransfer M C K (Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g))
      (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
        (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) V W)
      σ (fun j ↦ r_ord j + q_ord j - 1) := by
  rw [satisfiesHermiteInterp_iff]
  intro j i hi
  have hlt : i < r_ord j + q_ord j := by have := hr_ord j; omega
  exact sotfTransfer_secondOrderKrylov_two_sided_shifted (hr_ord j) (hq_ord j) (hK₀ j) (hred₀ j)
    (hR j) (hL j) hlt

/-- **Concrete `Fin 2 → Fin 1` SISO second-order Arnoldi witness**: reducing the regular
two-degree-of-freedom second-order system `M = 1`, `C = diagonal ![1, 2]`, `K = diagonal ![1, 4]`
with `f = g = ![1, 1]` onto the `1`-dimensional second-order Krylov basis `V = ![1, 4⁻¹]` at
`s₀ = 0` matches the zeroth and first moments (`5 / 4` and `-9 / 8`) while failing at order
`2`. -/
theorem sotfTransfer_secondOrderKrylov_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 4]
    let f : Fin 2 → ℂ := ![1, 1]
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) f
    let G : Matrix (Fin 1) (Fin 2) ℂ := Matrix.replicateRow (Fin 1) f
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else (4 : ℂ)⁻¹
    IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) ∧
      IsUnit K ∧ IsUnit (Vᴴ * K * V) ∧
      secondOrderKrylovSubspace (-K⁻¹ * C) (-K⁻¹ * M) (K⁻¹ *ᵥ f) 1 ≤
        LinearMap.range V.mulVecLin ∧
      secondOrderKrylovSubspace (-(Kᴴ)⁻¹ * Cᴴ) (-(Kᴴ)⁻¹ * Mᴴ) ((Kᴴ)⁻¹ *ᵥ star f) 1 ≤
        LinearMap.range V.mulVecLin ∧
      SatisfiesHermiteInterp (sotfTransfer M C K F G)
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G V V)
        (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) ∧
      sotfTransfer M C K F G 0 0 0 = 5 / 4 ∧
      iteratedDeriv 1 (sotfTransfer M C K F G) 0 0 0 = -9 / 8 ∧
      iteratedDeriv 2 (sotfTransfer M C K F G) 0 ≠
        iteratedDeriv 2
          (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G V V) 0 := by
  intro M C K f F G V
  obtain ⟨hK₀_unit, hred₀_unit, hR1, hL1, hH0_val, _, hHd1_val, _, _, hneq2⟩ :=
    quadSISOTransfer_krylov_witness_fin_two
  have hK_unit : IsUnit K := by simpa only [quadPencil_zero] using hK₀_unit
  have hred_unit : IsUnit (Vᴴ * K * V) := by simpa only [quadPencil_zero] using hred₀_unit
  have hR : secondOrderKrylovSubspace (-K⁻¹ * C) (-K⁻¹ * M) (K⁻¹ *ᵥ f) 1 ≤
      LinearMap.range V.mulVecLin := by
    simpa only [quadPencil_zero, mul_zero, zero_smul, zero_add] using hR1
  have hL : secondOrderKrylovSubspace (-(Kᴴ)⁻¹ * Cᴴ) (-(Kᴴ)⁻¹ * Mᴴ) ((Kᴴ)⁻¹ *ᵥ star f) 1 ≤
      LinearMap.range V.mulVecLin := by
    simpa only [quadPencil_zero, mul_zero, zero_smul, zero_add] using hL1
  have hreg : IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) :=
    (isRegularVibroSystem_iff _ _ _).mpr ⟨0, by simpa only [vibroDynStiff_zero] using hK_unit⟩
  have hinterp : SatisfiesHermiteInterp (sotfTransfer M C K F G)
      (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G V V)
      (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) := by
    rw [satisfiesHermiteInterp_iff]
    intro _ d hd
    exact sotfTransfer_secondOrderKrylov_two_sided_zero le_rfl le_rfl hK_unit hred_unit hR hL
      (by omega)
  have hpen : vibroDynStiff (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) = quadPencil M C K :=
    funext fun s ↦ by rw [vibroDynStiff_def, quadPencil_def]
  have hH_eq : sotfTransfer M C K F G =
      structuredTransfer (fun _ ↦ G) (quadPencil M C K) (fun _ ↦ F) :=
    funext fun s ↦ by rw [sotfTransfer_def, vibroTransfer_def, hpen]
  have hHr_eq : vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G V V =
      structuredRedTransfer (fun _ ↦ G) (quadPencil M C K) (fun _ ↦ F) V V :=
    funext fun s ↦ by rw [vibroRedTransfer_eq_structuredRedTransfer, hpen]
  have hK_an := analyticAt_quadPencil M C K 0
  have hK_inv := (analyticAt_inv_of_isUnit hK_an hK₀_unit).2
  have hH_fun : structuredTransfer (fun _ ↦ G) (quadPencil M C K) (fun _ ↦ F) =
      fun s ↦ G * (quadPencil M C K s)⁻¹ * F :=
    funext fun s ↦ structuredTransfer_def _ _ _ s
  have hH_an : AnalyticAt ℂ (sotfTransfer M C K F G) 0 := by
    rw [hH_eq, hH_fun]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hK_inv) analyticAt_const
  have hred_an : AnalyticAt ℂ (structuredRedStiff (quadPencil M C K) V V) 0 := by
    have hfun : structuredRedStiff (quadPencil M C K) V V =
        fun s ↦ Vᴴ * quadPencil M C K s * V :=
      funext fun s ↦ structuredRedStiff_def (quadPencil M C K) V V s
    rw [hfun]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hK_an) analyticAt_const
  have hred_inv := (analyticAt_inv_of_isUnit hred_an (by rwa [structuredRedStiff_def])).2
  have hHr_fun : structuredRedTransfer (fun _ ↦ G) (quadPencil M C K) (fun _ ↦ F) V V =
      fun s ↦ (G * V) * (structuredRedStiff (quadPencil M C K) V V s)⁻¹ * (Vᴴ * F) :=
    funext fun s ↦ structuredRedTransfer_def _ _ _ V V s
  have hHr_an : AnalyticAt ℂ
      (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G V V) 0 := by
    rw [hHr_eq, hHr_fun]
    exact analyticAt_mul (analyticAt_mul analyticAt_const hred_inv) analyticAt_const
  have hval0 : sotfTransfer M C K F G 0 0 0 = 5 / 4 := by
    rw [hH_eq, ← quadSISOTransfer_eq_structuredTransfer]
    exact hH0_val
  have hval1 : iteratedDeriv 1 (sotfTransfer M C K F G) 0 0 0 = -9 / 8 := by
    rw [iteratedDeriv_apply hH_an.contDiffAt 0 0]
    have hfun00 : (fun s ↦ sotfTransfer M C K F G s 0 0) = quadSISOTransfer M C K f f :=
      funext fun s ↦ by rw [hH_eq, ← quadSISOTransfer_eq_structuredTransfer]
    rw [hfun00]
    exact hHd1_val
  have hneq2_mat : iteratedDeriv 2 (sotfTransfer M C K F G) 0 ≠
      iteratedDeriv 2
        (vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G V V) 0 := by
    intro heq
    apply hneq2
    have heq00 := congrArg (fun X ↦ X 0 0) heq
    rw [iteratedDeriv_apply hH_an.contDiffAt 0 0,
      iteratedDeriv_apply hHr_an.contDiffAt 0 0] at heq00
    have hfun00 : (fun s ↦ sotfTransfer M C K F G s 0 0) = quadSISOTransfer M C K f f :=
      funext fun s ↦ by rw [hH_eq, ← quadSISOTransfer_eq_structuredTransfer]
    have hred00 : (fun s ↦ vibroRedTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K)
        (fun _ ↦ F) G V V s 0 0) = quadSISORedTransfer M C K f f V V :=
      funext fun s ↦ by rw [hHr_eq, ← quadSISORedTransfer_eq_structuredRedTransfer]
    rwa [hfun00, hred00] at heq00
  exact ⟨hreg, hK_unit, hred_unit, hR, hL, hinterp, hval0, hval1, hneq2_mat⟩

end HermiteAndArnoldi

end Papers.arxiv_2201_06518
