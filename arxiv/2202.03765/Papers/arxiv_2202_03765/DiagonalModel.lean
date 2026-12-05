module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, "Towards modified
   bimetric theories within non-product spectral geometry", arXiv:2202.03765,
   https://arxiv.org/abs/2202.03765, DOI: https://doi.org/10.1088/1751-8121/ac9438. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphereRescaling
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix

/-!
# The Generic Diagonal Doubled-Geometry Model

Formalizes Section 2 ("The generic diagonal model") of `main.tex`
(Bochniak, 2022, lines 608–724): 4D Euclidean Dirac matrices and chirality gradings lifted via
`CliffordAlgebra.lift` (Eq. (2.1)), doubled Dirac operator $\mathcal{D}$ and Laplace square
$\mathcal{D}^2$ (Eqs. (2.2)–(2.5)), homogeneous symbol decomposition and formal parametrix
$\mathfrak{b}_0, \mathfrak{b}_1, \mathfrak{b}_2$ (Eqs. (2.6)–(2.12)) bridged to
`TauCeti.ClassicalSymbol.leftInverseTerms`, spectral action density and interaction potential
$\widehat{V}(g_1, g_2)$ (Eqs. (2.13)–(2.17)), and unconditional bimetric scaling, eigenvalue
permutation invariance, and sheet-exchange symmetry Eqs. (2.18)–(2.19).

## Main declarations
- Clifford & grading: `diracGamma`, `diracGamma5`, `diracGrading`, `euclideanNegQuadForm`,
  `diracCliffordRep`, `not_exists_hermitian_sq_eq_neg_one`, `diracGamma_anticomm`,
  `diracGrading_anticomm`, `diracGrading_sq`, `trace_diracGamma_mul_diracGamma`,
  `trace_diracGrading_mul_diracGamma`,
  `trace_diracGrading_mul_diracGamma_mul_diracGrading_mul_diracGamma`.
- Doubled Dirac: `sheetLift`, `cliffordLift`, `cliffordPartialTrace`, `sheetScaleMat`,
  `higgsMat`, `sheetCommutator`, `partialDir`, `doubledDirac`, `doubledDirac_sq`.
- Symbol & parametrix: `laplaceSymbolTwo`, `laplaceSymbolOne`, `laplaceSymbolZero`,
  `sheetQuadForm`, `parametrixB0`, `parametrixB1`, `parametrixB2`, `laplaceClassicalSymbol`,
  `laplaceClassicalSymbol_isElliptic`, `laplaceClassicalSymbol_leftInverseTerms_eq`,
  `cliffordPartialTrace_parametrixB2`, `trace_parametrixB2_interaction`.
- Spectral action & potential: `effectiveCutoffSq`, `effectiveCoupling`,
  `spectralActionDensity_eq`, `diagPotential`, `diagPotential_symm`, `diagBimetricPotential`,
  `diagPotential_eq_bimetricPotential`, `diagBimetricPotential_comp_perm`,
  `diagBimetricPotential_mul_prod_symm`, `diagBimetricPotential_eq_prod_mul_inv`,
  `diagModel_nonvacuous_witness`.

## Source correspondence
- Lines 617–623, Eq. (2.1): `diracGamma`, `diracGrading`, `diracCliffordRep`, trace identities.
- Lines 625–653, Eqs. (2.2)–(2.5): `sheetScaleMat`, `higgsMat`, `doubledDirac`, `doubledDirac_sq`.
- Lines 654–691, Eqs. (2.6)–(2.12): `laplaceSymbolTwo`, `parametrixB0`–`parametrixB2`,
  `laplaceClassicalSymbol`, `cliffordPartialTrace_parametrixB2`, `trace_parametrixB2_interaction`.
- Lines 692–724, Eqs. (2.13)–(2.19): `spectralActionDensity_eq`, `diagPotential`,
  `diagBimetricPotential`, `diagPotential_eq_bimetricPotential`, `diagBimetricPotential_comp_perm`,
  `diagBimetricPotential_mul_prod_symm`, `diagModel_nonvacuous_witness`.

## Formalization Notes
- **Line 623 (grading adjoint when $\kappa = -1$)**: the text writes $\gamma^* = \gamma$ together
  with $\gamma^2 = \kappa = \pm 1$. On a nontrivial complex inner product space, a Hermitian matrix
  ($\gamma^* = \gamma$) satisfies $\gamma^2 = \gamma^* \gamma \ge 0$ and cannot satisfy
  $\gamma^2 = -I_4$ (`not_exists_hermitian_sq_eq_neg_one`); $\gamma_1 = \gamma_5$ is Hermitian with
  $\gamma_1^2 = I_4$, whereas $\gamma_{-1} = i\gamma_5$ is skew-Hermitian
  ($\gamma_{-1}^* = -\gamma_{-1}$, hence normal and unitary) with $\gamma_{-1}^2 = -I_4$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2202_03765

/-! ### Section 1: Four-Dimensional Euclidean Clifford Generators and Chirality Grading -/

section CliffordSpinors

/-- Explicit $4 \times 4$ Euclidean Dirac matrices $\gamma^0, \gamma^1, \gamma^2, \gamma^3$. -/
def diracGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, Complex.I, 0; 0, 0, 0, Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- Standard 4D Hermitian chirality matrix $\gamma_5 = \mathrm{diag}(1, 1, -1, -1)$. -/
def diracGamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- Generalized grading matrix $\gamma_\kappa$ ($\kappa \in \{1, -1\}$): $\gamma_1 = \gamma_5$
(Hermitian) and $\gamma_{-1} = i\gamma_5$ (skew-Hermitian). -/
def diracGrading (κ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  if κ = 1 then diracGamma5 else Complex.I • diracGamma5

@[simp, grind =] theorem diracGrading_one : diracGrading 1 = diracGamma5 := by simp [diracGrading]
@[simp, grind =] theorem diracGrading_neg_one : diracGrading (-1) = Complex.I • diracGamma5 := by
  rw [diracGrading, ite_eq_right_iff.mpr]; norm_num

/-- Each Euclidean Dirac generator $\gamma^a$ is anti-Hermitian: $(\gamma^a)^* = -\gamma^a$. -/
theorem diracGamma_conjTranspose (a : Fin 4) : (diracGamma a)ᴴ = -diracGamma a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diracGamma]

/-- For $\kappa = 1$, $\gamma_1 = \gamma_5$ is Hermitian: $\gamma_1^* = \gamma_1$. -/
theorem diracGrading_one_conjTranspose : (diracGrading 1)ᴴ = diracGrading 1 := by
  rw [diracGrading_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma5]

/-- For $\kappa = -1$, $\gamma_{-1} = i\gamma_5$ is skew-Hermitian:
$\gamma_{-1}^* = -\gamma_{-1}$. -/
theorem diracGrading_neg_one_conjTranspose : (diracGrading (-1))ᴴ = -diracGrading (-1) := by
  rw [diracGrading_neg_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma5]

/-- No $4 \times 4$ complex matrix satisfies both $\gamma^* = \gamma$ and $\gamma^2 = -I_4$. -/
theorem not_exists_hermitian_sq_eq_neg_one :
    ¬ ∃ γ : Matrix (Fin 4) (Fin 4) ℂ, γᴴ = γ ∧ γ * γ = -1 := by
  rintro ⟨γ, hHerm, hSq⟩
  have hre := congrArg Complex.re
    (show (γᴴ * γ) 0 0 = (-1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 by rw [hHerm, hSq])
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.one_apply_eq,
    Fin.sum_univ_four, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.one_re] at hre
  nlinarith [mul_self_nonneg (γ 0 0).re, mul_self_nonneg (γ 0 0).im, mul_self_nonneg (γ 1 0).re,
    mul_self_nonneg (γ 1 0).im, mul_self_nonneg (γ 2 0).re, mul_self_nonneg (γ 2 0).im,
    mul_self_nonneg (γ 3 0).re, mul_self_nonneg (γ 3 0).im]
private lemma diracGamma_anticomm_0 (b : Fin 4) : diracGamma 0 * diracGamma b +
    diracGamma b * diracGamma 0 = if (0 : Fin 4) = b then (-2 : ℂ) • (1 : _) else 0 := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diracGamma] <;> norm_num
private lemma diracGamma_anticomm_1 (b : Fin 4) : diracGamma 1 * diracGamma b +
    diracGamma b * diracGamma 1 = if (1 : Fin 4) = b then (-2 : ℂ) • (1 : _) else 0 := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diracGamma] <;> norm_num
private lemma diracGamma_anticomm_2 (b : Fin 4) : diracGamma 2 * diracGamma b +
    diracGamma b * diracGamma 2 = if (2 : Fin 4) = b then (-2 : ℂ) • (1 : _) else 0 := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diracGamma] <;> norm_num
private lemma diracGamma_anticomm_3 (b : Fin 4) : diracGamma 3 * diracGamma b +
    diracGamma b * diracGamma 3 = if (3 : Fin 4) = b then (-2 : ℂ) • (1 : _) else 0 := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diracGamma] <;> norm_num

/-- Euclidean Clifford anticommutation relations $\{\gamma^a, \gamma^b\} = -2\delta^{ab} I_4$. -/
theorem diracGamma_anticomm (a b : Fin 4) :
    diracGamma a * diracGamma b + diracGamma b * diracGamma a =
      if a = b then (-2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0 := by
  fin_cases a; exacts [diracGamma_anticomm_0 b, diracGamma_anticomm_1 b,
    diracGamma_anticomm_2 b, diracGamma_anticomm_3 b]

/-- Square of each Euclidean Dirac matrix: $(\gamma^a)^2 = -I_4$. -/
theorem diracGamma_sq (a : Fin 4) : diracGamma a * diracGamma a = -1 := by
  have h := diracGamma_anticomm a a; simp only [↓reduceIte, ← two_smul ℂ] at h; ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at hij ⊢
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hij)
private lemma diracGamma5_anticomm (a : Fin 4) :
    diracGamma5 * diracGamma a + diracGamma a * diracGamma5 = 0 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [diracGamma, diracGamma5]

/-- The chirality grading $\gamma_\kappa$ anticommutes with every Clifford generator $\gamma^a$. -/
theorem diracGrading_anticomm (κ : ℝ) (a : Fin 4) :
    diracGrading κ * diracGamma a + diracGamma a * diracGrading κ = 0 := by
  rw [diracGrading]; split_ifs
  · exact diracGamma5_anticomm a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_add, diracGamma5_anticomm a, smul_zero]

/-- Square of the grading operator: $\gamma_\kappa^2 = \kappa I_4$ for $\kappa \in \{1, -1\}$. -/
theorem diracGrading_sq {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) :
    diracGrading κ * diracGrading κ = (κ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h5 : diracGamma5 * diracGamma5 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma5]
  rcases hκ with rfl | rfl
  · simp [diracGrading_one, h5]
  · rw [diracGrading_neg_one, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, h5]
    push_cast; rfl

/-- Negative-definite Euclidean quadratic form $Q(v) = -\sum_{j=0}^3 v_j^2$ on $\mathbb{R}^4$. -/
def euclideanNegQuadForm : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.ofPolar (fun v ↦ -∑ j : Fin 4, v j ^ 2)
    (fun a v ↦ by simp only [Pi.smul_apply, smul_eq_mul, sq, Fin.sum_univ_four]; ring)
    (fun x x' y ↦ by simp only [QuadraticMap.polar, Pi.add_apply, Fin.sum_univ_four]; ring)
    (fun a x y ↦ by
      simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring)

/-- $\mathbb{R}$-linear map sending $v \in \mathbb{R}^4$ to $\sum_{j=0}^3 v_j \gamma^j$. -/
def diracLinearMap : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun v := ∑ j : Fin 4, (v j : ℂ) • diracGamma j
  map_add' u v := by simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]; rfl

/-- Universal `CliffordAlgebra.lift` $\mathbb{R}$-algebra homomorphism from
$\mathrm{Cl}_{0,4}(\mathbb{R})$ to $M_4(\mathbb{C})$. -/
def diracCliffordRep : CliffordAlgebra euclideanNegQuadForm →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  CliffordAlgebra.lift euclideanNegQuadForm ⟨diracLinearMap, fun v ↦ by
    set S := (∑ j : Fin 4, (v j : ℂ) • diracGamma j) * (∑ k : Fin 4, (v k : ℂ) • diracGamma k)
    refine smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    calc (2 : ℂ) • S = S + S := two_smul ℂ S
      _ = ∑ j : Fin 4, ∑ k : Fin 4, (((v j : ℂ) • diracGamma j) * ((v k : ℂ) • diracGamma k) +
            ((v k : ℂ) • diracGamma k) * ((v j : ℂ) • diracGamma j)) := by
          simp only [S, Finset.sum_mul_sum, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
      _ = ∑ j : Fin 4, ∑ k : Fin 4, ((v j : ℂ) * (v k : ℂ)) •
            (diracGamma j * diracGamma k + diracGamma k * diracGamma j) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (v k : ℂ), smul_add]
      _ = _ := by
          simp only [diracGamma_anticomm, smul_ite, smul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ext i₁ i₂
          rw [show euclideanNegQuadForm v = -∑ j : Fin 4, v j ^ 2 by
            simp [euclideanNegQuadForm, QuadraticMap.ofPolar]]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Algebra.algebraMap_eq_smul_one, Complex.real_smul, Complex.ofReal_neg,
            Complex.ofReal_add, Complex.ofReal_pow, Fin.sum_univ_four, Fin.isValue]; ring⟩

/-- The lifted Clifford representation sends the $j$-th standard basis generator to $\gamma^j$. -/
@[simp, grind =] theorem diracCliffordRep_iota_single (j : Fin 4) :
    diracCliffordRep (CliffordAlgebra.ι euclideanNegQuadForm (Pi.single j 1)) = diracGamma j := by
  rw [diracCliffordRep, CliffordAlgebra.lift_ι_apply]
  change ∑ k : Fin 4, ((Pi.single (M := fun _ ↦ ℝ) j 1 k : ℝ) : ℂ) • diracGamma k = diracGamma j
  fin_cases j <;> simp

/-- Clifford trace of a quadratic product: $\mathrm{Tr}(\gamma^j \gamma^k) = -4\delta^{jk}$. -/
@[simp, grind =] theorem trace_diracGamma_mul_diracGamma (j k : Fin 4) :
    Matrix.trace (diracGamma j * diracGamma k) = if j = k then (-4 : ℂ) else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, diracGamma] <;> norm_num

/-- Clifford trace with one grading factor vanishes: $\mathrm{Tr}(\gamma_\kappa \gamma^a) = 0$. -/
@[simp, grind =] theorem trace_diracGrading_mul_diracGamma (κ : ℝ) (a : Fin 4) :
    Matrix.trace (diracGrading κ * diracGamma a) = 0 := by
  have h5 (b : Fin 4) : Matrix.trace (diracGamma5 * diracGamma b) = 0 := by
    fin_cases b <;>
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, diracGamma, diracGamma5]
  rw [diracGrading]; split_ifs
  · exact h5 a
  · rw [smul_mul_assoc, Matrix.trace_smul, h5 a, smul_zero]

/-- Clifford trace identity $\mathrm{Tr}(\gamma_\kappa \gamma^j \gamma_\kappa \gamma^k) =
4\kappa \delta^{jk}$ for $\kappa \in \{1, -1\}$. -/
theorem trace_diracGrading_mul_diracGamma_mul_diracGrading_mul_diracGamma
    {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (j k : Fin 4) :
    Matrix.trace (diracGrading κ * diracGamma j * diracGrading κ * diracGamma k) =
      if j = k then 4 * (κ : ℂ) else 0 := by
  rw [show diracGrading κ * diracGamma j * diracGrading κ * diracGamma k =
      -((κ : ℂ) • (diracGamma j * diracGamma k)) by
    rw [eq_neg_of_add_eq_zero_left (diracGrading_anticomm κ j), neg_mul, neg_mul,
      Matrix.mul_assoc (diracGamma j), diracGrading_sq hκ, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul], Matrix.trace_neg, Matrix.trace_smul, trace_diracGamma_mul_diracGamma]
  split_ifs <;> simp [smul_eq_mul]; ring

end CliffordSpinors

/-! ### Section 2: Doubled Dirac Operator and Laplace Square (Eqs. (2.2)–(2.5)) -/

section DoubledDirac

/-- Lift a $2 \times 2$ sheet matrix $M$ to $M \otimes I_4$ on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$. -/
def sheetLift (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then M p.1 q.1 else 0

/-- Lift a $4 \times 4$ Clifford matrix $\Gamma$ to $I_2 \otimes \Gamma$ on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$. -/
def cliffordLift (Γ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Γ p.2 q.2 else 0

@[simp, grind =] theorem sheetLift_one : sheetLift 1 = 1 := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases hi : i₁ = i₂ <;> by_cases hα : α₁ = α₂ <;>
    simp [sheetLift, Matrix.one_apply, Prod.ext_iff, hi, hα]

@[simp, grind =] theorem cliffordLift_one : cliffordLift 1 = 1 := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases hi : i₁ = i₂ <;> by_cases hα : α₁ = α₂ <;>
    simp [cliffordLift, Matrix.one_apply, Prod.ext_iff, hi, hα]

@[simp] theorem sheetLift_add (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    sheetLift (M₁ + M₂) = sheetLift M₁ + sheetLift M₂ := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : α₁ = α₂ <;> simp [sheetLift, h]

@[simp] theorem cliffordLift_add (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    cliffordLift (Γ₁ + Γ₂) = cliffordLift Γ₁ + cliffordLift Γ₂ := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : i₁ = i₂ <;> simp [cliffordLift, h]

@[simp] theorem sheetLift_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    sheetLift (c • M) = c • sheetLift M := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : α₁ = α₂ <;> simp [sheetLift, h]

@[simp] theorem cliffordLift_smul (c : ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    cliffordLift (c • Γ) = c • cliffordLift Γ := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : i₁ = i₂ <;> simp [cliffordLift, h]

@[simp] theorem sheetLift_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    sheetLift (M₁ * M₂) = sheetLift M₁ * sheetLift M₂ := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : α₁ = α₂
  · subst h; simp [sheetLift, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_ite_eq']
  · simp [sheetLift, Matrix.mul_apply, Fintype.sum_prod_type, h]

@[simp] theorem cliffordLift_mul (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    cliffordLift (Γ₁ * Γ₂) = cliffordLift Γ₁ * cliffordLift Γ₂ := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : i₁ = i₂
  · subst h; simp [cliffordLift, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [cliffordLift, Matrix.mul_apply, Fintype.sum_prod_type, h]

/-- Sheet operators $M \otimes I_4$ commute with Clifford operators $I_2 \otimes \Gamma$. -/
theorem sheetLift_comm_cliffordLift (M : Matrix (Fin 2) (Fin 2) ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    sheetLift M * cliffordLift Γ = cliffordLift Γ * sheetLift M := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩
  simp [sheetLift, cliffordLift, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]
private lemma tensor_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    (sheetLift M₁ * cliffordLift Γ₁) * (sheetLift M₂ * cliffordLift Γ₂) =
      sheetLift (M₁ * M₂) * cliffordLift (Γ₁ * Γ₂) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cliffordLift Γ₁), ← sheetLift_comm_cliffordLift M₂ Γ₁,
    Matrix.mul_assoc (sheetLift M₂), ← Matrix.mul_assoc, ← sheetLift_mul, ← cliffordLift_mul]

/-- Partial trace $\mathrm{Tr}_{\mathrm{Cl}}$ over spinor indices, returning a $2 \times 2$ matrix.
-/
def cliffordPartialTrace (X : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i₁ i₂ ↦ ∑ α : Fin 4, X (i₁, α) (i₂, α)

@[simp] theorem cliffordPartialTrace_add (X Y : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    cliffordPartialTrace (X + Y) = cliffordPartialTrace X + cliffordPartialTrace Y := by
  ext i₁ i₂; simp [cliffordPartialTrace, Finset.sum_add_distrib]

@[simp] theorem cliffordPartialTrace_sub (X Y : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    cliffordPartialTrace (X - Y) = cliffordPartialTrace X - cliffordPartialTrace Y := by
  ext i₁ i₂; simp [cliffordPartialTrace, Finset.sum_sub_distrib]

@[simp] theorem cliffordPartialTrace_smul (c : ℂ) (X : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    cliffordPartialTrace (c • X) = c • cliffordPartialTrace X := by
  ext i₁ i₂; simp [cliffordPartialTrace, Finset.mul_sum]

@[simp] theorem cliffordPartialTrace_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    cliffordPartialTrace (∑ i ∈ s, f i) = ∑ i ∈ s, cliffordPartialTrace (f i) := by
  ext i₁ i₂
  simp only [cliffordPartialTrace, Matrix.sum_apply, Matrix.of_apply]; exact Finset.sum_comm

@[simp] theorem cliffordPartialTrace_sheetLift_mul_cliffordLift (M : Matrix (Fin 2) (Fin 2) ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    cliffordPartialTrace (sheetLift M * cliffordLift Γ) = (Matrix.trace Γ) • M := by
  ext i₁ i₂; simp [cliffordPartialTrace, sheetLift, cliffordLift, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag, ← Finset.mul_sum, mul_comm]

/-- Sheet inverse-scale diagonal matrix $A_j = \mathrm{diag}(a_{1,j}^{-1}, a_{2,j}^{-1})$
(Eq. (2.4)). -/
def sheetScaleMat (a₁ a₂ : Fin 4 → ℝ) (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((a₁ j)⁻¹ : ℂ), 0; 0, ((a₂ j)⁻¹ : ℂ)]

/-- Off-diagonal finite Higgs matrix $F = \begin{pmatrix} 0 & \Phi \\ \Phi^* & 0 \end{pmatrix}$
(Eq. (2.4)). -/
def higgsMat (Φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, Φ; star Φ, 0]

/-- Commutator $[F, A_j] = F A_j - A_j F$ of the Higgs matrix and $A_j$. -/
def sheetCommutator (a₁ a₂ : Fin 4 → ℝ) (Φ : ℂ) (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  higgsMat Φ * sheetScaleMat a₁ a₂ j - sheetScaleMat a₁ a₂ j * higgsMat Φ

/-- Explicit off-diagonal entries of $[F, A_j]$. -/
theorem sheetCommutator_eq (a₁ a₂ : Fin 4 → ℝ) (Φ : ℂ) (j : Fin 4) :
    sheetCommutator a₁ a₂ Φ j = !![0, (((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) * Φ;
      -((((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) * star Φ), 0] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [sheetCommutator, higgsMat, sheetScaleMat] <;> ring

/-- Square of the Higgs matrix: $F^2 = \|\Phi\|^2 I_2$. -/
theorem higgsMat_sq (Φ : ℂ) :
    higgsMat Φ * higgsMat Φ = ((Complex.normSq Φ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [higgsMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, Complex.mul_conj]

/-- Partial derivative $\partial_j \psi(x) = D\psi(x)(e_j)$ along `EuclideanSpace.single j 1`. -/
def partialDir (j : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → (Fin 2 × Fin 4 → ℂ))
    (x : EuclideanSpace ℝ (Fin 4)) : Fin 2 × Fin 4 → ℂ :=
  fderiv ℝ ψ x (EuclideanSpace.single j 1)

/-- Doubled Dirac operator $\mathcal{D}\psi = \sum_{j=0}^3 A_j \gamma^j \partial_j \psi +
\gamma_\kappa F \psi$ on two-sheeted spinor fields (Eq. (2.3)). -/
def doubledDirac (a₁ a₂ : Fin 4 → ℝ) (κ : ℝ) (Φ : ℂ)
    (ψ : EuclideanSpace ℝ (Fin 4) → (Fin 2 × Fin 4 → ℂ))
    (x : EuclideanSpace ℝ (Fin 4)) : Fin 2 × Fin 4 → ℂ :=
  (∑ j : Fin 4, (sheetLift (sheetScaleMat a₁ a₂ j) * cliffordLift (diracGamma j)).mulVec
    (partialDir j ψ x)) + (cliffordLift (diracGrading κ) * sheetLift (higgsMat Φ)).mulVec (ψ x)
private noncomputable def mulVecRCLM (M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    (Fin 2 × Fin 4 → ℂ) →L[ℝ] (Fin 2 × Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := M.mulVec, map_add' := fun u v ↦ Matrix.mulVec_add M u v, map_smul' := fun c v ↦ by
         ext p; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] } :
      (Fin 2 × Fin 4 → ℂ) →ₗ[ℝ] (Fin 2 × Fin 4 → ℂ))
private lemma partialDir_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : Fin 4)
    {g : EuclideanSpace ℝ (Fin 4) → E} {x : EuclideanSpace ℝ (Fin 4)}
    (hg : DifferentiableAt ℝ g x) : fderiv ℝ (fun y ↦ L (g y)) x (EuclideanSpace.single j 1) =
      L (fderiv ℝ g x (EuclideanSpace.single j 1)) := by
  have hf := congrFun (congrArg DFunLike.coe (L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv)
    (EuclideanSpace.single j 1)
  change fderiv ℝ (L ∘ g) x (EuclideanSpace.single j 1) =
    L (fderiv ℝ g x (EuclideanSpace.single j 1)); rw [hf]; rfl
private lemma partialDir_mulVec (M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) (j : Fin 4)
    {g : EuclideanSpace ℝ (Fin 4) → (Fin 2 × Fin 4 → ℂ)} {x : EuclideanSpace ℝ (Fin 4)}
    (hg : DifferentiableAt ℝ g x) :
    partialDir j (fun y ↦ M.mulVec (g y)) x = M.mulVec (partialDir j g x) :=
  partialDir_comp_clm (mulVecRCLM M) j hg
private lemma differentiable_partialDir (k : Fin 4)
    {ψ : EuclideanSpace ℝ (Fin 4) → (Fin 2 × Fin 4 → ℂ)} (hψ : ContDiff ℝ 2 ψ) :
    Differentiable ℝ (partialDir k ψ) := by
  change Differentiable ℝ
    ((ContinuousLinearMap.apply ℝ (Fin 2 × Fin 4 → ℂ) (EuclideanSpace.single k 1)) ∘ fderiv ℝ ψ)
  exact (ContinuousLinearMap.apply ℝ (Fin 2 × Fin 4 → ℂ)
    (EuclideanSpace.single k 1)).differentiable.comp
    (hψ.fderiv_right (m := 1) le_rfl).differentiable_one
private lemma partialDir_comm {ψ : EuclideanSpace ℝ (Fin 4) → (Fin 2 × Fin 4 → ℂ)}
    (hψ : ContDiff ℝ 2 ψ) (j k : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialDir j (partialDir k ψ) x = partialDir k (partialDir j ψ) x := by
  have hdf := (hψ.fderiv_right (m := 1) le_rfl).differentiable_one x
  have hev (r s : Fin 4) : partialDir r (partialDir s ψ) x =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
    change fderiv ℝ (fun y ↦
      ContinuousLinearMap.apply ℝ (Fin 2 × Fin 4 → ℂ) (EuclideanSpace.single s 1)
        (fderiv ℝ ψ y)) x (EuclideanSpace.single r 1) = _
    exact partialDir_comp_clm
      (ContinuousLinearMap.apply ℝ (Fin 2 × Fin 4 → ℂ) (EuclideanSpace.single s 1)) r hdf
  rw [hev j k, hev k j]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

/-- **Laplace square of the doubled Dirac operator (Eq. (2.5))**: for any $C^2$ two-sheeted
spinor field $\psi$ and grading sign $\kappa \in \{1, -1\}$,
$$\mathcal{D}(\mathcal{D}\psi) = -\sum_{j=0}^3 A_j^2 \partial_j^2 \psi +
\sum_{j=0}^3 [F, A_j]\gamma_\kappa \gamma^j \partial_j \psi + \kappa F^2 \psi.$$ -/
theorem doubledDirac_sq (a₁ a₂ : Fin 4 → ℝ) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (Φ : ℂ)
    {ψ : EuclideanSpace ℝ (Fin 4) → (Fin 2 × Fin 4 → ℂ)} (hψ : ContDiff ℝ 2 ψ)
    (x : EuclideanSpace ℝ (Fin 4)) : doubledDirac a₁ a₂ κ Φ (doubledDirac a₁ a₂ κ Φ ψ) x =
      -(∑ j : Fin 4, (sheetLift (sheetScaleMat a₁ a₂ j ^ 2)).mulVec
          (partialDir j (partialDir j ψ) x)) +
        (∑ j : Fin 4, (sheetLift (sheetCommutator a₁ a₂ Φ j) *
          cliffordLift (diracGrading κ * diracGamma j)).mulVec (partialDir j ψ x)) +
        ((κ : ℂ) • sheetLift (higgsMat Φ ^ 2)).mulVec (ψ x) := by
  let Dmat (j : Fin 4) := sheetLift (sheetScaleMat a₁ a₂ j) * cliffordLift (diracGamma j)
  let Hmat := cliffordLift (diracGrading κ) * sheetLift (higgsMat Φ)
  have hH : Hmat = sheetLift (higgsMat Φ) * cliffordLift (diracGrading κ) :=
    (sheetLift_comm_cliffordLift (higgsMat Φ) (diracGrading κ)).symm
  have hpart (j : Fin 4) : partialDir j (doubledDirac a₁ a₂ κ Φ ψ) x =
      (∑ k : Fin 4, (Dmat k).mulVec (partialDir j (partialDir k ψ) x)) +
        Hmat.mulVec (partialDir j ψ x) := by
    have hdk (k : Fin 4) : DifferentiableAt ℝ (fun y ↦ (Dmat k).mulVec (partialDir k ψ y)) x :=
      (mulVecRCLM (Dmat k)).differentiableAt.comp x (differentiable_partialDir k hψ x)
    have hd2 : DifferentiableAt ℝ (fun y ↦ Hmat.mulVec (ψ y)) x :=
      (mulVecRCLM Hmat).differentiableAt.comp x (hψ.differentiable (by norm_num) x)
    change fderiv ℝ (fun y ↦ (∑ k ∈ Finset.univ, (Dmat k).mulVec (partialDir k ψ y)) +
      Hmat.mulVec (ψ y)) x (EuclideanSpace.single j 1) = _
    rw [fderiv_fun_add (DifferentiableAt.fun_sum fun k _ ↦ hdk k) hd2, add_apply,
      fderiv_fun_sum fun k _ ↦ hdk k, sum_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦
      partialDir_mulVec (Dmat k) j (differentiable_partialDir k hψ x))
      (partialDir_mulVec Hmat j (hψ.differentiable (by norm_num) x))
  have hkin_pair :
      (∑ j : Fin 4, ∑ k : Fin 4, (Dmat j * Dmat k).mulVec (partialDir j (partialDir k ψ) x)) =
        -(∑ j : Fin 4, (sheetLift (sheetScaleMat a₁ a₂ j ^ 2)).mulVec
          (partialDir j (partialDir j ψ) x)) := by
    have hdiag_scale (j k : Fin 4) : sheetScaleMat a₁ a₂ j * sheetScaleMat a₁ a₂ k =
        sheetScaleMat a₁ a₂ k * sheetScaleMat a₁ a₂ j := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [sheetScaleMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have hterm (j k : Fin 4) : (Dmat j * Dmat k).mulVec (partialDir j (partialDir k ψ) x) +
        (Dmat k * Dmat j).mulVec (partialDir k (partialDir j ψ) x) =
        if j = k then (-2 : ℂ) • (sheetLift (sheetScaleMat a₁ a₂ j ^ 2)).mulVec
          (partialDir j (partialDir j ψ) x) else 0 := by
      rw [partialDir_comm hψ k j x, ← Matrix.add_mulVec]
      have hmat : Dmat j * Dmat k + Dmat k * Dmat j =
          sheetLift (sheetScaleMat a₁ a₂ j * sheetScaleMat a₁ a₂ k) *
            cliffordLift (diracGamma j * diracGamma k + diracGamma k * diracGamma j) := by
        dsimp only [Dmat]; rw [tensor_mul, tensor_mul, hdiag_scale j k, ← Matrix.mul_add,
          ← cliffordLift_add]
      rw [hmat, diracGamma_anticomm]; split_ifs with hjk
      · subst hjk; rw [← sq, cliffordLift_smul, cliffordLift_one, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mulVec]
      · simp [show cliffordLift 0 = 0 by ext; simp [cliffordLift]]
    set S := ∑ j : Fin 4, ∑ k : Fin 4, (Dmat j * Dmat k).mulVec (partialDir j (partialDir k ψ) x)
    have h2S : (2 : ℂ) • S = (2 : ℂ) • -(∑ j : Fin 4,
        (sheetLift (sheetScaleMat a₁ a₂ j ^ 2)).mulVec (partialDir j (partialDir j ψ) x)) := by
      calc (2 : ℂ) • S = S + S := two_smul ℂ S
        _ = ∑ j : Fin 4, ∑ k : Fin 4, ((Dmat j * Dmat k).mulVec (partialDir j (partialDir k ψ) x) +
               (Dmat k * Dmat j).mulVec (partialDir k (partialDir j ψ) x)) := by
            simp only [S, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
        _ = _ := by
            simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum]
            rw [show (-2 : ℂ) = (2 : ℂ) * (-1 : ℂ) by norm_num, mul_smul, neg_one_smul]
    exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2S
  have hcross (j : Fin 4) : Dmat j * Hmat + Hmat * Dmat j =
      sheetLift (sheetCommutator a₁ a₂ Φ j) * cliffordLift (diracGrading κ * diracGamma j) := by
    have hneg : cliffordLift (-(diracGrading κ * diracGamma j)) =
        -cliffordLift (diracGrading κ * diracGamma j) := by
      ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : i₁ = i₂ <;> simp [cliffordLift, h]
    have hsub : sheetLift (higgsMat Φ * sheetScaleMat a₁ a₂ j -
          sheetScaleMat a₁ a₂ j * higgsMat Φ) = sheetLift (higgsMat Φ * sheetScaleMat a₁ a₂ j) -
          sheetLift (sheetScaleMat a₁ a₂ j * higgsMat Φ) := by
      ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩; by_cases h : α₁ = α₂ <;> simp [sheetLift, h]
    dsimp only [Dmat, sheetCommutator]
    rw [hH, tensor_mul, tensor_mul, eq_neg_of_add_eq_zero_right (diracGrading_anticomm κ j),
      hneg, Matrix.mul_neg, hsub, Matrix.sub_mul]; abel
  have hH2 : Hmat * Hmat = (κ : ℂ) • sheetLift (higgsMat Φ ^ 2) := by
    rw [hH, tensor_mul, diracGrading_sq hκ, cliffordLift_smul, cliffordLift_one, Matrix.mul_smul,
      Matrix.mul_one, ← sq]
  change (∑ j : Fin 4, (Dmat j).mulVec (partialDir j (doubledDirac a₁ a₂ κ Φ ψ) x)) +
    Hmat.mulVec ((∑ j : Fin 4, (Dmat j).mulVec (partialDir j ψ x)) + Hmat.mulVec (ψ x)) = _
  simp_rw [hpart, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  rw [Finset.sum_add_distrib, hkin_pair, hH2,
    add_assoc _ (∑ j : Fin 4, (Dmat j * Hmat).mulVec (partialDir j ψ x)),
    ← add_assoc (∑ j : Fin 4, (Dmat j * Hmat).mulVec (partialDir j ψ x)),
    show (∑ j : Fin 4, (Dmat j * Hmat).mulVec (partialDir j ψ x)) +
        (∑ j : Fin 4, (Hmat * Dmat j).mulVec (partialDir j ψ x)) =
      ∑ j : Fin 4, (sheetLift (sheetCommutator a₁ a₂ Φ j) *
        cliffordLift (diracGrading κ * diracGamma j)).mulVec (partialDir j ψ x) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Matrix.add_mulVec, hcross j]]; abel

end DoubledDirac

/-! ### Section 3: Homogeneous Symbols and Formal Parametrix (Eqs. (2.6)–(2.12)) -/

section SymbolParametrix

/-- Order-2 principal symbol $\mathfrak{a}_2(\xi) = \sum_{j=0}^3 A_j^2 \xi_j^2$ (Eq. (2.6)). -/
def laplaceSymbolTwo (a₁ a₂ : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  ∑ j : Fin 4, ((ξ j : ℂ) ^ 2) • sheetLift (sheetScaleMat a₁ a₂ j ^ 2)

/-- Order-1 subprincipal symbol $\mathfrak{a}_1(\xi) = i \sum_{j=0}^3 [F, A_j] \gamma_\kappa
\gamma^j \xi_j$ (Eq. (2.6)). -/
def laplaceSymbolOne (a₁ a₂ : Fin 4 → ℝ) (κ : ℝ) (Φ : ℂ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  Complex.I • ∑ j : Fin 4, (ξ j : ℂ) •
    (sheetLift (sheetCommutator a₁ a₂ Φ j) * cliffordLift (diracGrading κ * diracGamma j))

/-- Order-0 symbol $\mathfrak{a}_0(\xi) = \kappa F^2$ (Eq. (2.6)). -/
def laplaceSymbolZero (κ : ℝ) (Φ : ℂ) (_ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  (κ : ℂ) • sheetLift (higgsMat Φ ^ 2)

/-- Single-sheet quadratic symbol $\sum_{j=0}^3 a_j^{-2} \xi_j^2$. -/
def sheetQuadForm (a : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ j : Fin 4, (a j)⁻¹ ^ 2 * ξ j ^ 2

/-- Strict positivity of `sheetQuadForm a ξ` when `∀ j, a j ≠ 0` and `ξ ≠ 0`. -/
theorem sheetQuadForm_pos {a : Fin 4 → ℝ} (ha : ∀ j, a j ≠ 0)
    {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ξ ≠ 0) : 0 < sheetQuadForm a ξ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 4, ξ j ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ (by ext j; exact hall j)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨j₀, Finset.mem_univ j₀,
      mul_pos (sq_pos_of_ne_zero (inv_ne_zero (ha j₀))) (sq_pos_of_ne_zero hj₀)⟩

/-- $2 \times 2$ sheet matrix of $\mathfrak{b}_0(\xi)$ (Eqs. (2.9), (2.11)). -/
def parametrixB0Sheet (a₁ a₂ : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![((sheetQuadForm a₁ ξ : ℂ)⁻¹), 0; 0, ((sheetQuadForm a₂ ξ : ℂ)⁻¹)]

/-- Leading parametrix symbol $\mathfrak{b}_0(\xi) = \mathfrak{a}_2(\xi)^{-1}$ (Eq. (2.9)). -/
def parametrixB0 (a₁ a₂ : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  sheetLift (parametrixB0Sheet a₁ a₂ ξ)

/-- Order-$(-3)$ parametrix symbol $\mathfrak{b}_1(\xi) = -\mathfrak{b}_0 \mathfrak{a}_1
\mathfrak{b}_0$. -/
def parametrixB1 (a₁ a₂ : Fin 4 → ℝ) (κ : ℝ) (Φ : ℂ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  -(parametrixB0 a₁ a₂ ξ * laplaceSymbolOne a₁ a₂ κ Φ ξ * parametrixB0 a₁ a₂ ξ)

/-- Order-$(-4)$ parametrix symbol $\mathfrak{b}_2(\xi) = \mathfrak{b}_0 \mathfrak{a}_1
\mathfrak{b}_0 \mathfrak{a}_1 \mathfrak{b}_0 - \mathfrak{b}_0 \mathfrak{a}_0 \mathfrak{b}_0$
(Eq. (2.9)). -/
def parametrixB2 (a₁ a₂ : Fin 4 → ℝ) (κ : ℝ) (Φ : ℂ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  parametrixB0 a₁ a₂ ξ * laplaceSymbolOne a₁ a₂ κ Φ ξ * parametrixB0 a₁ a₂ ξ *
    laplaceSymbolOne a₁ a₂ κ Φ ξ * parametrixB0 a₁ a₂ ξ -
    parametrixB0 a₁ a₂ ξ * laplaceSymbolZero κ Φ ξ * parametrixB0 a₁ a₂ ξ
private lemma laplaceSymbolTwo_eq_sheetLift (a₁ a₂ : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    laplaceSymbolTwo a₁ a₂ ξ =
      sheetLift !![(sheetQuadForm a₁ ξ : ℂ), 0; 0, (sheetQuadForm a₂ ξ : ℂ)] := by
  ext ⟨i₁, α₁⟩ ⟨i₂, α₂⟩
  simp only [laplaceSymbolTwo, sheetLift, sheetScaleMat, sheetQuadForm, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, sq]
  by_cases hα : α₁ = α₂
  · subst hα; fin_cases i₁ <;> fin_cases i₂ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [hα]

/-- Left inverse identity $\mathfrak{b}_0(\xi)\mathfrak{a}_2(\xi) = I$ at $\xi \ne 0$. -/
theorem parametrixB0_mul_laplaceSymbolTwo {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, a₁ j ≠ 0) (ha₂ : ∀ j, a₂ j ≠ 0) {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ξ ≠ 0) :
    parametrixB0 a₁ a₂ ξ * laplaceSymbolTwo a₁ a₂ ξ = 1 := by
  rw [parametrixB0, laplaceSymbolTwo_eq_sheetLift, ← sheetLift_mul, ← sheetLift_one]
  congr 1; ext i k; fin_cases i <;> fin_cases k <;> simp [parametrixB0Sheet, Matrix.mul_apply,
    Fin.sum_univ_two, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sheetQuadForm_pos ha₁ hξ).ne'),
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sheetQuadForm_pos ha₂ hξ).ne')]

/-- Right inverse identity $\mathfrak{a}_2(\xi)\mathfrak{b}_0(\xi) = I$ at $\xi \ne 0$. -/
theorem laplaceSymbolTwo_mul_parametrixB0 {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, a₁ j ≠ 0) (ha₂ : ∀ j, a₂ j ≠ 0) {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ξ ≠ 0) :
    laplaceSymbolTwo a₁ a₂ ξ * parametrixB0 a₁ a₂ ξ = 1 := by
  rw [parametrixB0, laplaceSymbolTwo_eq_sheetLift, ← sheetLift_mul, ← sheetLift_one]
  congr 1; ext i k; fin_cases i <;> fin_cases k <;> simp [parametrixB0Sheet, Matrix.mul_apply,
    Fin.sum_univ_two, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sheetQuadForm_pos ha₁ hξ).ne'),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sheetQuadForm_pos ha₂ hξ).ne')]

/-- Formal parametrix cancellation at order $-1$:
$\mathfrak{b}_1 \mathfrak{a}_2 + \mathfrak{b}_0 \mathfrak{a}_1 = 0$. -/
theorem parametrix_order_one_eq_zero {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, a₁ j ≠ 0) (ha₂ : ∀ j, a₂ j ≠ 0) (κ : ℝ) (Φ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ξ ≠ 0) :
    parametrixB1 a₁ a₂ κ Φ ξ * laplaceSymbolTwo a₁ a₂ ξ +
      parametrixB0 a₁ a₂ ξ * laplaceSymbolOne a₁ a₂ κ Φ ξ = 0 := by
  rw [parametrixB1, neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    parametrixB0_mul_laplaceSymbolTwo ha₁ ha₂ hξ, Matrix.mul_one, neg_add_cancel]

/-- Formal parametrix cancellation at order $-2$:
$\mathfrak{b}_2 \mathfrak{a}_2 + \mathfrak{b}_1 \mathfrak{a}_1 + \mathfrak{b}_0 \mathfrak{a}_0 = 0$.
-/
theorem parametrix_order_zero_eq_zero {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, a₁ j ≠ 0) (ha₂ : ∀ j, a₂ j ≠ 0) (κ : ℝ) (Φ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ξ ≠ 0) :
    parametrixB2 a₁ a₂ κ Φ ξ * laplaceSymbolTwo a₁ a₂ ξ +
      parametrixB1 a₁ a₂ κ Φ ξ * laplaceSymbolOne a₁ a₂ κ Φ ξ +
      parametrixB0 a₁ a₂ ξ * laplaceSymbolZero κ Φ ξ = 0 := by
  dsimp only [parametrixB2, parametrixB1]
  rw [sub_mul, Matrix.mul_assoc _ (parametrixB0 a₁ a₂ ξ) (laplaceSymbolTwo a₁ a₂ ξ),
    Matrix.mul_assoc _ (parametrixB0 a₁ a₂ ξ) (laplaceSymbolTwo a₁ a₂ ξ),
    parametrixB0_mul_laplaceSymbolTwo ha₁ ha₂ hξ, Matrix.mul_one, Matrix.mul_one, neg_mul]; abel

/-- View a $(2 \times 4) \times (2 \times 4)$ complex matrix as a continuous $\mathbb{C}$-linear
endomorphism of two-sheeted spinor fibers `Fin 2 × Fin 4 → ℂ`. -/
def matToCLM (M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    (Fin 2 × Fin 4 → ℂ) →L[ℂ] (Fin 2 × Fin 4 → ℂ) :=
  M.mulVecLin.toContinuousLinearMap
private lemma matToCLM_real_smul (c : ℝ) (M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    matToCLM (c • M) = c • matToCLM M := by ext v p; simp [matToCLM, Complex.real_smul]
private lemma matToCLM_mul (M₁ M₂ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    matToCLM (M₁ * M₂) = matToCLM M₁ ∘L matToCLM M₂ := by
  ext v p; simp [matToCLM, Matrix.mulVec_mulVec]
private lemma matToCLM_one :
    matToCLM (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) = ContinuousLinearMap.id ℂ _ := by
  ext v p; simp [matToCLM]

/-- Build a position-independent `TauCeti.HomogeneousSymbol` on `TauCeti.CoordinateSpace 4`. -/
def constSpaceHomogeneousSymbol (m : ℝ)
    (M : TauCeti.CoordinateSpace 4 → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (hM_cd : ContDiff ℝ ∞ fun ξ : TauCeti.CoordinateSpace 4 ↦ matToCLM (M ξ))
    (hM_hom : ∀ (ξ : TauCeti.CoordinateSpace 4) (t : ℝ), 0 < t → M (t • ξ) = (t ^ m) • M ξ) :
    TauCeti.HomogeneousSymbol (TauCeti.CoordinateSpace 4) (TauCeti.CoordinateSpace 4)
      (Fin 2 × Fin 4 → ℂ) (Fin 2 × Fin 4 → ℂ) m :=
  TauCeti.HomogeneousSymbol.mk' (fun p ↦ matToCLM (M p.2)) (hM_cd.comp contDiff_snd).contDiffOn
    fun _ ξ _ t ht ↦ by rw [hM_hom ξ t ht, matToCLM_real_smul]

/-- Homogeneous symbol of degree `2` on `TauCeti.CoordinateSpace 4` representing
$\mathfrak{a}_2(\xi)$. -/
def laplaceHomogeneousSymbol₂ (a₁ a₂ : Fin 4 → ℝ) :
    TauCeti.HomogeneousSymbol (TauCeti.CoordinateSpace 4) (TauCeti.CoordinateSpace 4)
      (Fin 2 × Fin 4 → ℂ) (Fin 2 × Fin 4 → ℂ) 2 :=
  constSpaceHomogeneousSymbol 2 (laplaceSymbolTwo a₁ a₂) (by
      convert ContDiff.sum fun j (_ : j ∈ Finset.univ) ↦
        (((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j).contDiff).pow 2).smul
          (contDiff_const (c := matToCLM (sheetLift (sheetScaleMat a₁ a₂ j ^ 2)))))
      ext ξ; simp [laplaceSymbolTwo, matToCLM]) (fun ξ t _ ↦ by
      ext r s; simp only [laplaceSymbolTwo, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        mul_pow, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, Real.rpow_two,
        Complex.real_smul, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Homogeneous symbol of degree `1` on `TauCeti.CoordinateSpace 4` representing
$\mathfrak{a}_1(\xi)$. -/
def laplaceHomogeneousSymbol₁ (a₁ a₂ : Fin 4 → ℝ) (κ : ℝ) (Φ : ℂ) :
    TauCeti.HomogeneousSymbol (TauCeti.CoordinateSpace 4) (TauCeti.CoordinateSpace 4)
      (Fin 2 × Fin 4 → ℂ) (Fin 2 × Fin 4 → ℂ) 1 :=
  constSpaceHomogeneousSymbol 1 (laplaceSymbolOne a₁ a₂ κ Φ) (by
      convert (contDiff_const (c := Complex.I)).smul (ContDiff.sum fun j (_ : j ∈ Finset.univ) ↦
        (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j).contDiff).smul
          (contDiff_const (c := matToCLM (sheetLift (sheetCommutator a₁ a₂ Φ j) *
            cliffordLift (diracGrading κ * diracGamma j)))))
      ext ξ; simp [laplaceSymbolOne, matToCLM]) (fun ξ t _ ↦ by
      ext r s; simp only [laplaceSymbolOne, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum, Real.rpow_one, Complex.real_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Homogeneous symbol of degree `0` on `TauCeti.CoordinateSpace 4` representing
$\mathfrak{a}_0(\xi)$. -/
def laplaceHomogeneousSymbol₀ (κ : ℝ) (Φ : ℂ) :
    TauCeti.HomogeneousSymbol (TauCeti.CoordinateSpace 4) (TauCeti.CoordinateSpace 4)
      (Fin 2 × Fin 4 → ℂ) (Fin 2 × Fin 4 → ℂ) 0 :=
  constSpaceHomogeneousSymbol 0 (laplaceSymbolZero κ Φ)
    (contDiff_const : ContDiff ℝ ∞ fun _ : TauCeti.CoordinateSpace 4 ↦
      matToCLM ((κ : ℂ) • sheetLift (higgsMat Φ ^ 2))) (fun _ _ _ ↦ by simp [laplaceSymbolZero])

/-- Classical pseudodifferential symbol of order `2` in `TauCeti.ClassicalSymbol` for
$\mathcal{D}^2$. -/
def laplaceClassicalSymbol (a₁ a₂ : Fin 4 → ℝ) (κ : ℝ) (Φ : ℂ) :
    TauCeti.ClassicalSymbol 4 (Fin 2 × Fin 4 → ℂ) (Fin 2 × Fin 4 → ℂ) 2 :=
  TauCeti.ClassicalSymbol.ofHomogeneous default (laplaceHomogeneousSymbol₂ a₁ a₂) +
    TauCeti.ClassicalSymbol.inclusion 1 (by norm_num)
      (TauCeti.ClassicalSymbol.ofHomogeneous default (laplaceHomogeneousSymbol₁ a₁ a₂ κ Φ)) +
    TauCeti.ClassicalSymbol.inclusion 2 (by norm_num)
      (TauCeti.ClassicalSymbol.ofHomogeneous default (laplaceHomogeneousSymbol₀ κ Φ))
private lemma laplaceClassicalSymbol_term_coeff (a₁ a₂ : Fin 4 → ℝ) (κ : ℝ) (Φ : ℂ)
    (j : ℕ) (x ξ : TauCeti.CoordinateSpace 4) :
    ((laplaceClassicalSymbol a₁ a₂ κ Φ).term j).coefficient (x, ξ) = match j with
      | 0 => if ξ = 0 then 0 else matToCLM (laplaceSymbolTwo a₁ a₂ ξ)
      | 1 => if ξ = 0 then 0 else matToCLM (laplaceSymbolOne a₁ a₂ κ Φ ξ)
      | 2 => if ξ = 0 then 0 else matToCLM (laplaceSymbolZero κ Φ ξ) | _ => 0 := by
  have h0 {m : ℝ} (s : TauCeti.HomogeneousSymbol (TauCeti.CoordinateSpace 4)
      (TauCeti.CoordinateSpace 4) (Fin 2 × Fin 4 → ℂ) (Fin 2 × Fin 4 → ℂ) m) :
      ((TauCeti.ClassicalSymbol.ofHomogeneous default s).term 0).coefficient (x, ξ) =
        s.coefficient (x, ξ) := by
    rw [← TauCeti.ClassicalSymbol.coefficient_principal,
      TauCeti.ClassicalSymbol.principal_ofHomogeneous]
  have hcs {m : ℝ} (M : TauCeti.CoordinateSpace 4 → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
      (hcd : ContDiff ℝ ∞ fun η : TauCeti.CoordinateSpace 4 ↦ matToCLM (M η))
      (hhom : ∀ (η : TauCeti.CoordinateSpace 4) (t : ℝ), 0 < t → M (t • η) = (t ^ m) • M η) :
      (constSpaceHomogeneousSymbol m M hcd hhom).coefficient (x, ξ) =
        if ξ = 0 then 0 else matToCLM (M ξ) := by
    by_cases hξ : ξ = 0 <;> simp [constSpaceHomogeneousSymbol, hξ]
  rcases j with _ | _ | _ | j
  · simp only [laplaceClassicalSymbol, TauCeti.ClassicalSymbol.term_add,
      TauCeti.ClassicalSymbol.term_inclusion, dite_eq_right (by omega : ¬ (1 ≤ 0)),
      dite_eq_right (by omega : ¬ (2 ≤ 0)), add_zero, h0]; exact hcs _ _ _
  · simp only [laplaceClassicalSymbol, TauCeti.ClassicalSymbol.term_add,
      TauCeti.ClassicalSymbol.term_ofHomogeneous_succ, TauCeti.ClassicalSymbol.term_inclusion,
      dite_eq_left (le_refl 1), dite_eq_right (by omega : ¬ (2 ≤ 1)),
      TauCeti.HomogeneousSymbol.coefficient_castDegree, zero_add, add_zero, h0]; exact hcs _ _ _
  · simp only [laplaceClassicalSymbol, TauCeti.ClassicalSymbol.term_add,
      TauCeti.ClassicalSymbol.term_ofHomogeneous_succ, TauCeti.ClassicalSymbol.term_inclusion,
      (by omega : 1 ≤ 2), le_refl, ↓reduceDIte, TauCeti.HomogeneousSymbol.coefficient_add,
      Pi.add_apply, TauCeti.HomogeneousSymbol.coefficient_zero, Pi.zero_apply,
      TauCeti.HomogeneousSymbol.coefficient_castDegree, zero_add, h0]; exact hcs _ _ _
  · simp only [laplaceClassicalSymbol, TauCeti.ClassicalSymbol.term_add,
      TauCeti.ClassicalSymbol.term_ofHomogeneous_succ, TauCeti.ClassicalSymbol.term_inclusion]
    split_ifs <;> simp only [TauCeti.HomogeneousSymbol.coefficient_add, Pi.add_apply,
      TauCeti.HomogeneousSymbol.coefficient_zero, Pi.zero_apply,
      TauCeti.HomogeneousSymbol.coefficient_castDegree, zero_add, add_zero]
    · rw [show j + 1 + 1 + 1 - 1 = (j + 1) + 1 by omega,
        show j + 1 + 1 + 1 - 2 = j + 1 by omega]; simp
    · rw [show j + 1 + 1 + 1 - 1 = (j + 1) + 1 by omega]; simp
    · rw [show j + 1 + 1 + 1 - 2 = j + 1 by omega]; simp

/-- Ellipticity of `laplaceClassicalSymbol a₁ a₂ κ Φ` when all scale factors are nonzero. -/
theorem laplaceClassicalSymbol_isElliptic {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, a₁ j ≠ 0) (ha₂ : ∀ j, a₂ j ≠ 0) (κ : ℝ) (Φ : ℂ) :
    (laplaceClassicalSymbol a₁ a₂ κ Φ).principal.IsElliptic := by
  rw [TauCeti.HomogeneousSymbol.isElliptic_iff_bijective]; intro x ξ hξ
  have hprinc : (laplaceClassicalSymbol a₁ a₂ κ Φ).principal.coefficient (x, ξ) =
      matToCLM (laplaceSymbolTwo a₁ a₂ ξ) := by
    simpa [TauCeti.ClassicalSymbol.term_zero, hξ] using
      laplaceClassicalSymbol_term_coeff a₁ a₂ κ Φ 0 x ξ
  rw [hprinc, Function.bijective_iff_has_inverse]
  refine ⟨matToCLM (parametrixB0 a₁ a₂ ξ), fun v ↦ ?_, fun v ↦ ?_⟩
  · change (matToCLM (parametrixB0 a₁ a₂ ξ) ∘L matToCLM (laplaceSymbolTwo a₁ a₂ ξ)) v = v
    rw [← matToCLM_mul, parametrixB0_mul_laplaceSymbolTwo ha₁ ha₂ hξ, matToCLM_one]; rfl
  · change (matToCLM (laplaceSymbolTwo a₁ a₂ ξ) ∘L matToCLM (parametrixB0 a₁ a₂ ξ)) v = v
    rw [← matToCLM_mul, laplaceSymbolTwo_mul_parametrixB0 ha₁ ha₂ hξ, matToCLM_one]; rfl

/-- `TauCeti.ClassicalSymbol.leftInverseTerms` of `laplaceClassicalSymbol` recovers
$\mathfrak{b}_0(\xi), \mathfrak{b}_1(\xi), \mathfrak{b}_2(\xi)$ at orders $0, 1, 2$. -/
theorem laplaceClassicalSymbol_leftInverseTerms_eq {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, a₁ j ≠ 0) (ha₂ : ∀ j, a₂ j ≠ 0) (κ : ℝ) (Φ : ℂ)
    (x ξ : TauCeti.CoordinateSpace 4) (hξ : ξ ≠ 0) :
    let hEll := laplaceClassicalSymbol_isElliptic ha₁ ha₂ κ Φ
    ((laplaceClassicalSymbol a₁ a₂ κ Φ).leftInverseTerms hEll 0).coefficient (x, ξ) =
        matToCLM (parametrixB0 a₁ a₂ ξ) ∧
      ((laplaceClassicalSymbol a₁ a₂ κ Φ).leftInverseTerms hEll 1).coefficient (x, ξ) =
        matToCLM (parametrixB1 a₁ a₂ κ Φ ξ) ∧
      ((laplaceClassicalSymbol a₁ a₂ κ Φ).leftInverseTerms hEll 2).coefficient (x, ξ) =
        matToCLM (parametrixB2 a₁ a₂ κ Φ ξ) := by
  intro hEll
  have ht0 : ((laplaceClassicalSymbol a₁ a₂ κ Φ).term 0).coefficient (x, ξ) =
      matToCLM (laplaceSymbolTwo a₁ a₂ ξ) := by
    simpa [hξ] using laplaceClassicalSymbol_term_coeff a₁ a₂ κ Φ 0 x ξ
  have ht1 : ((laplaceClassicalSymbol a₁ a₂ κ Φ).term 1).coefficient (x, ξ) =
      matToCLM (laplaceSymbolOne a₁ a₂ κ Φ ξ) := by
    simpa [hξ] using laplaceClassicalSymbol_term_coeff a₁ a₂ κ Φ 1 x ξ
  have ht2 : ((laplaceClassicalSymbol a₁ a₂ κ Φ).term 2).coefficient (x, ξ) =
      matToCLM (laplaceSymbolZero κ Φ ξ) := by
    simpa [hξ] using laplaceClassicalSymbol_term_coeff a₁ a₂ κ Φ 2 x ξ
  have hprinc_inv : ((laplaceClassicalSymbol a₁ a₂ κ Φ).principal.coefficient (x, ξ)).inverse =
      matToCLM (parametrixB0 a₁ a₂ ξ) := by
    have hinv := TauCeti.HomogeneousSymbol.isElliptic_iff.1 hEll x ξ hξ
    have hprinc : (laplaceClassicalSymbol a₁ a₂ κ Φ).principal.coefficient (x, ξ) =
        matToCLM (laplaceSymbolTwo a₁ a₂ ξ) := by
      simpa [TauCeti.ClassicalSymbol.term_zero] using ht0
    calc ((laplaceClassicalSymbol a₁ a₂ κ Φ).principal.coefficient (x, ξ)).inverse
        = ((laplaceClassicalSymbol a₁ a₂ κ Φ).principal.coefficient (x, ξ)).inverse ∘L
            (matToCLM (laplaceSymbolTwo a₁ a₂ ξ) ∘L matToCLM (parametrixB0 a₁ a₂ ξ)) := by
          rw [← matToCLM_mul, laplaceSymbolTwo_mul_parametrixB0 ha₁ ha₂ hξ, matToCLM_one,
            ContinuousLinearMap.comp_id]
      _ = (((laplaceClassicalSymbol a₁ a₂ κ Φ).principal.coefficient (x, ξ)).inverse ∘L
            (laplaceClassicalSymbol a₁ a₂ κ Φ).principal.coefficient (x, ξ)) ∘L
            matToCLM (parametrixB0 a₁ a₂ ξ) := by rw [← hprinc, ContinuousLinearMap.comp_assoc]
      _ = matToCLM (parametrixB0 a₁ a₂ ξ) := by
          rw [hinv.inverse_comp_self, ContinuousLinearMap.id_comp]
  have hsharp_pos {m' : ℝ} (d : ℕ) (hd : 0 < d) (j : ℕ)
      (b : TauCeti.HomogeneousSymbol (TauCeti.CoordinateSpace 4) (TauCeti.CoordinateSpace 4)
        (Fin 2 × Fin 4 → ℂ) (Fin 2 × Fin 4 → ℂ) m') : (TauCeti.HomogeneousSymbol.sharpTerm d b
        ((laplaceClassicalSymbol a₁ a₂ κ Φ).term j)).coefficient (x, ξ) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [TauCeti.HomogeneousSymbol.coefficient_sharpTerm b _ (k + 1) hξ]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
    have hconst : (fun y : TauCeti.CoordinateSpace 4 ↦
        ((laplaceClassicalSymbol a₁ a₂ κ Φ).term j).coefficient (y, ξ)) =
        fun _ ↦ ((laplaceClassicalSymbol a₁ a₂ κ Φ).term j).coefficient (0, ξ) :=
      funext fun y ↦ by simp only [laplaceClassicalSymbol_term_coeff]
    rw [hconst, TauCeti.coordinateDeriv_const _ (by simp)]; simp
  have hb0 : ((laplaceClassicalSymbol a₁ a₂ κ Φ).leftInverseTerms hEll 0).coefficient (x, ξ) =
      matToCLM (parametrixB0 a₁ a₂ ξ) := by
    rw [TauCeti.ClassicalSymbol.coefficient_leftInverseTerms_zero, hprinc_inv]
  have hb1 : ((laplaceClassicalSymbol a₁ a₂ κ Φ).leftInverseTerms hEll 1).coefficient (x, ξ) =
      matToCLM (parametrixB1 a₁ a₂ κ Φ ξ) := by
    rw [TauCeti.ClassicalSymbol.coefficient_leftInverseTerms_succ, Finset.sum_range_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.zero_le, le_refl,
      ↓reduceIte]
    ext v p
    simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, Pi.neg_apply, Pi.add_apply]
    rw [hsharp_pos (0 + 1 - (0 + 0)) (by omega),
      TauCeti.HomogeneousSymbol.coefficient_sharpTerm_zero, hb0, ht1, hprinc_inv]
    simp [parametrixB1, matToCLM, Matrix.mulVec_mulVec]
  refine ⟨hb0, hb1, ?_⟩
  rw [TauCeti.ClassicalSymbol.coefficient_leftInverseTerms_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, Nat.zero_le, le_refl,
    (by omega : 1 + 0 ≤ 1 + 1), ↓reduceIte]
  ext v p
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, Pi.neg_apply, Pi.add_apply]
  rw [hsharp_pos (1 + 1 - (0 + 0)) (by omega), hsharp_pos (1 + 1 - (0 + 1)) (by omega),
    hsharp_pos (1 + 1 - (1 + 0)) (by omega), TauCeti.HomogeneousSymbol.coefficient_sharpTerm_zero,
    TauCeti.HomogeneousSymbol.coefficient_sharpTerm_zero, hb0, hb1, ht1, ht2, hprinc_inv]
  simp [parametrixB2, parametrixB1, matToCLM, sub_eq_add_neg, Matrix.mulVec_mulVec]

/-- **Clifford partial trace of $\mathfrak{b}_2(\xi)$ (Eq. (2.10))**:
$$\mathrm{Tr}_{\mathrm{Cl}}(\mathfrak{b}_2(\xi)) = -4\kappa \mathfrak{b}_0(\xi)
\Bigl(\sum_{j=0}^3 [F, A_j]\mathfrak{b}_0(\xi)[F, A_j]\xi_j^2 + F^2\Bigr)\mathfrak{b}_0(\xi).$$ -/
theorem cliffordPartialTrace_parametrixB2 (a₁ a₂ : Fin 4 → ℝ) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (Φ : ℂ) (ξ : EuclideanSpace ℝ (Fin 4)) : cliffordPartialTrace (parametrixB2 a₁ a₂ κ Φ ξ) =
      (-4 * (κ : ℂ)) • (parametrixB0Sheet a₁ a₂ ξ * ((∑ j : Fin 4, ((ξ j : ℂ) ^ 2) •
          (sheetCommutator a₁ a₂ Φ j * parametrixB0Sheet a₁ a₂ ξ * sheetCommutator a₁ a₂ Φ j)) +
          higgsMat Φ ^ 2) * parametrixB0Sheet a₁ a₂ ξ) := by
  let B0 := parametrixB0Sheet a₁ a₂ ξ
  let C (j : Fin 4) := sheetCommutator a₁ a₂ Φ j
  let G (j : Fin 4) := diracGrading κ * diracGamma j
  have htr1 : cliffordPartialTrace
      (parametrixB0 a₁ a₂ ξ * laplaceSymbolOne a₁ a₂ κ Φ ξ * parametrixB0 a₁ a₂ ξ *
        laplaceSymbolOne a₁ a₂ κ Φ ξ * parametrixB0 a₁ a₂ ξ) =
      (-4 * (κ : ℂ)) • (B0 * (∑ j : Fin 4, ((ξ j : ℂ) ^ 2) • (C j * B0 * C j)) * B0) := by
    have hexp : parametrixB0 a₁ a₂ ξ * laplaceSymbolOne a₁ a₂ κ Φ ξ * parametrixB0 a₁ a₂ ξ *
          laplaceSymbolOne a₁ a₂ κ Φ ξ * parametrixB0 a₁ a₂ ξ =
        (-1 : ℂ) • ∑ j : Fin 4, ∑ k : Fin 4, ((ξ j : ℂ) * (ξ k : ℂ)) •
          (sheetLift (B0 * C j * B0 * C k * B0) * cliffordLift (G j * G k)) := by
      dsimp only [parametrixB0, laplaceSymbolOne, C, G]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Finset.mul_sum, Finset.sum_mul,
        Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Complex.I * (ξ k : ℂ) * (Complex.I * (ξ j : ℂ)) =
          (-1 : ℂ) * ((ξ j : ℂ) * (ξ k : ℂ)) by
        linear_combination ((ξ j : ℂ) * (ξ k : ℂ)) * Complex.I_mul_I]
      refine congrArg _ ?_
      rw [show sheetLift B0 = sheetLift B0 * cliffordLift 1 by
          rw [cliffordLift_one, Matrix.mul_one],
        tensor_mul, tensor_mul, tensor_mul, tensor_mul]; simp only [one_mul, mul_one]
    rw [hexp, cliffordPartialTrace_smul]
    simp only [cliffordPartialTrace_sum, cliffordPartialTrace_smul,
      cliffordPartialTrace_sheetLift_mul_cliffordLift]
    have htrG (j k : Fin 4) : Matrix.trace (G j * G k) = if j = k then 4 * (κ : ℂ) else 0 := by
      simpa [G, Matrix.mul_assoc] using
        trace_diracGrading_mul_diracGamma_mul_diracGrading_mul_diracGamma hκ j k
    simp only [htrG, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.smul_sum, smul_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
    exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
  have htr0 : cliffordPartialTrace
      (parametrixB0 a₁ a₂ ξ * laplaceSymbolZero κ Φ ξ * parametrixB0 a₁ a₂ ξ) =
      (4 * (κ : ℂ)) • (B0 * higgsMat Φ ^ 2 * B0) := by
    rw [show parametrixB0 a₁ a₂ ξ * laplaceSymbolZero κ Φ ξ * parametrixB0 a₁ a₂ ξ =
        (κ : ℂ) • (sheetLift (B0 * higgsMat Φ ^ 2 * B0) * cliffordLift 1) by
      dsimp only [parametrixB0, laplaceSymbolZero, B0]
      rw [Matrix.mul_smul, Matrix.smul_mul, cliffordLift_one, Matrix.mul_one, ← sheetLift_mul,
        ← sheetLift_mul], cliffordPartialTrace_smul,
      cliffordPartialTrace_sheetLift_mul_cliffordLift,
      show Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℂ) = 4 by simp [Matrix.trace, Matrix.diag],
      smul_smul]; ring_nf
  rw [parametrixB2, cliffordPartialTrace_sub, htr1, htr0, sub_eq_add_neg, ← neg_smul,
    show -(4 * (κ : ℂ)) = -4 * (κ : ℂ) by ring, ← smul_add, Matrix.mul_add, Matrix.add_mul]

/-- **Sheet-trace evaluation of the commutator term in $\mathrm{Tr}\,\mathrm{Tr}_{\mathrm{Cl}}
(\mathfrak{b}_2)$ (Eq. (2.12))**:
$$\mathrm{Tr}\Bigl(-4\kappa \mathfrak{b}_0 \sum_{j=0}^3 [F, A_j]\mathfrak{b}_0 [F, A_j]
\mathfrak{b}_0 \xi_j^2\Bigr) = 4\kappa \|\Phi\|^2 \sum_{j,k=0}^3
\frac{(A_{2,j} - A_{1,j})^2 (A_{1,k}^2 + A_{2,k}^2)}{\bigl(\sum_l A_{1,l}^2 \xi_l^2\bigr)^2
\bigl(\sum_l A_{2,l}^2 \xi_l^2\bigr)^2} \xi_j^2 \xi_k^2.$$ -/
theorem trace_parametrixB2_interaction {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ l, a₁ l ≠ 0) (ha₂ : ∀ l, a₂ l ≠ 0) (κ : ℝ) (Φ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ξ ≠ 0) :
    Matrix.trace ((-4 * (κ : ℂ)) • (parametrixB0Sheet a₁ a₂ ξ * (∑ j : Fin 4, ((ξ j : ℂ) ^ 2) •
          (sheetCommutator a₁ a₂ Φ j * parametrixB0Sheet a₁ a₂ ξ * sheetCommutator a₁ a₂ Φ j)) *
        parametrixB0Sheet a₁ a₂ ξ)) = ((4 * κ * Complex.normSq Φ * ∑ j : Fin 4, ∑ k : Fin 4,
            (((a₂ j)⁻¹ - (a₁ j)⁻¹) ^ 2 * ((a₁ k)⁻¹ ^ 2 + (a₂ k)⁻¹ ^ 2) /
              (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2)) *
            (ξ j ^ 2 * ξ k ^ 2) : ℝ) : ℂ) := by
  let q₁ : ℝ := sheetQuadForm a₁ ξ
  let q₂ : ℝ := sheetQuadForm a₂ ξ
  have hq₁ := Complex.ofReal_ne_zero.mpr (sheetQuadForm_pos ha₁ hξ).ne'
  have hq₂ := Complex.ofReal_ne_zero.mpr (sheetQuadForm_pos ha₂ hξ).ne'
  have hconj : Φ * star Φ = ((Complex.normSq Φ : ℝ) : ℂ) := Complex.mul_conj Φ
  have hconj' : star Φ * Φ = ((Complex.normSq Φ : ℝ) : ℂ) := by rw [mul_comm]; exact hconj
  have hterm (j : Fin 4) : Matrix.trace (parametrixB0Sheet a₁ a₂ ξ * (((ξ j : ℂ) ^ 2) •
            (sheetCommutator a₁ a₂ Φ j * parametrixB0Sheet a₁ a₂ ξ * sheetCommutator a₁ a₂ Φ j)) *
          parametrixB0Sheet a₁ a₂ ξ) =
        -((Complex.normSq Φ : ℝ) : ℂ) * (((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) ^ 2 *
          ((q₁ : ℂ) + (q₂ : ℂ)) / ((q₁ : ℂ) ^ 2 * (q₂ : ℂ) ^ 2) * (ξ j : ℂ) ^ 2 := by
    rw [sheetCommutator_eq]
    simp only [parametrixB0Sheet, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, mul_zero, zero_add, add_zero]
    have h1 : (((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) * Φ * (↑(sheetQuadForm a₂ ξ))⁻¹ *
        -((((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) * star Φ) =
        -(Φ * star Φ) * (((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) ^ 2 * (↑(sheetQuadForm a₂ ξ))⁻¹ := by ring
    have h2 : -((((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) * star Φ) * (↑(sheetQuadForm a₁ ξ))⁻¹ *
        ((((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) * Φ) =
        -(star Φ * Φ) * (((a₂ j)⁻¹ - (a₁ j)⁻¹ : ℝ) : ℂ) ^ 2 * (↑(sheetQuadForm a₁ ξ))⁻¹ := by ring
    rw [h1, h2, hconj, hconj']; dsimp only [q₁, q₂]; field_simp [hq₁, hq₂]; ring
  rw [Matrix.trace_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]; simp_rw [hterm]
  rw [show (q₁ : ℂ) + (q₂ : ℂ) =
      ∑ k : Fin 4, ((((a₁ k)⁻¹ ^ 2 + (a₂ k)⁻¹ ^ 2 : ℝ) : ℂ)) * (ξ k : ℂ) ^ 2 by
    simp only [q₁, q₂, sheetQuadForm, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [q₁, q₂]; ring

end SymbolParametrix

/-! ### Section 4: Spectral Action Density, Potential $\widehat{V}$, and Bimetric Scaling
(Eqs. (2.13)–(2.19)) -/

section SpectralPotential

/-- Effective cosmological cutoff parameter $\Lambda_e^2 = \frac{12}{c}(\Lambda^2 -
c\kappa|\Phi|^2)$ (Eq. (2.16)). -/
def effectiveCutoffSq (c L κ : ℝ) (Φ : ℂ) : ℝ := 12 / c * (L ^ 2 - c * κ * Complex.normSq Φ)

/-- Effective interaction coupling $\alpha = 12 |\Phi|^2 \kappa$ (Eq. (2.16)). -/
def effectiveCoupling (κ : ℝ) (Φ : ℂ) : ℝ := 12 * Complex.normSq Φ * κ

/-- **Effective spectral action density identity (Eqs. (2.13)–(2.16))**: for $c \ne 0$,
$$\Lambda^4 \mathrm{Tr}\,\mathrm{Tr}_{\mathrm{Cl}}(\mathfrak{b}_0^2) + c\Lambda^2
\mathrm{Tr}\,\mathrm{Tr}_{\mathrm{Cl}}(\mathfrak{b}_2) = \frac{c\Lambda^2}{3}\Bigl(
\Lambda_e^2 \bigl((\mathfrak{b}_0)_{00}^2 + (\mathfrak{b}_0)_{11}^2\bigr) + \alpha
\sum_{j,k=0}^3 \frac{(A_{2,j}-A_{1,j})^2(A_{1,k}^2+A_{2,k}^2)}{\bigl(\sum_l A_{1,l}^2\xi_l^2\bigr)^2
\bigl(\sum_l A_{2,l}^2\xi_l^2\bigr)^2} \xi_j^2 \xi_k^2\Bigr).$$ -/
theorem spectralActionDensity_eq {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ l, a₁ l ≠ 0) (ha₂ : ∀ l, a₂ l ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (L : ℝ) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (Φ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : ξ ≠ 0) :
    ((L ^ 4 : ℝ) : ℂ) * Matrix.trace (cliffordPartialTrace (parametrixB0 a₁ a₂ ξ ^ 2)) +
      ((c * L ^ 2 : ℝ) : ℂ) * Matrix.trace (cliffordPartialTrace (parametrixB2 a₁ a₂ κ Φ ξ)) =
      (((c * L ^ 2 / 3) * (effectiveCutoffSq c L κ Φ *
            ((sheetQuadForm a₁ ξ)⁻¹ ^ 2 + (sheetQuadForm a₂ ξ)⁻¹ ^ 2) +
          effectiveCoupling κ Φ * ∑ j : Fin 4, ∑ k : Fin 4,
            (((a₂ j)⁻¹ - (a₁ j)⁻¹) ^ 2 * ((a₁ k)⁻¹ ^ 2 + (a₂ k)⁻¹ ^ 2) /
              (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2)) *
            (ξ j ^ 2 * ξ k ^ 2)) : ℝ) : ℂ) := by
  have htr_b0 : Matrix.trace (parametrixB0Sheet a₁ a₂ ξ ^ 2) =
      (((sheetQuadForm a₁ ξ)⁻¹ ^ 2 + (sheetQuadForm a₂ ξ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    simp [sq, parametrixB0Sheet, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hb0_sq : Matrix.trace (cliffordPartialTrace (parametrixB0 a₁ a₂ ξ ^ 2)) =
      (((4 * ((sheetQuadForm a₁ ξ)⁻¹ ^ 2 + (sheetQuadForm a₂ ξ)⁻¹ ^ 2) : ℝ) : ℂ)) := by
    rw [show parametrixB0 a₁ a₂ ξ ^ 2 =
        sheetLift (parametrixB0Sheet a₁ a₂ ξ ^ 2) * cliffordLift 1 by
      rw [sq, parametrixB0, ← sheetLift_mul, cliffordLift_one, Matrix.mul_one, ← sq],
      cliffordPartialTrace_sheetLift_mul_cliffordLift, Matrix.trace_smul, htr_b0,
      show Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℂ) = 4 by simp [Matrix.trace, Matrix.diag],
      smul_eq_mul]; push_cast; ring
  have hb2_F2 : Matrix.trace ((-4 * (κ : ℂ)) •
      (parametrixB0Sheet a₁ a₂ ξ * higgsMat Φ ^ 2 * parametrixB0Sheet a₁ a₂ ξ)) =
      (((-4 * κ * Complex.normSq Φ *
          ((sheetQuadForm a₁ ξ)⁻¹ ^ 2 + (sheetQuadForm a₂ ξ)⁻¹ ^ 2) : ℝ) : ℂ)) := by
    rw [sq, higgsMat_sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_smul, ← sq, htr_b0]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
  rw [hb0_sq, cliffordPartialTrace_parametrixB2 a₁ a₂ hκ Φ ξ, Matrix.mul_add, Matrix.add_mul,
    smul_add, Matrix.trace_add, trace_parametrixB2_interaction ha₁ ha₂ κ Φ hξ, hb2_F2]
  dsimp only [effectiveCutoffSq, effectiveCoupling]; push_cast; field_simp [hc]; ring

/-- Spectral interaction potential $\widehat{V}(g_1, g_2)$ for diagonal metrics with scale tuples
$a_1, a_2 : \mathrm{Fin}\,4 \to \mathbb{R}$ (Eq. (2.15)). -/
def diagPotential (a₁ a₂ : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, ((a₂ j)⁻¹ - (a₁ j)⁻¹) ^ 2 * ((a₁ k)⁻¹ ^ 2 + (a₂ k)⁻¹ ^ 2) *
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2) /
        (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere

/-- **Sheet-exchange symmetry of the diagonal potential**: $\widehat{V}(g_1, g_2) =
\widehat{V}(g_2, g_1)$ for all scale tuples $a_1, a_2$. -/
theorem diagPotential_symm (a₁ a₂ : Fin 4 → ℝ) : diagPotential a₁ a₂ = diagPotential a₂ a₁ := by
  simp only [diagPotential]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ((a₂ j)⁻¹ - (a₁ j)⁻¹) ^ 2 * ((a₁ k)⁻¹ ^ 2 + (a₂ k)⁻¹ ^ 2) =
      ((a₁ j)⁻¹ - (a₂ j)⁻¹) ^ 2 * ((a₂ k)⁻¹ ^ 2 + (a₁ k)⁻¹ ^ 2) by ring]
  congr 1; exact integral_congr_ae
    (ae_of_all _ fun ξ ↦ by dsimp only; rw [mul_comm (sheetQuadForm a₁ ξ ^ 2)])

/-- Bimetric potential function $\mathbb{V}(\sqrt{g_2^{-1} g_1})$ evaluated on the eigenvalue
ratio tuple $r_j = a_{1,j}/a_{2,j}$, normalized by $\mathrm{Vol}(S^3) = 2\pi^2$ (Eq. (2.18)). -/
def diagBimetricPotential (r : Fin 4 → ℝ) : ℝ :=
  diagPotential r (fun _ ↦ 1) / (2 * Real.pi ^ 2)
private lemma continuous_sheetQuadForm (a : Fin 4 → ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin 4) ↦ sheetQuadForm a u) := by
  simp only [sheetQuadForm, Fin.sum_univ_four]
  have hc (l : Fin 4) : Continuous (fun u : EuclideanSpace ℝ (Fin 4) ↦ (a l)⁻¹ ^ 2 * u l ^ 2) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) l).pow 2)
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

/-- **Unconditional bimetric scaling theorem for the generic diagonal model (Eq. (2.18))**:
for all strictly positive diagonal metric scales $a_{1,j}, a_{2,j} > 0$,
$$\widehat{V}(g_1, g_2) = 2\pi^2 \, \mathbb{V}\bigl(j \mapsto a_{1,j}/a_{2,j}\bigr)
\prod_{j=0}^3 a_{2,j}.$$ -/
theorem diagPotential_eq_bimetricPotential {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, 0 < a₁ j) (ha₂ : ∀ j, 0 < a₂ j) : diagPotential a₁ a₂ =
      2 * Real.pi ^ 2 * diagBimetricPotential (fun j ↦ a₁ j / a₂ j) * ∏ j : Fin 4, a₂ j := by
  let r : Fin 4 → ℝ := fun j ↦ a₁ j / a₂ j
  have hr : ∀ j, 0 < r j := fun j ↦ div_pos (ha₁ j) (ha₂ j)
  rw [diagBimetricPotential,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero)),
    mul_comm _ (∏ j : Fin 4, a₂ j)]
  simp only [diagPotential, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  let H : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦
    (u j ^ 2 * u k ^ 2) / (sheetQuadForm r u ^ 2 * sheetQuadForm (fun _ ↦ 1) u ^ 2)
  have hH_cont : ContinuousOn H ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    ContinuousOn.div ((((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) j).pow 2).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).pow 2)).continuousOn)
      ((((continuous_sheetQuadForm r).pow 2).mul
        ((continuous_sheetQuadForm (fun _ ↦ 1)).pow 2)).continuousOn) fun u hu ↦
      mul_ne_zero (pow_ne_zero 2
          (sheetQuadForm_pos (fun l ↦ (hr l).ne') (mem_compl_singleton_iff.mp hu)).ne')
        (pow_ne_zero 2
          (sheetQuadForm_pos (fun _ ↦ one_ne_zero) (mem_compl_singleton_iff.mp hu)).ne')
  have hH_hom : IsPositivelyHomogeneousOffZero (-(4 : ℝ)) H := by
    intro u _ t ht
    have hq_hom (b : Fin 4 → ℝ) : sheetQuadForm b (t • u) = t ^ 2 * sheetQuadForm b u := by
      simp only [sheetQuadForm, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    dsimp only [H]
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hq_hom r, hq_hom (fun _ ↦ 1),
      Real.rpow_neg ht.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have ht0 : t ≠ 0 := ht.ne'; field_simp [ht0]
  have hscale_quad (b : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
      sheetQuadForm b (euclideanDiagScale a₂ ξ) = sheetQuadForm (fun l ↦ b l * a₂ l) ξ := by
    simp only [sheetQuadForm, euclideanDiagScale_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_inv]; ring
  have hint_rescaled := integral_toSphere_euclideanDiagScale_of_continuousOn
    (by omega : 0 < 4) ha₂ hH_cont hH_hom
  rw [show (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ H (euclideanDiagScale a₂ ξ)) =
      fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (a₂ j)⁻¹ ^ 2 * (a₂ k)⁻¹ ^ 2 *
        (((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2) /
          (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2)) by
    ext ξ; dsimp only [H]; rw [euclideanDiagScale_apply, euclideanDiagScale_apply, hscale_quad r,
      hscale_quad (fun _ ↦ 1),
      show (fun l ↦ r l * a₂ l) = a₁ from funext fun l ↦ div_mul_cancel₀ _ (ha₂ l).ne',
      show (fun l ↦ (1 : ℝ) * a₂ l) = a₂ from funext fun l ↦ one_mul _]; ring,
    integral_const_mul] at hint_rescaled
  have ha1_inv (l : Fin 4) : (a₁ l)⁻¹ = (r l)⁻¹ * (a₂ l)⁻¹ := by
    dsimp only [r]
    rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (ha₂ l).ne', one_mul]
  rw [show ((a₂ j)⁻¹ - (a₁ j)⁻¹) ^ 2 * ((a₁ k)⁻¹ ^ 2 + (a₂ k)⁻¹ ^ 2) =
      (((1 : ℝ)⁻¹ - (r j)⁻¹) ^ 2 * ((r k)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2)) *
        ((a₂ j)⁻¹ ^ 2 * (a₂ k)⁻¹ ^ 2) by rw [ha1_inv j, ha1_inv k, inv_one]; ring, mul_assoc]
  change (((1 : ℝ)⁻¹ - (r j)⁻¹) ^ 2 * ((r k)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2)) *
      ((a₂ j)⁻¹ ^ 2 * (a₂ k)⁻¹ ^ 2 * _) =
    (∏ l : Fin 4, a₂ l) * (((1 : ℝ)⁻¹ - (r j)⁻¹) ^ 2 * ((r k)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2) *
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, H η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
  rw [hint_rescaled]; ring

/-- **Eigenvalue permutation invariance of $\mathbb{V}$**: for every coordinate permutation
$e : \mathrm{Fin}\,4 \simeq \mathrm{Fin}\,4$, $\mathbb{V}(r \circ e) = \mathbb{V}(r)$, so
$\mathbb{V}(\sqrt{g_2^{-1} g_1})$ depends only on the unordered eigenvalues of
$\sqrt{g_2^{-1} g_1}$. -/
theorem diagBimetricPotential_comp_perm (r : Fin 4 → ℝ) (e : Equiv.Perm (Fin 4)) :
    diagBimetricPotential (r ∘ e) = diagBimetricPotential r := by
  rw [diagBimetricPotential, diagBimetricPotential]; congr 1; simp only [diagPotential]
  let f (j k : Fin 4) : ℝ := ((1 : ℝ)⁻¹ - (r j)⁻¹) ^ 2 * ((r k)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2) *
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((η : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (η : EuclideanSpace ℝ (Fin 4)) k ^ 2) /
        (sheetQuadForm r η ^ 2 * sheetQuadForm (fun _ ↦ 1) η ^ 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
  have hterm (j k : Fin 4) : ((1 : ℝ)⁻¹ - ((r ∘ e) j)⁻¹) ^ 2 * (((r ∘ e) k)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2) *
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2) /
            (sheetQuadForm (r ∘ e) ξ ^ 2 * sheetQuadForm (fun _ ↦ 1) ξ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) = f (e j) (e k) := by
    dsimp only [f]; congr 1
    rw [← integral_toSphere_ambient_comp_piLpCongrLeft e (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (x (e j) ^ 2 * x (e k) ^ 2) / (sheetQuadForm r x ^ 2 * sheetQuadForm (fun _ ↦ 1) x ^ 2))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hcoord (l : Fin 4) :
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (ξ : EuclideanSpace ℝ (Fin 4))) (e l) =
          (ξ : EuclideanSpace ℝ (Fin 4)) l := by simp [LinearIsometryEquiv.piLpCongrLeft_apply]
    have hquad (b : Fin 4 → ℝ) : sheetQuadForm b
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (ξ : EuclideanSpace ℝ (Fin 4))) =
        sheetQuadForm (b ∘ e) ξ := by
      simp only [sheetQuadForm]; rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [hcoord l]
    dsimp only; rw [hcoord j, hcoord k, hquad r, hquad (fun _ ↦ 1)]; rfl
  simp_rw [hterm]
  exact Fintype.sum_equiv e (fun j ↦ ∑ k : Fin 4, f (e j) (e k)) (fun j ↦ ∑ k : Fin 4, f j k)
    fun j ↦ Fintype.sum_equiv e (fun k ↦ f (e j) (e k)) (fun k ↦ f (e j) k) fun _ ↦ rfl

/-- **Bimetric sheet-exchange identity (Eq. (2.19))**: for all positive diagonal scales $a_1, a_2$,
$$\mathbb{V}\bigl(j \mapsto a_{1,j}/a_{2,j}\bigr) \prod_{j=0}^3 a_{2,j} =
\mathbb{V}\bigl(j \mapsto a_{2,j}/a_{1,j}\bigr) \prod_{j=0}^3 a_{1,j}.$$ -/
theorem diagBimetricPotential_mul_prod_symm {a₁ a₂ : Fin 4 → ℝ}
    (ha₁ : ∀ j, 0 < a₁ j) (ha₂ : ∀ j, 0 < a₂ j) :
    diagBimetricPotential (fun j ↦ a₁ j / a₂ j) * ∏ j : Fin 4, a₂ j =
      diagBimetricPotential (fun j ↦ a₂ j / a₁ j) * ∏ j : Fin 4, a₁ j := by
  have h := diagPotential_symm a₁ a₂
  rw [diagPotential_eq_bimetricPotential ha₁ ha₂, diagPotential_eq_bimetricPotential ha₂ ha₁] at h
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero))
    (by linear_combination h)

/-- Single-ratio bimetric inversion identity: for any $r : \mathrm{Fin}\,4 \to \mathbb{R}_{>0}$,
$$\mathbb{V}(r) = \Bigl(\prod_{j=0}^3 r_j\Bigr) \, \mathbb{V}(j \mapsto r_j^{-1}).$$ -/
theorem diagBimetricPotential_eq_prod_mul_inv {r : Fin 4 → ℝ} (hr : ∀ j, 0 < r j) :
    diagBimetricPotential r = (∏ j : Fin 4, r j) * diagBimetricPotential (fun j ↦ (r j)⁻¹) := by
  have h := diagBimetricPotential_mul_prod_symm hr (fun _ ↦ zero_lt_one)
  simp only [div_one, one_div, Finset.prod_const_one, mul_one] at h; rw [h, mul_comm]

/-- **Non-vacuous witness** for the generic diagonal doubled-geometry model on anisotropic
four-dimensional metrics $a_1 = (1, 2, 3, 4)$ and $a_2 = (2, 1, 2, 1)$ with $\kappa = 1$ and
$\Phi = 1$: `laplaceClassicalSymbol` is elliptic, the bimetric scaling identity Eq. (2.18) holds
exact equality, and $\widehat{V}(g_1, g_2) > 0$. -/
theorem diagModel_nonvacuous_witness :
    let a₁ : Fin 4 → ℝ := ![1, 2, 3, 4]
    let a₂ : Fin 4 → ℝ := ![2, 1, 2, 1]
    (laplaceClassicalSymbol a₁ a₂ 1 1).principal.IsElliptic ∧
      diagPotential a₁ a₂ =
        2 * Real.pi ^ 2 * diagBimetricPotential (fun j ↦ a₁ j / a₂ j) * ∏ j : Fin 4, a₂ j ∧
      0 < diagPotential a₁ a₂ := by
  intro a₁ a₂
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
  have ha₁ : ∀ j, 0 < a₁ j := fun j ↦ by fin_cases j <;> norm_num [a₁]
  have ha₂ : ∀ j, 0 < a₂ j := fun j ↦ by fin_cases j <;> norm_num [a₂]
  refine ⟨laplaceClassicalSymbol_isElliptic (fun j ↦ (ha₁ j).ne') (fun j ↦ (ha₂ j).ne') 1 1,
    diagPotential_eq_bimetricPotential ha₁ ha₂, ?_⟩
  let c (j k : Fin 4) : ℝ := ((a₂ j)⁻¹ - (a₁ j)⁻¹) ^ 2 * ((a₁ k)⁻¹ ^ 2 + (a₂ k)⁻¹ ^ 2)
  let I (j k : Fin 4) : ℝ :=
    ∫ ξ : S, ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2) /
      (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2) ∂μ
  have hξ0 (ξ : S) : (ξ : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere ξ; simp [h0] at h1
  have hdenom_cont : Continuous (fun ξ : S ↦ sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2) :=
    (((continuous_sheetQuadForm a₁).comp continuous_subtype_val).pow 2).mul
      (((continuous_sheetQuadForm a₂).comp continuous_subtype_val).pow 2)
  have hdenom_ne (ξ : S) : sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sheetQuadForm_pos (fun l ↦ (ha₁ l).ne') (hξ0 ξ)).ne')
      (pow_ne_zero 2 (sheetQuadForm_pos (fun l ↦ (ha₂ l).ne') (hξ0 ξ)).ne')
  have hnorm1 (ξ : S) : (ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) (norm_eq_of_mem_sphere ξ)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hint_diag (j : Fin 4) : Integrable (fun ξ : S ↦
      ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) /
        (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2)) μ :=
    Continuous.integrable_toSphere (Continuous.div
      ((((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) j).comp continuous_subtype_val).pow 2).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) j).comp continuous_subtype_val).pow 2))
      hdenom_cont hdenom_ne)
  have hsum_diag : (∑ j : Fin 4, I j j) = ∫ ξ : S,
      (∑ j : Fin 4, (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) /
        (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2) ∂μ := by
    let g (j : Fin 4) (ξ : S) : ℝ :=
      ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) /
        (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2)
    have h01 : Integrable (fun ξ ↦ g 0 ξ + g 1 ξ) μ := (hint_diag 0).add (hint_diag 1)
    have h012 : Integrable (fun ξ ↦ (g 0 ξ + g 1 ξ) + g 2 ξ) μ := h01.add (hint_diag 2)
    simp only [Fin.sum_univ_four]; change ((∫ ξ, g 0 ξ ∂μ) + (∫ ξ, g 1 ξ ∂μ)) +
      (∫ ξ, g 2 ξ ∂μ) + (∫ ξ, g 3 ξ ∂μ) = _
    rw [← integral_add (hint_diag 0) (hint_diag 1), ← integral_add h01 (hint_diag 2),
      ← integral_add h012 (hint_diag 3)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only [g]; ring)
  have hint_pos : 0 < ∑ j : Fin 4, I j j := by
    rw [hsum_diag]
    have hnum_cont (j : Fin 4) : Continuous (fun ξ : S ↦
        (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) j).comp continuous_subtype_val).pow 2).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) j).comp continuous_subtype_val).pow 2)
    have hsum_num_cont : Continuous (fun ξ : S ↦ ∑ j : Fin 4,
        (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) := by
      simp only [Fin.sum_univ_four]
      exact (((hnum_cont 0).add (hnum_cont 1)).add (hnum_cont 2)).add (hnum_cont 3)
    have hlow : (∫ _ : S, ((1 : ℝ) / 4) ∂μ) ≤ ∫ ξ : S,
        (∑ j : Fin 4, (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) /
          (sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2) ∂μ := by
      refine integral_mono (integrable_const _)
        (Continuous.integrable_toSphere (hsum_num_cont.div hdenom_cont hdenom_ne)) fun ξ ↦ ?_
      have hsq := fun l : Fin 4 ↦ sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 4)) l)
      have hsum4 := hnorm1 ξ
      have h4 : (1 : ℝ) / 4 ≤ ∑ j : Fin 4,
          (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 := by
        rw [Fin.sum_univ_four]
        nlinarith [sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 - 1 / 4),
          sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 - 1 / 4),
          sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 - 1 / 4),
          sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 - 1 / 4)]
      have hq1_pos := sheetQuadForm_pos (fun l ↦ (ha₁ l).ne') (hξ0 ξ)
      have hq2_pos := sheetQuadForm_pos (fun l ↦ (ha₂ l).ne') (hξ0 ξ)
      have hq1_le : sheetQuadForm a₁ ξ ≤ 1 := by
        rw [sheetQuadForm, Fin.sum_univ_four]; norm_num [a₁]; linarith [hsq 0, hsq 1, hsq 2, hsq 3]
      have hq2_le : sheetQuadForm a₂ ξ ≤ 1 := by
        rw [sheetQuadForm, Fin.sum_univ_four]; norm_num [a₂]; linarith [hsq 0, hsq 1, hsq 2, hsq 3]
      have hden_le : sheetQuadForm a₁ ξ ^ 2 * sheetQuadForm a₂ ξ ^ 2 ≤ 1 :=
        (mul_le_mul (pow_le_one₀ (n := 2) hq1_pos.le hq1_le)
          (pow_le_one₀ (n := 2) hq2_pos.le hq2_le) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hden_pos := mul_pos (sq_pos_of_pos hq1_pos) (sq_pos_of_pos hq2_pos)
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
    rw [integral_const, smul_eq_mul, toSphere_real_univ_fin_four] at hlow
    linarith [sq_pos_of_pos Real.pi_pos]
  have hge : ((1 : ℝ) / 128) * ∑ j : Fin 4, I j j ≤ diagPotential a₁ a₂ := by
    rw [diagPotential, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ le_trans ?_
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg
        (by fin_cases j <;> fin_cases k <;> norm_num [c, a₁, a₂])
        (integral_nonneg fun ξ ↦ div_nonneg
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
        (Finset.mem_univ j))
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ξ ↦ div_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    fin_cases j <;> norm_num [c, a₁, a₂]
  linarith

end SpectralPotential

end Papers.arxiv_2202_03765

end
