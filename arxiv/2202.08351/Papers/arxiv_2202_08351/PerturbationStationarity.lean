module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08351.CandidateLatticeData
public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Spectrum
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Eigenvalue Perturbation Theory, Stationarity Conditions, and Appendix A Bounds

Formalizes under standard Lean axioms the eigenvalue perturbation calculus, necessary optimality
conditions (outer-product spanning and Gordan's alternative), and Appendix A linearization and
diagonally-dominant trust-region operator-norm bounds for flat-torus Laplacian eigenvalue
optimization.

## Main declarations

- **Frobenius inner product & symmetric subspace**: `Papers.arxiv_2202_08351.frobInner`,
  `frobInner_def`, `frobInner_eq_sum`, `frobInner_symm`, `frobInner_add_left`,
  `frobInner_add_right`, `frobInner_smul_left`, `frobInner_smul_right`, `frobInner_self_nonneg`,
  `frobInner_self_eq_zero`, `frobInner_vecMulVec_eq`, `frobInnerCLM`, `symmMatSubmodule`,
  `mem_symmMatSubmodule_iff`.
- **Normalized mode functional & perturbation theorems**: `normLaplaceEigenvalue`, `gramModeVal`,
  `perturbationMatrix`, `isSymm_perturbationMatrix`, `hasFDerivAt_det`, `hasFDerivAt_gramModeVal`,
  `eigPertSimp_isLittleO`, `eigPertSimp_torus_persistence`, `eigPertSimp_torus_isLittleO`,
  `eigPertMult_isLittleO`, `eigPertMult_torus_splitting`, `frobInner_perturbationMatrix_self`.
- **Stationarity & necessary conditions**: `IsStationaryPoint`, `IsStrictLocalMax`,
  `IsStrictLocalMax.isStationaryPoint`, `span_outerProducts_of_isStrictLocalMax`,
  `isStationaryPoint_iff_exists_nonneg_comb`.
- **Appendix A optimization linearization & norm bounds**: `epigraph_max_iff`,
  `epigraph_normLaplaceEigenvalue_iff`, `basisPerturbVal`, `sigmaMatrix`,
  `hasFDerivAt_basisPerturb`, `basisPerturb_isLittleO`, `opNorm_linfty_le_two_mul`,
  `opNorm_l1_le_two_mul`, `opNorm_l2_le_two_mul`.

## Source correspondence

- `main.tex`:
  - : `hasFDerivAt_det`, `hasFDerivAt_gramModeVal`, `eigPertSimp_isLittleO`,
    `eigPertSimp_torus_persistence`, `eigPertSimp_torus_isLittleO`.
  - , : `perturbationMatrix`, `eigPertMult_isLittleO`,
    `eigPertMult_torus_splitting`, `frobInner_perturbationMatrix_self`.
  - : `IsStrictLocalMax`, `span_outerProducts_of_isStrictLocalMax`.
  - : `IsStationaryPoint`, `isStationaryPoint_iff_exists_nonneg_comb`.
- `main.tex`:
  - : `epigraph_max_iff`, `epigraph_normLaplaceEigenvalue_iff`.
  - First-order linearization $\Sigma_k$: `basisPerturbVal`, `sigmaMatrix`,
    `hasFDerivAt_basisPerturb`, `basisPerturb_isLittleO`.
  - Diagonally-dominant trust-region bound: `opNorm_linfty_le_two_mul`, `opNorm_l1_le_two_mul`,
    `opNorm_l2_le_two_mul`.

## Formalization Notes

- **Erratum #4 (strict local maximum definition)**: `main.tex` omits the nondegeneracy condition
  $\delta G \ne 0$ (and symmetry $\delta G^\top = \delta G$) in defining a strict local maximum;
  `IsStrictLocalMax` includes `δG.IsSymm` and `δG ≠ 0`.
- **Erratum #5 (Appendix A norm bound)**: the diagonally-dominant constraints
  $|\varepsilon_{i,i}| \le \beta$, $|\varepsilon_{i,j}| \le \beta / (d - 1)$ ($i \ne j$, $d \ge 2$)
  imply $\|\varepsilon\| \le 2\beta$ (attained with equality by the all-positive extremal matrix)
  rather than strict inequality $\|\varepsilon\| < 2\beta$.
-/

public section

open Filter Matrix MeasureTheory Topology UnitAddTorus
open scoped Real

namespace Papers.arxiv_2202_08351

/-! ### Section 1: Frobenius Inner Product and Symmetric Matrix Subspace -/

section FrobeniusInner

/-- The Frobenius inner product `⟨A, B⟩_F = tr(Aᵀ B)` on real `d × d` matrices. -/
def frobInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Definitional unfolding of `frobInner`. -/
theorem frobInner_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = (Aᵀ * B).trace := by rfl

/-- Entrywise double-sum formula for `frobInner`. -/
theorem frobInner_eq_sum {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
  simp only [frobInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_symm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

/-- Left additivity of `frobInner`. -/
theorem frobInner_add_left {d : ℕ} (A₁ A₂ B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  rw [frobInner_def, frobInner_def, frobInner_def, Matrix.transpose_add, Matrix.add_mul,
    Matrix.trace_add]

/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right {d : ℕ} (A B₁ B₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  rw [frobInner_symm, frobInner_add_left, frobInner_symm B₁ A, frobInner_symm B₂ A]

/-- Left homogeneity of `frobInner`. -/
theorem frobInner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  rw [frobInner_def, frobInner_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

/-- Right homogeneity of `frobInner`. -/
theorem frobInner_smul_right {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_symm, frobInner_smul_left, frobInner_symm B A]

/-- Left zero property of `frobInner`. -/
@[simp] theorem frobInner_zero_left {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner 0 B = 0 := by
  simp [frobInner_def]

/-- Right zero property of `frobInner`. -/
@[simp] theorem frobInner_zero_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A 0 = 0 := by
  simp [frobInner_def]

/-- Left negation property of `frobInner`. -/
theorem frobInner_neg_left {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (-A) B = -frobInner A B := by
  simpa using frobInner_smul_left (-1) A B

/-- Right negation property of `frobInner`. -/
theorem frobInner_neg_right {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A (-B) = -frobInner A B := by
  simpa using frobInner_smul_right (-1) A B

/-- Left subtraction property of `frobInner`. -/
theorem frobInner_sub_left {d : ℕ} (A₁ A₂ B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  rw [sub_eq_add_neg, frobInner_add_left, frobInner_neg_left, sub_eq_add_neg]

/-- Right subtraction property of `frobInner`. -/
theorem frobInner_sub_right {d : ℕ} (A B₁ B₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  rw [sub_eq_add_neg, frobInner_add_right, frobInner_neg_right, sub_eq_add_neg]

/-- Left finite-sum distributivity of `frobInner`. -/
theorem frobInner_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, ih]

/-- Nonnegativity of `frobInner A A`. -/
theorem frobInner_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- Positive definiteness of `frobInner`: `frobInner A A = 0 ↔ A = 0`. -/
theorem frobInner_self_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobInner_eq_sum] at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)).mp h
    ext i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (A i k)).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp h2
  · rintro rfl; simp

/-- Pairing an outer product `v vᵀ` with `A` recovers the quadratic form `v ⬝ᵥ (A *ᵥ v)`. -/
theorem frobInner_vecMulVec_eq {d : ℕ} (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (Matrix.vecMulVec v v) A = v ⬝ᵥ (A *ᵥ v) := by
  rw [frobInner_eq_sum]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pairing with the identity matrix equals the trace. -/
theorem frobInner_one_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (1 : Matrix (Fin d) (Fin d) ℝ) A = A.trace := by
  rw [frobInner_def, Matrix.transpose_one, Matrix.one_mul]

/-- The subspace of symmetric real `d × d` matrices. -/
def symmMatSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | A.IsSymm}
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ ha := ha.smul c

/-- Membership characterization for `symmMatSubmodule`. -/
@[simp] theorem mem_symmMatSubmodule_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ symmMatSubmodule d ↔ A.IsSymm := Iff.rfl

private lemma isSymm_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma frobInner_transpose_right_of_isSymm {d : ℕ} {M A : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) : frobInner M Aᵀ = frobInner M A := by
  rw [frobInner_def, frobInner_def, hM.eq, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.eq, Matrix.trace_mul_comm]

end FrobeniusInner

/-! ### Section 2: Normalized Eigenvalue Functional, Jacobi's Formula, and Perturbation Theorems -/

section PerturbationTheory

open scoped Matrix.Norms.Operator

/-- The Frobenius inner product with `M` as a continuous linear functional on `Matrix`. -/
def frobInnerCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  { toFun := frobInner M
    map_add' := frobInner_add_right M
    map_smul' := fun c A ↦ by simp [frobInner_smul_right]
    cont := by
      have hfun : frobInner M = fun A ↦ ∑ i : Fin d, ∑ j : Fin d, M i j * A i j := by
        ext A; exact frobInner_eq_sum M A
      rw [hfun]
      fun_prop }

/-- Application formula for `frobInnerCLM`. -/
@[simp] theorem frobInnerCLM_apply {d : ℕ} (M H : Matrix (Fin d) (Fin d) ℝ) :
    frobInnerCLM M H = frobInner M H := by rfl

/-- Volume-normalized $k$-th Laplacian eigenvalue `|det B|^(2/d) * λ_k(T_B)` of a flat torus. -/
noncomputable def normLaplaceEigenvalue {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ) : ℝ :=
  |B.det| ^ ((2 : ℝ) / d) * TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
    (LatticeFlatTorus hB) k

/-- Definitional unfolding of `normLaplaceEigenvalue`. -/
theorem normLaplaceEigenvalue_def {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ) :
    normLaplaceEigenvalue hB k =
      |B.det| ^ ((2 : ℝ) / d) *
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k := by rfl

/-- Normalized mode eigenvalue functional `4π² (det G)^(-1/d) (vᵀ G v)` for fixed `v`. -/
noncomputable def gramModeVal {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * G.det ^ (-(1 : ℝ) / d) *
    ((fun i ↦ (v i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (v i : ℝ)))

/-- Definitional unfolding of `gramModeVal`. -/
theorem gramModeVal_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ) :
    gramModeVal G v =
      4 * Real.pi ^ 2 * G.det ^ (-(1 : ℝ) / d) *
        ((fun i ↦ (v i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (v i : ℝ))) := by rfl

/-- Sign invariance `gramModeVal G (-v) = gramModeVal G v`. -/
@[simp] theorem gramModeVal_neg {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ) :
    gramModeVal G (-v) = gramModeVal G v := by
  have hcast : (fun i ↦ ((-v) i : ℝ)) = -(fun i ↦ (v i : ℝ)) := by ext i; simp
  rw [gramModeVal_def, gramModeVal_def, hcast, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg]

/-- On `G = dualGram B`, `gramModeVal` equals `|det B|^(2/d) * latticeFreq B v`. -/
theorem gramModeVal_dualGram {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (v : Fin d → ℤ) :
    gramModeVal (dualGram B) v = |B.det| ^ ((2 : ℝ) / d) * latticeFreq B v := by
  have habs : 0 < |B.det| := abs_pos.mpr hB
  have hdet : (dualGram B).det = |B.det| ^ (-2 : ℝ) := by
    rw [det_dualGram hB, ← sq_abs B.det, Real.rpow_neg habs.le, Real.rpow_two]
  rw [gramModeVal_def, latticeFreq_eq_dotProduct, hdet, ← Real.rpow_mul habs.le]
  have hexp : (-2 : ℝ) * (-(1 : ℝ) / d) = (2 : ℝ) / d := by ring
  rw [hexp]; ring

/-- Scale invariance of `gramModeVal`: `gramModeVal (α • G) v = gramModeVal G v` for `α > 0`. -/
theorem gramModeVal_smul {d : ℕ} (hd : 1 ≤ d) {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    {α : ℝ} (hα : 0 < α) (v : Fin d → ℤ) :
    gramModeVal (α • G) v = gramModeVal G v := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdet_pos : 0 < G.det := hG.det_pos
  have hαd : (α ^ d) ^ (-(1 : ℝ) / d) = α⁻¹ := by
    rw [← Real.rpow_natCast α d, ← Real.rpow_mul hα.le]
    have hmul : (d : ℝ) * (-(1 : ℝ) / d) = -1 := by field_simp [hd_ne]
    rw [hmul, Real.rpow_neg_one]
  rw [gramModeVal_def, gramModeVal_def, Matrix.det_smul, Fintype.card_fin,
    Real.mul_rpow (pow_nonneg hα.le d) hdet_pos.le, hαd, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  field_simp [hα.ne']

/-- First-order perturbation matrix `M = -(Λ/d) G₀⁻¹ + 4π² (det G₀)^(-1/d) v vᵀ`. -/
noncomputable def perturbationMatrix {d : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)
    (v : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  -(Λ / d) • G₀⁻¹ +
    (4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d)) •
      Matrix.vecMulVec (fun i ↦ (v i : ℝ)) (fun i ↦ (v i : ℝ))

/-- Definitional unfolding of `perturbationMatrix`. -/
theorem perturbationMatrix_def {d : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ) (v : Fin d → ℤ) :
    perturbationMatrix G₀ Λ v =
      -(Λ / d) • G₀⁻¹ +
        (4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d)) •
          Matrix.vecMulVec (fun i ↦ (v i : ℝ)) (fun i ↦ (v i : ℝ)) := by rfl

/-- When `G₀` is symmetric, `perturbationMatrix G₀ Λ v` is symmetric. -/
theorem isSymm_perturbationMatrix {d : ℕ} {G₀ : Matrix (Fin d) (Fin d) ℝ} (hG₀ : G₀.IsSymm)
    (Λ : ℝ) (v : Fin d → ℤ) : (perturbationMatrix G₀ Λ v).IsSymm := by
  rw [perturbationMatrix_def]
  have hinv : G₀⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hG₀.eq]
  exact (hinv.smul _).add ((isSymm_vecMulVec_self _).smul _)

/-- **Jacobi's formula**: Fréchet derivative of `Matrix.det` at an invertible matrix `G₀`,
represented via the Frobenius inner product `H ↦ ⟨(det G₀) G₀⁻¹ᵀ, H⟩_F = det G₀ · tr(G₀⁻¹ H)`. -/
theorem hasFDerivAt_det {d : ℕ} {G₀ : Matrix (Fin d) (Fin d) ℝ} (hG₀ : G₀.det ≠ 0) :
    HasFDerivAt (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (frobInnerCLM (G₀.det • G₀⁻¹ᵀ)) G₀ := by
  refine (Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hG₀)).congr_fderiv ?_
  ext H
  change G₀.det * (G₀⁻¹ * H).trace = frobInner (G₀.det • G₀⁻¹ᵀ) H
  rw [frobInner_def, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- **Jacobi's formula for symmetric matrices**: `D det(G₀)(H) = det G₀ · ⟨G₀⁻¹, H⟩_F`. -/
theorem hasFDerivAt_det_of_isSymm {d : ℕ} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : G₀.det ≠ 0) (hsym : G₀.IsSymm) :
    HasFDerivAt (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (frobInnerCLM (G₀.det • G₀⁻¹)) G₀ := by
  have hinv : G₀⁻¹ᵀ = G₀⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym.eq]
  simpa only [hinv] using hasFDerivAt_det hG₀

/-- First-order Fréchet derivative of `G ↦ gramModeVal G v` at a positive-definite `G₀`. -/
theorem hasFDerivAt_gramModeVal {d : ℕ} (_hd : 1 ≤ d) {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : G₀.PosDef) (v : Fin d → ℤ) :
    HasFDerivAt (fun G ↦ gramModeVal G v)
      (frobInnerCLM (perturbationMatrix G₀ (gramModeVal G₀ v) v)) G₀ := by
  have hdet_pos : 0 < G₀.det := hG₀.det_pos
  have hsym : G₀.IsSymm := hG₀.isHermitian
  let vr : Fin d → ℝ := fun i ↦ (v i : ℝ)
  let c : ℝ := 4 * Real.pi ^ 2
  have hdet : HasFDerivAt (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (frobInnerCLM (G₀.det • G₀⁻¹)) G₀ :=
    hasFDerivAt_det_of_isSymm hdet_pos.ne' hsym
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 : ℝ) / d))
      ((-(1 : ℝ) / d) * G₀.det ^ (-(1 : ℝ) / d - 1)) G₀.det :=
    Real.hasDerivAt_rpow_const (Or.inl hdet_pos.ne')
  have h1 : HasFDerivAt (fun G : Matrix (Fin d) (Fin d) ℝ ↦ c * G.det ^ (-(1 : ℝ) / d))
      (c • ((-(1 : ℝ) / d) * G₀.det ^ (-(1 : ℝ) / d - 1)) • frobInnerCLM (G₀.det • G₀⁻¹)) G₀ :=
    (hrpow.comp_hasFDerivAt G₀ hdet).const_mul c
  have h2 : HasFDerivAt (fun G : Matrix (Fin d) (Fin d) ℝ ↦ vr ⬝ᵥ (G *ᵥ vr))
      (frobInnerCLM (Matrix.vecMulVec vr vr)) G₀ := by
    have hlin : (fun G : Matrix (Fin d) (Fin d) ℝ ↦ vr ⬝ᵥ (G *ᵥ vr)) =
        frobInnerCLM (Matrix.vecMulVec vr vr) := by
      ext G; exact (frobInner_vecMulVec_eq vr G).symm
    rw [hlin]
    exact (frobInnerCLM (Matrix.vecMulVec vr vr)).hasFDerivAt
  have hfun : (fun G ↦ gramModeVal G v) =
      fun G ↦ (c * G.det ^ (-(1 : ℝ) / d)) * (vr ⬝ᵥ (G *ᵥ vr)) := by
    ext G; exact gramModeVal_def G v
  rw [hfun]
  refine (h1.mul h2).congr_fderiv ?_
  ext H
  change (c * G₀.det ^ (-(1 : ℝ) / d)) * frobInner (Matrix.vecMulVec vr vr) H +
      (vr ⬝ᵥ (G₀ *ᵥ vr)) * (c * (-(1 : ℝ) / d * G₀.det ^ (-(1 : ℝ) / d - 1) *
        frobInner (G₀.det • G₀⁻¹) H)) =
      frobInner (perturbationMatrix G₀ (gramModeVal G₀ v) v) H
  rw [perturbationMatrix_def, frobInner_add_left, frobInner_smul_left, frobInner_smul_left,
    frobInner_smul_left, gramModeVal_def]
  have hrpow_mul : G₀.det ^ (-(1 : ℝ) / d - 1) * G₀.det = G₀.det ^ (-(1 : ℝ) / d) := by
    rw [Real.rpow_sub hdet_pos, Real.rpow_one, div_mul_cancel₀ _ hdet_pos.ne']
  dsimp only [c, vr]
  calc 4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) *
          frobInner (Matrix.vecMulVec (fun i ↦ (v i : ℝ)) (fun i ↦ (v i : ℝ))) H +
        ((fun i ↦ (v i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v i : ℝ))) *
          (4 * Real.pi ^ 2 * (-(1 : ℝ) / d * G₀.det ^ (-(1 : ℝ) / d - 1) *
            (G₀.det * frobInner G₀⁻¹ H)))
      = -(4 * Real.pi ^ 2 * (G₀.det ^ (-(1 : ℝ) / d - 1) * G₀.det) *
          ((fun i ↦ (v i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v i : ℝ))) / d) * frobInner G₀⁻¹ H +
        4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) *
          frobInner (Matrix.vecMulVec (fun i ↦ (v i : ℝ)) (fun i ↦ (v i : ℝ))) H := by ring
    _ = -(4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) *
          ((fun i ↦ (v i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v i : ℝ))) / d) * frobInner G₀⁻¹ H +
        4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) *
          frobInner (Matrix.vecMulVec (fun i ↦ (v i : ℝ)) (fun i ↦ (v i : ℝ))) H := by
        rw [hrpow_mul]
    _ = -(4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) *
          ((fun i ↦ (v i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (v i : ℝ))) / d) * frobInner G₀⁻¹ H +
        4 * Real.pi ^ 2 * G₀.det ^ (-(1 : ℝ) / d) *
          frobInner (Matrix.vecMulVec (fun i ↦ (v i : ℝ)) (fun i ↦ (v i : ℝ))) H := rfl

/-- First-order `o(‖δG‖)` perturbation expansion for a fixed lattice mode `v`. -/
theorem eigPertSimp_isLittleO {d : ℕ} (hd : 1 ≤ d) {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : G₀.PosDef) (v : Fin d → ℤ) :
    (fun δG : Matrix (Fin d) (Fin d) ℝ ↦
      gramModeVal (G₀ + δG) v - gramModeVal G₀ v -
        frobInner (perturbationMatrix G₀ (gramModeVal G₀ v) v) δG) =o[𝓝 0] id := by
  have h := (hasFDerivAt_gramModeVal hd hG₀ v).isLittleO
  have hcomp : Tendsto (fun δG : Matrix (Fin d) (Fin d) ℝ ↦ G₀ + δG) (𝓝 0) (𝓝 G₀) := by
    simpa using (continuous_const_add G₀).tendsto (0 : Matrix (Fin d) (Fin d) ℝ)
  have h' := h.comp_tendsto hcomp
  exact h'.congr'
    (Eventually.of_forall fun δG ↦ by
      simp only [Function.comp_def, add_sub_cancel_left]
      exact congrArg _ (frobInnerCLM_apply _ δG))
    (Eventually.of_forall fun δG ↦ by simp)

/-- First-order `o(‖δG‖)` perturbation expansion for each branch of a multiple eigenvalue. -/
theorem eigPertMult_isLittleO {d m' : ℕ} (hd : 1 ≤ d) {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : G₀.PosDef) {Λ : ℝ} {vs : Fin m' → (Fin d → ℤ)}
    (hval : ∀ j : Fin m', gramModeVal G₀ (vs j) = Λ) (j : Fin m') :
    (fun δG : Matrix (Fin d) (Fin d) ℝ ↦
      gramModeVal (G₀ + δG) (vs j) - Λ -
        frobInner (perturbationMatrix G₀ Λ (vs j)) δG) =o[𝓝 0] id := by
  rw [← hval j]
  exact eigPertSimp_isLittleO hd hG₀ (vs j)

/-- Scale invariance at first order: `⟨M, ε G₀⟩_F = 0` for every scalar `ε`. -/
theorem frobInner_perturbationMatrix_self {d : ℕ} (hd : 1 ≤ d) {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : G₀.PosDef) {Λ : ℝ} {v : Fin d → ℤ} (hval : gramModeVal G₀ v = Λ) (ε : ℝ) :
    frobInner (perturbationMatrix G₀ Λ v) (ε • G₀) = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsym : G₀.IsSymm := hG₀.isHermitian
  have hinv_sym : G₀⁻¹ᵀ = G₀⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym.eq]
  have htr : frobInner G₀⁻¹ G₀ = (d : ℝ) := by
    rw [frobInner_def, hinv_sym, Matrix.nonsing_inv_mul G₀ (isUnit_iff_ne_zero.mpr hG₀.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin]
  rw [frobInner_smul_right, perturbationMatrix_def, frobInner_add_left, frobInner_smul_left,
    frobInner_smul_left, htr, frobInner_vecMulVec_eq, ← hval, gramModeVal_def]
  field_simp [hd_ne]
  ring

private lemma quadForm_abs_le_of_isSymm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (x : Fin d → ℝ) :
    |x ⬝ᵥ (H *ᵥ x)| ≤ ‖H‖ * ∑ i : Fin d, x i ^ 2 := by
  have h1 : |x ⬝ᵥ (H *ᵥ x)| ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
    calc |x ⬝ᵥ (H *ᵥ x)| = |∑ i : Fin d, x i * (H *ᵥ x) i| := rfl
      _ ≤ ∑ i : Fin d, |x i * (H *ᵥ x) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |x i| * |∑ j : Fin d, H i j * x j| := by
            simp only [abs_mul, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin d, |x i| * ∑ j : Fin d, |H i j| * |x j| := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ H i j * x j) Finset.univ
      _ = ∑ i : Fin d, ∑ j : Fin d, |H i j| * (|x i| * |x j|) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hab : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
              nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
            exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
  have hrow : ∀ i : Fin d, ∑ j : Fin d, |H i j| ≤ ‖H‖ := fun i ↦ by
    have hle : ∑ j : Fin d, ‖H i j‖₊ ≤ ‖H‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun r ↦ ∑ j : Fin d, ‖H r j‖₊) (Finset.mem_univ i)
    have hle' : ((∑ j : Fin d, ‖H i j‖₊ : NNReal) : ℝ) ≤ (‖H‖₊ : ℝ) := NNReal.coe_le_coe.mpr hle
    simpa [Real.norm_eq_abs] using hle'
  have hcol : ∀ j : Fin d, ∑ i : Fin d, |H i j| ≤ ‖H‖ := fun j ↦ by
    have hij : ∀ i : Fin d, H i j = H j i := fun i ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hH.eq j) i
    simpa only [hij] using hrow j
  have hsplit : ∑ i : Fin d, ∑ j : Fin d, |H i j| * ((x i ^ 2 + x j ^ 2) / 2) =
      (∑ i : Fin d, (∑ j : Fin d, |H i j|) * x i ^ 2) / 2 +
      (∑ j : Fin d, (∑ i : Fin d, |H i j|) * x j ^ 2) / 2 := by
    have hpt : ∀ i j : Fin d, |H i j| * ((x i ^ 2 + x j ^ 2) / 2) =
        |H i j| * x i ^ 2 / 2 + |H i j| * x j ^ 2 / 2 := fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div]
    congr 2
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  have hbound1 : ∑ i : Fin d, (∑ j : Fin d, |H i j|) * x i ^ 2 ≤ ‖H‖ * ∑ i : Fin d, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hbound2 : ∑ j : Fin d, (∑ i : Fin d, |H i j|) * x j ^ 2 ≤ ‖H‖ * ∑ j : Fin d, x j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  linarith

private lemma exists_nhds_sublevel_separation {d : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.det ≠ 0) (lam : ℝ) :
    let S_lt : Finset (Fin d → ℤ) :=
      ((finite_latticeFreq_le hB₀ lam).subset (t := {n | latticeFreq B₀ n < lam})
        fun _ (hn : latticeFreq B₀ _ < lam) ↦ hn.le).toFinset
    let S_eq : Finset (Fin d → ℤ) :=
      ((finite_latticeFreq_le hB₀ lam).subset (t := {n | latticeFreq B₀ n = lam})
        fun _ (hn : latticeFreq B₀ _ = lam) ↦ hn.le).toFinset
    ∃ U ∈ 𝓝 (dualGram B₀), ∃ η > 0, ∀ B : Matrix (Fin d) (Fin d) ℝ,
      B.det ≠ 0 → dualGram B ∈ U →
        (∀ n ∈ S_lt, latticeFreq B n < lam - η) ∧
        (∀ n ∈ S_eq, lam - η < latticeFreq B n ∧ latticeFreq B n < lam + η) ∧
        (∀ n, n ∉ S_lt → n ∉ S_eq → lam + η < latticeFreq B n) := by
  intro S_lt S_eq
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := latticeFreq_ge_mul_norm_sq hB₀
  have hpi4 : 0 < 4 * Real.pi ^ 2 := by positivity
  let δ₀ : ℝ := c₀ / (8 * Real.pi ^ 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hfin_R : {n : Fin d → ℤ | (c₀ / 2) * ∑ i : Fin d, (n i : ℝ) ^ 2 ≤ lam + 1}.Finite := by
    let R : ℝ := max 0 (2 * (lam + 1) / c₀)
    have hsub : {n : Fin d → ℤ | (c₀ / 2) * ∑ i : Fin d, (n i : ℝ) ^ 2 ≤ lam + 1} ⊆
        Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-⌈Real.sqrt R⌉) ⌈Real.sqrt R⌉ := by
      intro n hn i _
      have hsum : ∑ j : Fin d, (n j : ℝ) ^ 2 ≤ R := by
        refine le_trans ?_ (le_max_right 0 _)
        rw [le_div_iff₀ hc₀_pos]; linarith [show (c₀ / 2) * ∑ j : Fin d, (n j : ℝ) ^ 2 ≤ lam + 1
          from hn]
      have hi : (n i : ℝ) ^ 2 ≤ R :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j : ℝ)) (Finset.mem_univ i)).trans hsum
      have hsq : |(n i : ℝ)| ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hi
      rw [abs_le] at hsq
      have hceil : Real.sqrt R ≤ (⌈Real.sqrt R⌉ : ℝ) := Int.le_ceil _
      exact ⟨by exact_mod_cast (by linarith : -(⌈Real.sqrt R⌉ : ℝ) ≤ n i),
        by exact_mod_cast (hsq.2.trans hceil)⟩
    exact (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset hsub
  let F : Finset (Fin d → ℤ) := hfin_R.toFinset ∪ S_lt ∪ S_eq
  let F_gt : Finset (Fin d → ℤ) := F \ (S_lt ∪ S_eq)
  have hSlt_mem : ∀ n, n ∈ S_lt ↔ latticeFreq B₀ n < lam := fun n ↦ by simp [S_lt]
  have hSeq_mem : ∀ n, n ∈ S_eq ↔ latticeFreq B₀ n = lam := fun n ↦ by simp [S_eq]
  have hFgt_gt : ∀ n ∈ F_gt, lam < latticeFreq B₀ n := fun n hn ↦ by
    have hnot : n ∉ S_lt ∪ S_eq := (Finset.mem_sdiff.mp hn).2
    rw [Finset.mem_union, not_or, hSlt_mem, hSeq_mem] at hnot
    exact lt_of_le_of_ne (not_lt.mp hnot.1) (Ne.symm hnot.2)
  let gaps : Finset ℝ :=
    {1} ∪ (S_lt.image fun n ↦ (lam - latticeFreq B₀ n) / 2) ∪
      (F_gt.image fun n ↦ (latticeFreq B₀ n - lam) / 2)
  have hgaps_ne : gaps.Nonempty := ⟨1, by simp [gaps]⟩
  have hgaps_pos : ∀ r ∈ gaps, 0 < r := by
    intro r hr
    simp only [gaps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hr
    rcases hr with (rfl | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
    · norm_num
    · linarith [(hSlt_mem n).mp hn]
    · linarith [hFgt_gt n hn]
  let η : ℝ := gaps.min' hgaps_ne / 2
  have hη_pos : 0 < η := half_pos (hgaps_pos _ (Finset.min'_mem gaps hgaps_ne))
  have hη_le_one : η < 1 := by
    have hle : gaps.min' hgaps_ne ≤ 1 := Finset.min'_le _ 1 (by simp [gaps])
    dsimp only [η]; linarith
  have hη_lt : ∀ n ∈ S_lt, 2 * η ≤ (lam - latticeFreq B₀ n) / 2 := fun n hn ↦ by
    have hmem : (lam - latticeFreq B₀ n) / 2 ∈ gaps :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
    have hle : gaps.min' hgaps_ne ≤ (lam - latticeFreq B₀ n) / 2 := Finset.min'_le _ _ hmem
    dsimp only [η]; linarith
  have hη_gt : ∀ n ∈ F_gt, 2 * η ≤ (latticeFreq B₀ n - lam) / 2 := fun n hn ↦ by
    have hmem : (latticeFreq B₀ n - lam) / 2 ∈ gaps :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
    have hle : gaps.min' hgaps_ne ≤ (latticeFreq B₀ n - lam) / 2 := Finset.min'_le _ _ hmem
    dsimp only [η]; linarith
  let f : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ → ℝ := fun n G ↦
    4 * Real.pi ^ 2 * ((fun i ↦ (n i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (n i : ℝ)))
  have hf_cont : ∀ n : Fin d → ℤ, Continuous (f n) := fun n ↦ by
    have heq : f n = fun G ↦ 4 * Real.pi ^ 2 *
        frobInnerCLM (Matrix.vecMulVec (fun i ↦ (n i : ℝ)) (fun i ↦ (n i : ℝ))) G := by
      ext G; simp [f, frobInner_vecMulVec_eq]
    rw [heq]; exact continuous_const.mul (frobInnerCLM _).continuous
  let U : Set (Matrix (Fin d) (Fin d) ℝ) :=
    Metric.ball (dualGram B₀) δ₀ ∩
      ⋂ n ∈ F, {G : Matrix (Fin d) (Fin d) ℝ | |f n G - f n (dualGram B₀)| < η}
  have hU_nhds : U ∈ 𝓝 (dualGram B₀) :=
    Filter.inter_mem (Metric.ball_mem_nhds _ hδ₀_pos)
      ((Filter.biInter_finset_mem F).mpr fun n _ ↦
        (isOpen_lt ((hf_cont n).sub continuous_const).abs continuous_const).mem_nhds (by
          change |f n (dualGram B₀) - f n (dualGram B₀)| < η
          simpa using hη_pos))
  refine ⟨U, hU_nhds, η, hη_pos, fun B _ hBU ↦ ?_⟩
  have hclose : ∀ n ∈ F, |latticeFreq B n - latticeFreq B₀ n| < η := fun n hn ↦ by
    rw [latticeFreq_eq_dotProduct, latticeFreq_eq_dotProduct]
    exact Set.mem_iInter₂.mp hBU.2 n hn
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn_lt hn_eq ↦ ?_⟩
  · have hF : n ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _ hn)
    linarith [(abs_lt.mp (hclose n hF)).2, hη_lt n hn]
  · have hF : n ∈ F := Finset.mem_union_right _ hn
    have hc := abs_lt.mp (hclose n hF)
    have heq := (hSeq_mem n).mp hn
    exact ⟨by linarith, by linarith⟩
  · by_cases hnF : n ∈ F
    · have hnFgt : n ∈ F_gt := Finset.mem_sdiff.mpr ⟨hnF, by simp [hn_lt, hn_eq]⟩
      linarith [(abs_lt.mp (hclose n hnF)).1, hη_gt n hnFgt]
    · have hn_notR : n ∉ hfin_R.toFinset := fun h ↦
        hnF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn_notR
      have hdist : ‖dualGram B - dualGram B₀‖ < δ₀ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hBU.1
      let nr : Fin d → ℝ := fun i ↦ (n i : ℝ)
      have hdiff_eq : latticeFreq B n - latticeFreq B₀ n =
          4 * Real.pi ^ 2 * (nr ⬝ᵥ ((dualGram B - dualGram B₀) *ᵥ nr)) := by
        rw [latticeFreq_eq_dotProduct, latticeFreq_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub]
        ring
      have hq := quadForm_abs_le_of_isSymm ((isSymm_dualGram B).sub (isSymm_dualGram B₀)) nr
      have hdiff_le : |latticeFreq B n - latticeFreq B₀ n| ≤
          (c₀ / 2) * ∑ i : Fin d, (n i : ℝ) ^ 2 := by
        rw [hdiff_eq, abs_mul, abs_of_pos hpi4]
        calc 4 * Real.pi ^ 2 * |nr ⬝ᵥ ((dualGram B - dualGram B₀) *ᵥ nr)|
            ≤ 4 * Real.pi ^ 2 * (‖dualGram B - dualGram B₀‖ * ∑ i : Fin d, (n i : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hq hpi4.le
          _ ≤ 4 * Real.pi ^ 2 * (δ₀ * ∑ i : Fin d, (n i : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdist.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
                hpi4.le
          _ = (c₀ / 2) * ∑ i : Fin d, (n i : ℝ) ^ 2 := by
              dsimp only [δ₀]; field_simp [Real.pi_ne_zero]; ring
      linarith [(abs_le.mp hdiff_le).1, hc₀ n]

/-- **Local branch splitting for a multiple flat-torus eigenvalue**: if `λ_k(T_{B₀})` is achieved
precisely on `± vs j` (`j : Fin m'`), then for every `B` with `dualGram B` near `dualGram B₀`,
the `k`-th normalized eigenvalue equals `gramModeVal (dualGram B) (vs j)` for some `j : Fin m'`,
and every branch `gramModeVal (dualGram B) (vs j)` occurs with multiplicity at least `2`. -/
theorem eigPertMult_torus_splitting {d m' : ℕ} (hd : 1 ≤ d) {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.det ≠ 0) {k : ℕ} {vs : Fin m' → (Fin d → ℤ)}
    (hvs_ne : ∀ j, vs j ≠ 0)
    (hS_eq : ∀ n : Fin d → ℤ,
      latticeFreq B₀ n =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k ↔
        ∃ j : Fin m', n = vs j ∨ n = -vs j) :
    ∃ U ∈ 𝓝 (dualGram B₀), ∀ B : Matrix (Fin d) (Fin d) ℝ, ∀ hB : B.det ≠ 0, dualGram B ∈ U →
      (∃ j : Fin m', normLaplaceEigenvalue hB k = gramModeVal (dualGram B) (vs j)) ∧
      (∀ j : Fin m',
        2 ≤ {r : ℕ | normLaplaceEigenvalue hB r = gramModeVal (dualGram B) (vs j)}.ncard) := by
  let lam := TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k
  let S_lt : Finset (Fin d → ℤ) :=
    ((finite_latticeFreq_le hB₀ lam).subset (t := {n | latticeFreq B₀ n < lam})
      fun _ (hn : latticeFreq B₀ _ < lam) ↦ hn.le).toFinset
  let S_eq : Finset (Fin d → ℤ) :=
    ((finite_latticeFreq_le hB₀ lam).subset (t := {n | latticeFreq B₀ n = lam})
      fun _ (hn : latticeFreq B₀ _ = lam) ↦ hn.le).toFinset
  have hSlt_lt : ∀ n ∈ S_lt, latticeFreq B₀ n < lam := fun n hn ↦ by simpa [S_lt] using hn
  have hSeq_eq : ∀ n ∈ S_eq, latticeFreq B₀ n = lam := fun n hn ↦ by simpa [S_eq] using hn
  have hdisj : Disjoint S_lt S_eq := Finset.disjoint_left.mpr fun n h1 h2 ↦
    (hSlt_lt n h1).ne (hSeq_eq n h2)
  have hk_range : S_lt.card ≤ k ∧ k < S_lt.card + S_eq.card := by
    obtain ⟨σ₀, hσ₀⟩ := exists_bijection_latticeFreq_monotone hd hB₀
    have hk_eq : latticeFreq B₀ (σ₀ k) = lam :=
      (laplaceEigenvalue_latticeTorus_eq_of_bijection hB₀ σ₀ hσ₀ k).symm
    have hk_ge : S_lt.card ≤ k := by
      have hsub : S_lt ⊆ (Finset.range k).image σ₀ := by
        intro n hn
        refine Finset.mem_image.mpr ⟨σ₀.symm n, Finset.mem_range.mpr ?_, σ₀.apply_symm_apply n⟩
        by_contra hge; push Not at hge
        have h1 : lam ≤ latticeFreq B₀ n := by simpa [hk_eq] using hσ₀ hge
        linarith [hSlt_lt n hn]
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
      rwa [Finset.card_range] at hc
    have hk_lt : k < S_lt.card + S_eq.card := by
      have hsub : (Finset.Iic k).image σ₀ ⊆ S_lt ∪ S_eq := by
        intro n hn
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
        have hle : latticeFreq B₀ (σ₀ t) ≤ lam := hk_eq ▸ hσ₀ (Finset.mem_Iic.mp ht)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Finset.mem_union_left _ (by simpa [S_lt] using hlt)
        · exact Finset.mem_union_right _ (by simpa [S_eq] using heq)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ₀.injective, Nat.card_Iic,
        Finset.card_union_of_disjoint hdisj] at hc
      omega
    exact ⟨hk_ge, hk_lt⟩
  obtain ⟨U, hU_nhds, η, _, hsep⟩ := exists_nhds_sublevel_separation hB₀ lam
  refine ⟨U, hU_nhds, fun B hB hBU ↦ ?_⟩
  obtain ⟨hB_lt, hB_eq, hB_gt⟩ := hsep B hB hBU
  constructor
  · obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
    have hσk_not_lt : σ k ∉ S_lt := by
      intro hmem
      have hsub : (Finset.Iic k).image σ ⊆ S_lt := by
        intro n hn
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
        have hlt_η : latticeFreq B (σ t) < lam - η :=
          (hσ (Finset.mem_Iic.mp ht)).trans_lt (hB_lt _ hmem)
        by_contra hnot
        by_cases heq : σ t ∈ S_eq
        · linarith [(hB_eq _ heq).1]
        · linarith [hB_gt _ hnot heq]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective, Nat.card_Iic] at hc
      omega
    have hσk_in_eq : σ k ∈ S_eq := by
      by_contra hnot_eq
      have hgt_η : lam + η < latticeFreq B (σ k) := hB_gt _ hσk_not_lt hnot_eq
      have hsub : S_lt ∪ S_eq ⊆ (Finset.range k).image σ := by
        intro n hn
        refine Finset.mem_image.mpr ⟨σ.symm n, Finset.mem_range.mpr ?_, σ.apply_symm_apply n⟩
        by_contra hge; push Not at hge
        have h1 : latticeFreq B (σ k) ≤ latticeFreq B n := by simpa using hσ hge
        rcases Finset.mem_union.mp hn with h1n | h2n
        · linarith [hB_lt n h1n]
        · linarith [(hB_eq n h2n).2]
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hc
      omega
    obtain ⟨j, hj | hj⟩ := (hS_eq (σ k)).mp (hSeq_eq _ hσk_in_eq)
    · exact ⟨j, by rw [normLaplaceEigenvalue_def,
        laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k, gramModeVal_dualGram hB, hj]⟩
    · exact ⟨j, by rw [normLaplaceEigenvalue_def,
        laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k, gramModeVal_dualGram hB, hj,
        latticeFreq_neg]⟩
  · intro j
    have hpos : 0 < |B.det| ^ ((2 : ℝ) / d) := Real.rpow_pos_of_pos (abs_pos.mpr hB) _
    have hset_eq : {r : ℕ | normLaplaceEigenvalue hB r = gramModeVal (dualGram B) (vs j)} =
        {r : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) r =
          latticeFreq B (vs j)} := by
      ext r; simp only [Set.mem_ofPred_eq, normLaplaceEigenvalue_def, gramModeVal_dualGram hB]
      exact mul_right_inj' hpos.ne'
    rw [hset_eq, ncard_laplaceEigenvalue_eq_latticeFreq_eq hd hB]
    have hpair_sub : ({vs j, -vs j} : Set (Fin d → ℤ)) ⊆
        {n : Fin d → ℤ | latticeFreq B n = latticeFreq B (vs j)} := by
      intro n hn; rcases hn with rfl | rfl
      · rfl
      · exact latticeFreq_neg B (vs j)
    have hfin : {n : Fin d → ℤ | latticeFreq B n = latticeFreq B (vs j)}.Finite :=
      (finite_latticeFreq_le hB (latticeFreq B (vs j))).subset fun _ (hn : _ = _) ↦ hn.le
    have hne : vs j ≠ -vs j := fun heq ↦ hvs_ne j (by
      ext i; have hi := congrFun heq i; simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega)
    calc 2 = ({vs j, -vs j} : Set (Fin d → ℤ)).ncard := (Set.ncard_pair hne).symm
      _ ≤ {n : Fin d → ℤ | latticeFreq B n = latticeFreq B (vs j)}.ncard :=
          Set.ncard_le_ncard hpair_sub hfin

/-- **Persistence of a double flat-torus eigenvalue**: if `λ_k(T_{B₀})` is a double eigenvalue
achieved uniquely at `±v`, then for every `B` with `dualGram B` near `dualGram B₀`,
`normLaplaceEigenvalue hB k = gramModeVal (dualGram B) v`. -/
theorem eigPertSimp_torus_persistence {d : ℕ} (hd : 1 ≤ d) {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.det ≠ 0) {k : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0)
    (huniq : ∀ n : Fin d → ℤ,
      latticeFreq B₀ n =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k ↔
        n = v ∨ n = -v) :
    ∃ U ∈ 𝓝 (dualGram B₀), ∀ B : Matrix (Fin d) (Fin d) ℝ, ∀ hB : B.det ≠ 0,
      dualGram B ∈ U → normLaplaceEigenvalue hB k = gramModeVal (dualGram B) v := by
  have hS_eq : ∀ n : Fin d → ℤ,
      latticeFreq B₀ n =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k ↔
        ∃ _ : Fin 1, n = v ∨ n = -v := fun n ↦
    (huniq n).trans ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  obtain ⟨U, hU, hsplit⟩ := eigPertMult_torus_splitting hd hB₀ (vs := fun _ : Fin 1 ↦ v)
    (fun _ ↦ hv) hS_eq
  exact ⟨U, hU, fun B hB hBU ↦ let ⟨⟨_, h⟩, _⟩ := hsplit B hB hBU; h⟩

/-- **Double-eigenvalue perturbation theorem for the flat-torus spectrum**: for a double eigenvalue
`λ_k(T_{B₀})` with lattice vectors `±v`, `Λ_k(T_B)` agrees with `gramModeVal (dualGram B) v` on a
neighborhood of `G₀ = dualGram B₀` and admits the first-order `o(‖δG‖)` expansion with derivative
`perturbationMatrix G₀ Λ v`. -/
theorem eigPertSimp_torus_isLittleO {d : ℕ} (hd : 1 ≤ d) {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.det ≠ 0) {k : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0)
    (huniq : ∀ n : Fin d → ℤ,
      latticeFreq B₀ n =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB₀) k ↔
        n = v ∨ n = -v) :
    (∃ U ∈ 𝓝 (dualGram B₀), ∀ B : Matrix (Fin d) (Fin d) ℝ, ∀ hB : B.det ≠ 0,
      dualGram B ∈ U → normLaplaceEigenvalue hB k = gramModeVal (dualGram B) v) ∧
    (fun δG : Matrix (Fin d) (Fin d) ℝ ↦
      gramModeVal (dualGram B₀ + δG) v - normLaplaceEigenvalue hB₀ k -
        frobInner (perturbationMatrix (dualGram B₀) (normLaplaceEigenvalue hB₀ k) v) δG)
      =o[𝓝 0] id := by
  have hval : gramModeVal (dualGram B₀) v = normLaplaceEigenvalue hB₀ k := by
    rw [gramModeVal_dualGram hB₀, normLaplaceEigenvalue_def, (huniq v).mpr (Or.inl rfl)]
  refine ⟨eigPertSimp_torus_persistence hd hB₀ hv huniq, ?_⟩
  rw [← hval]
  exact eigPertSimp_isLittleO hd (posDef_dualGram hB₀) v

end PerturbationTheory

/-! ### Section 3: Stationarity, Strict Local Maxima, Spanning, and Gordan's Alternative -/

section StationarityAndOptimality

open scoped Matrix.Norms.Operator

/-- A Gram matrix `G₀` is a stationary point for `Λ` with active vectors `vs` if for every
symmetric perturbation `δG`, some branch has nonpositive first-order variation `⟨M_j, δG⟩_F ≤ 0`. -/
def IsStationaryPoint {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)
    (vs : Fin m' → (Fin d → ℤ)) : Prop :=
  ∀ δG : Matrix (Fin d) (Fin d) ℝ, δG.IsSymm →
    ∃ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) δG ≤ 0

/-- Definitional unfolding of `IsStationaryPoint`. -/
theorem isStationaryPoint_def {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)
    (vs : Fin m' → (Fin d → ℤ)) :
    IsStationaryPoint G₀ Λ vs =
      ∀ δG : Matrix (Fin d) (Fin d) ℝ, δG.IsSymm →
        ∃ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) δG ≤ 0 := by rfl

/-- Characterization of `IsStationaryPoint`. -/
@[simp] theorem isStationaryPoint_iff {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)
    (vs : Fin m' → (Fin d → ℤ)) :
    IsStationaryPoint G₀ Λ vs ↔
      ∀ δG : Matrix (Fin d) (Fin d) ℝ, δG.IsSymm →
        ∃ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) δG ≤ 0 := Iff.rfl

/-- A Gram matrix `G₀` is a strict local maximum (at first order) for `Λ` with active vectors `vs`
if every nonzero symmetric perturbation `δG` orthogonal to `G₀` has a strictly negative branch
variation `⟨M_j, δG⟩_F < 0`. -/
def IsStrictLocalMax {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)
    (vs : Fin m' → (Fin d → ℤ)) : Prop :=
  ∀ δG : Matrix (Fin d) (Fin d) ℝ, δG.IsSymm → δG ≠ 0 → frobInner δG G₀ = 0 →
    ∃ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) δG < 0

/-- Definitional unfolding of `IsStrictLocalMax`. -/
theorem isStrictLocalMax_def {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)
    (vs : Fin m' → (Fin d → ℤ)) :
    IsStrictLocalMax G₀ Λ vs =
      ∀ δG : Matrix (Fin d) (Fin d) ℝ, δG.IsSymm → δG ≠ 0 → frobInner δG G₀ = 0 →
        ∃ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) δG < 0 := by rfl

/-- Characterization of `IsStrictLocalMax`. -/
@[simp] theorem isStrictLocalMax_iff {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ)
    (vs : Fin m' → (Fin d → ℤ)) :
    IsStrictLocalMax G₀ Λ vs ↔
      ∀ δG : Matrix (Fin d) (Fin d) ℝ, δG.IsSymm → δG ≠ 0 → frobInner δG G₀ = 0 →
        ∃ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) δG < 0 := Iff.rfl

private lemma frobInner_self_pos_of_posDef {d : ℕ} (hd : 1 ≤ d) {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG₀ : G₀.PosDef) : 0 < frobInner G₀ G₀ := by
  refine lt_of_le_of_ne (frobInner_self_nonneg G₀) (Ne.symm fun h0 ↦ ?_)
  have hG0 : G₀ = 0 := (frobInner_self_eq_zero G₀).mp h0
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdet0 : G₀.det = 0 := by rw [hG0]; exact Matrix.det_zero
  linarith [hG₀.det_pos]

/-- Every strict local maximum (with at least one active mode) is a stationary point. -/
theorem IsStrictLocalMax.isStationaryPoint {d m' : ℕ} (hd : 1 ≤ d) (hm' : 0 < m')
    {G₀ : Matrix (Fin d) (Fin d) ℝ} (hG₀ : G₀.PosDef) {Λ : ℝ}
    {vs : Fin m' → (Fin d → ℤ)} (hval : ∀ j, gramModeVal G₀ (vs j) = Λ)
    (hmax : IsStrictLocalMax G₀ Λ vs) : IsStationaryPoint G₀ Λ vs := by
  intro δG hδG
  have hG0_pos : 0 < frobInner G₀ G₀ := frobInner_self_pos_of_posDef hd hG₀
  have hG₀_symm : G₀.IsSymm := hG₀.isHermitian
  let c : ℝ := frobInner δG G₀ / frobInner G₀ G₀
  let δG' : Matrix (Fin d) (Fin d) ℝ := δG - c • G₀
  have hδG'_symm : δG'.IsSymm := hδG.sub (hG₀_symm.smul c)
  have hδG'_orth : frobInner δG' G₀ = 0 := by
    simp only [δG', frobInner_sub_left, frobInner_smul_left, c, div_mul_cancel₀ _ hG0_pos.ne',
      sub_self]
  have hsame : ∀ j : Fin m',
      frobInner (perturbationMatrix G₀ Λ (vs j)) δG =
        frobInner (perturbationMatrix G₀ Λ (vs j)) δG' := fun j ↦ by
    have hzero := frobInner_perturbationMatrix_self hd hG₀ (hval j) c
    simp only [δG', frobInner_sub_right, hzero, sub_zero]
  by_cases h0 : δG' = 0
  · exact ⟨⟨0, hm'⟩, by rw [hsame ⟨0, hm'⟩, h0, frobInner_zero_right]⟩
  · obtain ⟨j, hj⟩ := hmax δG' hδG'_symm h0 hδG'_orth
    exact ⟨j, (hsame j).symm ▸ hj.le⟩

/-- **Outer-product spanning necessary condition**: if `G₀` is a strict local maximum for a positive
normalized eigenvalue `Λ` with active lattice vectors `vs`, then the outer products `{v_j v_jᵀ}`
span the full space `symmMatSubmodule d` of real symmetric `d × d` matrices. -/
theorem span_outerProducts_of_isStrictLocalMax {d m' : ℕ} (hd : 1 ≤ d) (hm' : 0 < m')
    {G₀ : Matrix (Fin d) (Fin d) ℝ} (hG₀ : G₀.PosDef) {Λ : ℝ} (hΛ : 0 < Λ)
    {vs : Fin m' → (Fin d → ℤ)} (hval : ∀ j, gramModeVal G₀ (vs j) = Λ)
    (hmax : IsStrictLocalMax G₀ Λ vs) :
    Submodule.span ℝ (Set.range fun j : Fin m' ↦
      Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ))) =
    symmMatSubmodule d := by
  let S : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    Submodule.span ℝ (Set.range fun j : Fin m' ↦
      Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ)))
  have hS_le : S ≤ symmMatSubmodule d := Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩; exact isSymm_vecMulVec_self _
  by_contra hne
  have hfin_lt : Module.finrank ℝ S < Module.finrank ℝ (symmMatSubmodule d) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hS_le hne)
  let Ψ : symmMatSubmodule d →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
    { toFun := fun A ↦
        { toFun := fun B ↦ frobInner A.1 B.1
          map_add' := fun B₁ B₂ ↦ frobInner_add_right A.1 B₁.1 B₂.1
          map_smul' := fun c B ↦ by simp [frobInner_smul_right] }
      map_add' := fun A₁ A₂ ↦ by ext B; exact frobInner_add_left A₁.1 A₂.1 B.1
      map_smul' := fun c A ↦ by ext B; simp [frobInner_smul_left] }
  have hker_ne : LinearMap.ker Ψ ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at hle
    omega
  obtain ⟨⟨A, hA_symm⟩, hA_ker, hA_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hA_ne : A ≠ 0 := fun h0 ↦ hA_ne_sub (Subtype.ext h0)
  have hA_orth_v : ∀ j : Fin m',
      frobInner (Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ))) A = 0 := by
    intro j
    have hmem : Matrix.vecMulVec (fun i ↦ (vs j i : ℝ)) (fun i ↦ (vs j i : ℝ)) ∈ S :=
      Submodule.subset_span ⟨j, rfl⟩
    simpa [Ψ, frobInner_symm] using LinearMap.congr_fun (LinearMap.mem_ker.mp hA_ker) ⟨_, hmem⟩
  have hG0_pos : 0 < frobInner G₀ G₀ := frobInner_self_pos_of_posDef hd hG₀
  have hG₀_symm : G₀.IsSymm := hG₀.isHermitian
  let c : ℝ := frobInner A G₀ / frobInner G₀ G₀
  let A' : Matrix (Fin d) (Fin d) ℝ := A - c • G₀
  have hA'_symm : A'.IsSymm := hA_symm.sub (hG₀_symm.smul c)
  have hA'_orth : frobInner A' G₀ = 0 := by
    simp only [A', frobInner_sub_left, frobInner_smul_left, c, div_mul_cancel₀ _ hG0_pos.ne',
      sub_self]
  have hA'_ne : A' ≠ 0 := by
    intro h0
    have hAc : A = c • G₀ := sub_eq_zero.mp h0
    have hc_ne : c ≠ 0 := fun hc0 ↦ hA_ne (by simp [hAc, hc0])
    let j₀ : Fin m' := ⟨0, hm'⟩
    have hv0 := hA_orth_v j₀
    rw [hAc, frobInner_smul_right, frobInner_vecMulVec_eq] at hv0
    have hquad0 : ((fun i ↦ (vs j₀ i : ℝ)) ⬝ᵥ (G₀ *ᵥ fun i ↦ (vs j₀ i : ℝ))) = 0 :=
      (mul_eq_zero.mp hv0).resolve_left hc_ne
    have hΛ0 : Λ = 0 := by rw [← hval j₀, gramModeVal_def, hquad0, mul_zero]
    linarith
  let α : ℝ := -(Λ / d) * frobInner G₀⁻¹ A
  have hval_A' : ∀ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) A' = α := fun j ↦ by
    have hzero := frobInner_perturbationMatrix_self hd hG₀ (hval j) c
    rw [show A' = A - c • G₀ from rfl, frobInner_sub_right, hzero, sub_zero,
      perturbationMatrix_def, frobInner_add_left, frobInner_smul_left, frobInner_smul_left,
      hA_orth_v j, mul_zero, add_zero]
  by_cases hα : 0 ≤ α
  · obtain ⟨j, hj⟩ := hmax A' hA'_symm hA'_ne hA'_orth
    rw [hval_A' j] at hj; linarith
  · obtain ⟨j, hj⟩ := hmax (-A') hA'_symm.neg (neg_ne_zero.mpr hA'_ne)
      (by rw [frobInner_neg_left, hA'_orth, neg_zero])
    rw [frobInner_neg_right, hval_A' j] at hj; linarith

private lemma frobInner_eq_dual_of_isSymm {d : ℕ} (f : StrongDual ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ f (Matrix.single i j 1)
    let δG : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
    δG.IsSymm ∧ ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → frobInner M δG = f M := by
  intro A δG
  refine ⟨?_, fun M hM ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · have hM_decomp : M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
      ext a b
      simp [Matrix.sum_apply, Matrix.single, ite_and]
    have hfM : f M = frobInner M A := by
      conv_lhs => rw [hM_decomp]
      rw [map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      rw [frobInner_eq_sum]
      rfl
    rw [frobInner_smul_right, frobInner_add_right, frobInner_transpose_right_of_isSymm hM, ← hfM]
    ring

/-- **Gordan's Alternative characterization of stationarity**: a positive-definite Gram matrix `G₀`
is a stationary point for `Λ` with active modes `vs` if and only if `0` is a nontrivial nonnegative
linear combination of the perturbation matrices `M_j = perturbationMatrix G₀ Λ (vs j)`. -/
theorem isStationaryPoint_iff_exists_nonneg_comb {d m' : ℕ}
    {G₀ : Matrix (Fin d) (Fin d) ℝ} (hG₀ : G₀.PosDef) (Λ : ℝ)
    (vs : Fin m' → (Fin d → ℤ)) :
    IsStationaryPoint G₀ Λ vs ↔
      ∃ c : Fin m' → ℝ, (∀ j, 0 ≤ c j) ∧ (∃ j, c j ≠ 0) ∧
        ∑ j : Fin m', c j • perturbationMatrix G₀ Λ (vs j) = 0 := by
  let M : Fin m' → Matrix (Fin d) (Fin d) ℝ := fun j ↦ perturbationMatrix G₀ Λ (vs j)
  constructor
  · intro hstat
    by_cases hm' : m' = 0
    · subst hm'; obtain ⟨j, _⟩ := hstat 0 Matrix.isSymm_zero; exact Fin.elim0 j
    · let Δ : Set (Fin m' → ℝ) := {c | (∀ j, 0 ≤ c j) ∧ ∑ j : Fin m', c j = 1}
      have hΔ_conv : Convex ℝ Δ := fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦
        ⟨fun j ↦ add_nonneg (mul_nonneg ha (hc₁.1 j)) (mul_nonneg hb (hc₂.1 j)), by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hc₁.2, hc₂.2, mul_one, hab]⟩
      have hΔ_closed : IsClosed Δ := by
        have h1 : IsClosed {c : Fin m' → ℝ | ∀ j, 0 ≤ c j} := by
          rw [show {c : Fin m' → ℝ | ∀ j, 0 ≤ c j} = ⋂ j : Fin m', {c | 0 ≤ c j} by
            ext c; simp]
          exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
        have h2 : IsClosed {c : Fin m' → ℝ | ∑ j : Fin m', c j = 1} :=
          isClosed_eq (by fun_prop) continuous_const
        exact h1.inter h2
      have hΔ_bdd : Bornology.IsBounded Δ := by
        refine (Metric.isBounded_closedBall (x := (0 : Fin m' → ℝ)) (r := 1)).subset fun c hc ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        rw [Real.norm_of_nonneg (hc.1 j), ← hc.2]
        exact Finset.single_le_sum (fun i _ ↦ hc.1 i) (Finset.mem_univ j)
      have hΔ_compact : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
      let φ : (Fin m' → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
        { toFun := fun c ↦ ∑ j : Fin m', c j • M j
          map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a c ↦ by simp [Finset.smul_sum, mul_smul] }
      have hφ_cont : Continuous φ := by
        change Continuous fun c : Fin m' → ℝ ↦ ∑ j, c j • M j; fun_prop
      let K : Set (Matrix (Fin d) (Fin d) ℝ) := φ '' Δ
      have hK_conv : Convex ℝ K := hΔ_conv.linear_image φ
      have hK_closed : IsClosed K := (hΔ_compact.image hφ_cont).isClosed
      by_cases h0K : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ K
      · obtain ⟨c, hcΔ, hc0⟩ := h0K
        refine ⟨c, hcΔ.1, ?_, hc0⟩
        by_contra hall; push Not at hall
        have hsum0 : ∑ j : Fin m', c j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
        linarith [hcΔ.2]
      · exfalso
        have : LocallyConvexSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := NormedSpace.toLocallyConvexSpace
        obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed h0K
        rw [map_zero] at hfu
        obtain ⟨hδG_symm, hδG_eq⟩ := frobInner_eq_dual_of_isSymm f
        let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ f (Matrix.single i j 1)
        let δG : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
        obtain ⟨j, hj⟩ := hstat δG hδG_symm
        have hMj_K : M j ∈ K := by
          refine ⟨Pi.single j (1 : ℝ), ⟨fun i ↦ ?_, by simp⟩, by simp [φ, Pi.single_apply]⟩
          by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        have hMj_pos : 0 < f (M j) := hfu.trans (hfK (M j) hMj_K)
        have hinner : frobInner (M j) δG = f (M j) :=
          hδG_eq (M j) (isSymm_perturbationMatrix hG₀.isHermitian Λ (vs j))
        linarith
  · rintro ⟨c, hc_nonneg, ⟨j₀, hj₀_ne⟩, hsum_zero⟩ δG _
    by_contra hnot; push Not at hnot
    have hpos_j0 : 0 < c j₀ * frobInner (M j₀) δG :=
      mul_pos (lt_of_le_of_ne (hc_nonneg j₀) (Ne.symm hj₀_ne)) (hnot j₀)
    have hsum_pos : 0 < ∑ j : Fin m', c j * frobInner (M j) δG :=
      lt_of_lt_of_le hpos_j0 (Finset.single_le_sum (f := fun j ↦ c j * frobInner (M j) δG)
        (fun j _ ↦ mul_nonneg (hc_nonneg j) (hnot j).le) (Finset.mem_univ j₀))
    have hsum_eq : ∑ j : Fin m', c j * frobInner (M j) δG = 0 := by
      calc ∑ j : Fin m', c j * frobInner (M j) δG
          = ∑ j : Fin m', frobInner (c j • M j) δG := by simp only [frobInner_smul_left]
        _ = frobInner (∑ j : Fin m', c j • M j) δG := (frobInner_sum_left _ _ _).symm
        _ = frobInner 0 δG := by rw [hsum_zero]
        _ = 0 := frobInner_zero_left δG
    linarith

end StationarityAndOptimality

/-! ### Section 4: Appendix A Epigraph Reformulation, Linearization, and Norm Bounds -/

section AppendixA

/-- Epigraph reformulation for any monotone sequence `f : ℕ → ℝ`. -/
theorem epigraph_max_iff {f : ℕ → ℝ} (hf : Monotone f) (k : ℕ) (α : ℝ) :
    α ≤ f k ↔ ∀ j, k ≤ j → α ≤ f j :=
  ⟨fun h _ hj ↦ h.trans (hf hj), fun h ↦ h k le_rfl⟩

/-- Epigraph reformulation for the volume-normalized Laplacian spectrum of a flat torus. -/
theorem epigraph_normLaplaceEigenvalue_iff {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (k : ℕ) (α : ℝ) :
    α ≤ normLaplaceEigenvalue hB k ↔ ∀ j, k ≤ j → α ≤ normLaplaceEigenvalue hB j := by
  refine epigraph_max_iff (fun a b hab ↦ ?_) k α
  exact mul_le_mul_of_nonneg_left (monotone_laplaceEigenvalue_latticeTorus hd hB hab)
    (Real.rpow_nonneg (abs_nonneg _) _)

section Linearization

open scoped Matrix.Norms.Operator

/-- Mode functional under left multiplicative dual-basis perturbation `B⁻¹ᵀ = (I + ε) B₀⁻¹ᵀ`. -/
noncomputable def basisPerturbVal {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ)
    (ε : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  4 * Real.pi ^ 2 * (((1 + ε) * B₀⁻¹ᵀ).det) ^ (-(2 : ℝ) / d) *
    ‖WithLp.toLp 2 (((1 + ε) * B₀⁻¹ᵀ) *ᵥ fun i ↦ (v i : ℝ))‖ ^ 2

/-- Definitional unfolding of `basisPerturbVal`. -/
theorem basisPerturbVal_def {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ)
    (ε : Matrix (Fin d) (Fin d) ℝ) :
    basisPerturbVal B₀ v ε =
      4 * Real.pi ^ 2 * (((1 + ε) * B₀⁻¹ᵀ).det) ^ (-(2 : ℝ) / d) *
        ‖WithLp.toLp 2 (((1 + ε) * B₀⁻¹ᵀ) *ᵥ fun i ↦ (v i : ℝ))‖ ^ 2 := by rfl

/-- At `ε = 0` with `0 < (B₀⁻¹ᵀ).det`, `basisPerturbVal B₀ v 0 = gramModeVal (dualGram B₀) v`. -/
theorem basisPerturbVal_zero_eq_gramModeVal {d : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : 0 < B₀⁻¹ᵀ.det) (v : Fin d → ℤ) :
    basisPerturbVal B₀ v 0 = gramModeVal (dualGram B₀) v := by
  have hB₀_inv : 0 < B₀.det⁻¹ := by
    rwa [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hB₀
  have hdet_pos : 0 < B₀.det := inv_pos.mp hB₀_inv
  have hinv_det : B₀⁻¹ᵀ.det = |B₀.det|⁻¹ := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_of_pos hdet_pos]
  rw [basisPerturbVal_def, gramModeVal_dualGram hdet_pos.ne', latticeFreq_def, add_zero,
    Matrix.one_mul, hinv_det, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  have hexp : -(-(2 : ℝ) / d) = (2 : ℝ) / d := by ring
  rw [hexp]; ring

/-- First-order basis-perturbation gradient matrix
`Σ_k = 8π² (det B₀⁻¹ᵀ)^(-2/d) (B₀⁻¹ᵀ v)(B₀⁻¹ᵀ v)ᵀ - (2/d) Λ_k(B₀) I`. -/
noncomputable def sigmaMatrix {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let w : Fin d → ℝ := B₀⁻¹ᵀ *ᵥ fun i ↦ (v i : ℝ)
  (8 * Real.pi ^ 2 * B₀⁻¹ᵀ.det ^ (-(2 : ℝ) / d)) • Matrix.vecMulVec w w -
    ((2 : ℝ) / d * basisPerturbVal B₀ v 0) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `sigmaMatrix`. -/
theorem sigmaMatrix_def {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ) :
    sigmaMatrix B₀ v =
      (8 * Real.pi ^ 2 * B₀⁻¹ᵀ.det ^ (-(2 : ℝ) / d)) •
          Matrix.vecMulVec (B₀⁻¹ᵀ *ᵥ fun i ↦ (v i : ℝ)) (B₀⁻¹ᵀ *ᵥ fun i ↦ (v i : ℝ)) -
        ((2 : ℝ) / d * basisPerturbVal B₀ v 0) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

private lemma hasFDerivAt_norm_sq_one_add_mulVec {d : ℕ} (w : Fin d → ℝ) :
    HasFDerivAt (fun ε : Matrix (Fin d) (Fin d) ℝ ↦ ‖WithLp.toLp 2 ((1 + ε) *ᵥ w)‖ ^ 2)
      ((2 : ℝ) • frobInnerCLM (Matrix.vecMulVec w w)) 0 := by
  have hexpand : (fun ε : Matrix (Fin d) (Fin d) ℝ ↦ ‖WithLp.toLp 2 ((1 + ε) *ᵥ w)‖ ^ 2) =
      fun ε ↦ (w ⬝ᵥ w + 2 * frobInner (Matrix.vecMulVec w w) ε) +
        ∑ i : Fin d, (ε *ᵥ w) i * (ε *ᵥ w) i := by
    ext ε
    rw [EuclideanSpace.norm_sq_eq, frobInner_vecMulVec_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
      dotProduct]
    have hpt : ∀ i : Fin d, (w i + (ε *ᵥ w) i) ^ 2 =
        w i * w i + 2 * (w i * (ε *ᵥ w) i) + (ε *ᵥ w) i * (ε *ᵥ w) i := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  have hlin : HasFDerivAt
      (fun ε : Matrix (Fin d) (Fin d) ℝ ↦ w ⬝ᵥ w + 2 * frobInner (Matrix.vecMulVec w w) ε)
      ((2 : ℝ) • frobInnerCLM (Matrix.vecMulVec w w)) 0 := by
    have h1 := ((frobInnerCLM (Matrix.vecMulVec w w)).hasFDerivAt
      (x := (0 : Matrix (Fin d) (Fin d) ℝ))).const_mul (2 : ℝ)
    exact (h1.const_add (w ⬝ᵥ w)).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ by simp only [frobInnerCLM_apply])
  have hquad : HasFDerivAt
      (fun ε : Matrix (Fin d) (Fin d) ℝ ↦ ∑ i : Fin d, (ε *ᵥ w) i * (ε *ᵥ w) i)
      (0 : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) 0 := by
    have hterm : ∀ i : Fin d,
        HasFDerivAt (fun ε : Matrix (Fin d) (Fin d) ℝ ↦ (ε *ᵥ w) i * (ε *ᵥ w) i)
          (0 : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) 0 := by
      intro i
      let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
        { toFun := fun ε ↦ (ε *ᵥ w) i
          map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
          map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec]
          cont := by simp only [Matrix.mulVec, dotProduct]; fun_prop }
      exact ((L.hasFDerivAt (x := 0)).mul (L.hasFDerivAt (x := 0))).congr_fderiv (by
        ext H; change L 0 * L H + L 0 * L H = 0; simp [L])
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).congr_fderiv
      Finset.sum_const_zero
  exact (hlin.add hquad).congr_fderiv (by
    ext H
    change 2 * frobInner (Matrix.vecMulVec w w) H + 0 = 2 * frobInner (Matrix.vecMulVec w w) H
    ring)

/-- Fréchet derivative of `ε ↦ basisPerturbVal B₀ v ε` at `ε = 0` is `H ↦ ⟨Σ_k, H⟩_F`. -/
theorem hasFDerivAt_basisPerturb {d : ℕ} (hd : 1 ≤ d) {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : 0 < B₀⁻¹ᵀ.det) (v : Fin d → ℤ) :
    HasFDerivAt (basisPerturbVal B₀ v) (frobInnerCLM (sigmaMatrix B₀ v)) 0 := by
  let w : Fin d → ℝ := B₀⁻¹ᵀ *ᵥ fun i ↦ (v i : ℝ)
  let c₀ : ℝ := 4 * Real.pi ^ 2 * B₀⁻¹ᵀ.det ^ (-(2 : ℝ) / d)
  have hdet1 : HasFDerivAt (fun ε : Matrix (Fin d) (Fin d) ℝ ↦ (1 + ε).det)
      (frobInnerCLM (1 : Matrix (Fin d) (Fin d) ℝ)) 0 := by
    have h1' : HasFDerivAt (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ)
        ⟨Matrix.traceLinearMap (Fin d) ℝ ℝ, continuous_id.matrix_trace⟩
        ((1 : Matrix (Fin d) (Fin d) ℝ) + 0) := by
      simpa using Matrix.hasFDerivAt_det_one (n := Fin d) (𝕜 := ℝ)
    have hshift : HasFDerivAt (fun ε : Matrix (Fin d) (Fin d) ℝ ↦
        (1 : Matrix (Fin d) (Fin d) ℝ) + ε) (ContinuousLinearMap.id ℝ _) 0 :=
      (hasFDerivAt_id (0 : Matrix (Fin d) (Fin d) ℝ)).const_add 1
    refine (h1'.comp (0 : Matrix (Fin d) (Fin d) ℝ) hshift).congr_fderiv ?_
    ext H
    change H.trace = frobInner 1 H
    exact (frobInner_one_left H).symm
  have hrpow' : HasDerivAt (fun t : ℝ ↦ t ^ (-(2 : ℝ) / d))
      ((-(2 : ℝ) / d) * (1 : ℝ) ^ (-(2 : ℝ) / d - 1))
      ((1 + (0 : Matrix (Fin d) (Fin d) ℝ)).det) := by
    simpa using Real.hasDerivAt_rpow_const (p := -(2 : ℝ) / d) (x := (1 : ℝ)) (Or.inl one_ne_zero)
  have hdet_pow : HasFDerivAt (fun ε : Matrix (Fin d) (Fin d) ℝ ↦ (1 + ε).det ^ (-(2 : ℝ) / d))
      ((-(2 : ℝ) / d) • frobInnerCLM (1 : Matrix (Fin d) (Fin d) ℝ)) 0 := by
    refine (hrpow'.comp_hasFDerivAt (0 : Matrix (Fin d) (Fin d) ℝ) hdet1).congr_fderiv ?_
    ext H
    change (-(2 : ℝ) / d * (1 : ℝ) ^ (-(2 : ℝ) / d - 1)) * frobInner 1 H =
      (-(2 : ℝ) / d) * frobInner 1 H
    simp
  have hprod := (hdet_pow.mul (hasFDerivAt_norm_sq_one_add_mulVec w)).const_mul c₀
  have hloc : basisPerturbVal B₀ v =ᶠ[𝓝 0]
      fun ε ↦ c₀ * ((1 + ε).det ^ (-(2 : ℝ) / d) * ‖WithLp.toLp 2 ((1 + ε) *ᵥ w)‖ ^ 2) := by
    have hopen : IsOpen {ε : Matrix (Fin d) (Fin d) ℝ | 0 < (1 + ε).det} :=
      isOpen_lt continuous_const ((continuous_const_add (1 : Matrix (Fin d) (Fin d) ℝ)).matrix_det)
    filter_upwards [hopen.mem_nhds (by simp)] with ε hε_pos
    rw [basisPerturbVal_def, Matrix.det_mul, Real.mul_rpow hε_pos.le hB₀.le, ← Matrix.mulVec_mulVec]
    dsimp only [c₀, w]; ring
  refine (hprod.congr_of_eventuallyEq hloc).congr_fderiv ?_
  ext H
  change c₀ * ((1 + (0 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(2 : ℝ) / d) *
      (2 * frobInner (Matrix.vecMulVec w w) H) +
      ‖WithLp.toLp 2 ((1 + (0 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w)‖ ^ 2 *
      ((-(2 : ℝ) / d) * frobInner 1 H)) = frobInner (sigmaMatrix B₀ v) H
  rw [sigmaMatrix_def, frobInner_sub_left, frobInner_smul_left, frobInner_smul_left,
    basisPerturbVal_def]
  simp only [add_zero, Matrix.det_one, Real.one_rpow, one_mul, Matrix.one_mulVec]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [c₀, w]
  field_simp [hd_ne]
  ring

/-- First-order `o(‖ε‖)` expansion of `basisPerturbVal B₀ v ε` around `ε = 0`. -/
theorem basisPerturb_isLittleO {d : ℕ} (hd : 1 ≤ d) {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : 0 < B₀⁻¹ᵀ.det) (v : Fin d → ℤ) :
    (fun ε : Matrix (Fin d) (Fin d) ℝ ↦
      basisPerturbVal B₀ v ε - basisPerturbVal B₀ v 0 - frobInner (sigmaMatrix B₀ v) ε)
      =o[𝓝 0] id := by
  have h := (hasFDerivAt_basisPerturb hd hB₀ v).isLittleO
  exact h.congr'
    (Eventually.of_forall fun ε ↦ by
      simp only [sub_zero]; exact congrArg _ (frobInnerCLM_apply (sigmaMatrix B₀ v) ε))
    (Eventually.of_forall fun ε ↦ by simp)

end Linearization

section DiagDomNormBounds

private lemma row_sum_abs_le_two_mul {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    {ε : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, |ε i i| ≤ β)
    (hoff : ∀ i j, i ≠ j → |ε i j| ≤ β / (d - 1 : ℝ)) (i : Fin d) :
    ∑ j : Fin d, |ε i j| ≤ 2 * β := by
  have hd1_pos : (0 : ℝ) < (d - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have herase : ∑ j ∈ Finset.univ.erase i, |ε i j| ≤ β := by
    calc ∑ j ∈ Finset.univ.erase i, |ε i j|
        ≤ ∑ _j ∈ Finset.univ.erase i, (β / (d - 1 : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
      _ = ((Finset.univ.erase i).card : ℝ) * (β / (d - 1 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (d - 1 : ℝ) * (β / (d - 1 : ℝ)) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega), Nat.cast_one]
      _ = β := mul_div_cancel₀ β hd1_pos.ne'
  have hsplit : ∑ j : Fin d, |ε i j| = |ε i i| + ∑ j ∈ Finset.univ.erase i, |ε i j| :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ |ε i j|) (Finset.mem_univ i)).symm
  linarith [hdiag i]

private lemma col_sum_abs_le_two_mul {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    {ε : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, |ε i i| ≤ β)
    (hoff : ∀ i j, i ≠ j → |ε i j| ≤ β / (d - 1 : ℝ)) (j : Fin d) :
    ∑ i : Fin d, |ε i j| ≤ 2 * β := by
  simpa [Matrix.transpose_apply] using
    row_sum_abs_le_two_mul hd (ε := εᵀ) hdiag (fun i k hik ↦ hoff k i hik.symm) j

section LinftyAndL1

open scoped ENNReal Matrix.Norms.Operator

/-- Repaired diagonally-dominant `ℓ∞` operator-norm bound: `‖ε‖_∞ ≤ 2β`. -/
theorem opNorm_linfty_le_two_mul {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, |ε i i| ≤ β)
    (hoff : ∀ i j, i ≠ j → |ε i j| ≤ β / (d - 1 : ℝ)) :
    ‖ε‖ ≤ 2 * β := by
  have hle : ‖ε‖₊ ≤ ⟨2 * β, by linarith⟩ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ ↦ ?_
    exact NNReal.coe_le_coe.mp (by
      push_cast
      change ∑ j : Fin d, ‖ε i j‖ ≤ 2 * β
      simpa only [Real.norm_eq_abs] using row_sum_abs_le_two_mul hd hdiag hoff i)
  exact_mod_cast hle

/-- Repaired diagonally-dominant `ℓ₁` operator-norm bound on `PiLp 1`:
`‖ε x‖₁ ≤ 2β ‖x‖₁` for every `x : PiLp 1 (fun _ : Fin d ↦ ℝ)` (equivalently `‖εᵀ‖_∞ ≤ 2β`). -/
theorem opNorm_l1_le_two_mul {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, |ε i i| ≤ β)
    (hoff : ∀ i j, i ≠ j → |ε i j| ≤ β / (d - 1 : ℝ)) :
    ‖εᵀ‖ ≤ 2 * β ∧
      ∀ x : PiLp 1 (fun _ : Fin d ↦ ℝ),
        ‖WithLp.toLp 1 (ε *ᵥ WithLp.ofLp x)‖ ≤ 2 * β * ‖x‖ := by
  refine ⟨opNorm_linfty_le_two_mul hd hβ (ε := εᵀ) hdiag (fun i j hij ↦ hoff j i hij.symm), ?_⟩
  intro x
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
    PiLp.norm_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
  calc ∑ i : Fin d, |(ε *ᵥ WithLp.ofLp x) i|
      ≤ ∑ i : Fin d, ∑ j : Fin d, |ε i j| * |x j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [Matrix.mulVec, dotProduct, abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j ↦ ε i j * x j) Finset.univ
    _ = ∑ j : Fin d, (∑ i : Fin d, |ε i j|) * |x j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin d, (2 * β) * |x j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (col_sum_abs_le_two_mul hd hdiag hoff j) (abs_nonneg _)
    _ = 2 * β * ∑ j : Fin d, |x j| := by rw [← Finset.mul_sum]

end LinftyAndL1

section L2Bound

open scoped Matrix.Norms.L2Operator

/-- Repaired diagonally-dominant `ℓ₂` (spectral) operator-norm bound via Schur's test:
`‖ε‖₂ ≤ 2β`. -/
theorem opNorm_l2_le_two_mul {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ i, |ε i i| ≤ β)
    (hoff : ∀ i j, i ≠ j → |ε i j| ≤ β / (d - 1 : ℝ)) :
    ‖ε‖ ≤ 2 * β := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (by linarith) fun x ↦ ?_
  have hsq : ‖ε.toEuclideanLin x‖ ^ 2 ≤ (2 * β * ‖x‖) ^ 2 := by
    have h1 : ‖ε.toEuclideanLin x‖ ^ 2 ≤
        ∑ i : Fin d, (∑ j : Fin d, |ε i j| * |x j|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ‖(ε.toEuclideanLin x) i‖ ≤ ∑ j : Fin d, |ε i j| * |x j| := by
        have heq : (ε.toEuclideanLin x) i = ∑ j : Fin d, ε i j * x j := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [Real.norm_eq_abs, heq]
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ ε i j * x j) Finset.univ
      exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
    have hcs : ∀ i : Fin d, (∑ j : Fin d, |ε i j| * |x j|) ^ 2 ≤
        (2 * β) * ∑ j : Fin d, |ε i j| * x j ^ 2 := fun i ↦ by
      have hrew : ∑ j : Fin d, |ε i j| * |x j| =
          ∑ j : Fin d, Real.sqrt |ε i j| * (Real.sqrt |ε i j| * |x j|) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      rw [hrew]
      have hsq_le := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin d ↦ Real.sqrt |ε i j|) (fun j : Fin d ↦ Real.sqrt |ε i j| * |x j|)
      have hsimp1 : ∑ j : Fin d, Real.sqrt |ε i j| ^ 2 = ∑ j : Fin d, |ε i j| :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
      have hsimp2 : ∑ j : Fin d, (Real.sqrt |ε i j| * |x j|) ^ 2 =
          ∑ j : Fin d, |ε i j| * x j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [hsimp1, hsimp2] at hsq_le
      exact hsq_le.trans (mul_le_mul_of_nonneg_right (row_sum_abs_le_two_mul hd hdiag hoff i)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    calc ‖ε.toEuclideanLin x‖ ^ 2
        ≤ ∑ i : Fin d, (∑ j : Fin d, |ε i j| * |x j|) ^ 2 := h1
      _ ≤ ∑ i : Fin d, (2 * β) * ∑ j : Fin d, |ε i j| * x j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = (2 * β) * ∑ i : Fin d, ∑ j : Fin d, |ε i j| * x j ^ 2 := by rw [← Finset.mul_sum]
      _ = (2 * β) * ∑ j : Fin d, (∑ i : Fin d, |ε i j|) * x j ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      _ ≤ (2 * β) * ∑ j : Fin d, (2 * β) * x j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (col_sum_abs_le_two_mul hd hdiag hoff j) (sq_nonneg _))
            (by linarith)
      _ = (2 * β * ‖x‖) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          ring
  nlinarith [norm_nonneg (ε.toEuclideanLin x), mul_nonneg (by linarith : 0 ≤ 2 * β) (norm_nonneg x)]

end L2Bound

end DiagDomNormBounds

end AppendixA

end Papers.arxiv_2202_08351
