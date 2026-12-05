module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Ceroni, Alain Delgado, Soran
   Jahangiri, Juan Miguel Arrazola, "Tailgating quantum circuits for high-order energy
   derivatives", arXiv:2207.11274, https://arxiv.org/abs/2207.11274. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Papers.arxiv_2207_11274.Defs
public import Papers.arxiv_2207_11274.CalculusHelpers
public import Papers.arxiv_2207_11274.EigenstateDerivatives
public import Papers.arxiv_2207_11274.MainTheorems

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses and Formalization-Note Counterexamples

This module provides:
1. **Non-degenerate intended-domain witnesses** on `EuclideanSpace ℝ (Fin 2)` and
   `EuclideanSpace ℂ (Fin 2)` showing that the joint hypotheses of the paper's headline results
   (`theorem_1_coord`, `theorem_1_variational_energy`, `lemma_1`, `corollary_1_coord`,
   `lemma_2_real_overlap_gauge`, `second_order_energy_deriv_coord`) are jointly satisfiable on
   genuinely multi-coordinate, non-constant, non-degenerate quantum Hamiltonians and parameterized
   unitary circuits—including a complex 2D Hamiltonian where the 1-parameter circuit strictly
   cannot prepare the exact ground state (`E_tilde > E₀` off-axis), yet matches all energy
   derivatives up to order 2 (`∂_y^2 E₀(0) = ∂_y^2 E_tilde(0) = -2 ≠ 0`).
2. **Compiling counterexample theorems** for the four repairable source discrepancies documented
   in `Papers/arxiv_2207_11274/README.md` (`## Formalization Notes`):
   - `counterexample_lemma_2_phase_ambiguity` (`main.tex:490-492`)
   - `counterexample_appendix_b_berry_curvature` (`main.tex:579-583`)
   - `counterexample_appendix_a_braket_order` (`main.tex:505` vs `main.tex:583`)
   - `counterexample_lemma_1_proof_factor_two` (`main.tex:471`)
-/

open scoped ContDiff Topology ComplexInnerProductSpace

namespace Papers.arxiv_2207_11274

public section

section QubitPrimitives

/-- One-qubit Hilbert space `ℂ²` equipped with the standard Euclidean inner product. -/
abbrev QubitSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Construct a vector `(z₀, z₁) ∈ QubitSpace`. -/
noncomputable def qubitVec (z₀ z₁ : ℂ) : QubitSpace :=
  WithLp.toLp 2 ![z₀, z₁]

/-- Computational basis state `|0⟩ = (1, 0) ∈ QubitSpace`. -/
noncomputable def ket0 : QubitSpace := qubitVec 1 0

/-- Computational basis state `|1⟩ = (0, 1) ∈ QubitSpace`. -/
noncomputable def ket1 : QubitSpace := qubitVec 0 1

private noncomputable def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma coordProj_apply (i : Fin 2) (R : EuclideanSpace ℝ (Fin 2)) :
    coordProj i R = R i := rfl

private lemma qubitVec_apply_zero (z₀ z₁ : ℂ) : qubitVec z₀ z₁ 0 = z₀ := rfl

private lemma qubitVec_apply_one (z₀ z₁ : ℂ) : qubitVec z₀ z₁ 1 = z₁ := rfl

private lemma inner_qubitVec (a₀ a₁ b₀ b₁ : ℂ) :
    inner ℂ (qubitVec a₀ a₁) (qubitVec b₀ b₁) =
      starRingEnd ℂ a₀ * b₀ + starRingEnd ℂ a₁ * b₁ := by
  simp [qubitVec, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_qubitVec_sq (z₀ z₁ : ℂ) :
    ‖qubitVec z₀ z₁‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma norm_qubitVec_real (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ‖qubitVec (a : ℂ) (b : ℂ)‖ = 1 := by
  have hsq : ‖qubitVec (a : ℂ) (b : ℂ)‖ ^ 2 = 1 := by
    rw [norm_qubitVec_sq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, h]
  nlinarith [norm_nonneg (qubitVec (a : ℂ) (b : ℂ))]

/-- Pauli `σ_z` operator on `QubitSpace`: `(z₀, z₁) ↦ (z₀, -z₁)`. -/
noncomputable def pauliZ : QubitSpace →L[ℂ] QubitSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ qubitVec (v 0) (-v 1)
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp [qubitVec_apply_zero]
        · simp [qubitVec_apply_one]; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one] }

/-- Pauli `σ_x` operator on `QubitSpace`: `(z₀, z₁) ↦ (z₁, z₀)`. -/
noncomputable def pauliX : QubitSpace →L[ℂ] QubitSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ qubitVec (v 1) (v 0)
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one] }

/-- Pauli `σ_y` operator on `QubitSpace`: `(z₀, z₁) ↦ (-i z₁, i z₀)`. -/
noncomputable def pauliY : QubitSpace →L[ℂ] QubitSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ qubitVec (-Complex.I * v 1) (Complex.I * v 0)
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one, mul_add]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one] <;> ring }

private lemma pauliZ_apply (v : QubitSpace) : pauliZ v = qubitVec (v 0) (-v 1) := rfl

private lemma pauliX_apply (v : QubitSpace) : pauliX v = qubitVec (v 1) (v 0) := rfl

private lemma pauliY_apply (v : QubitSpace) :
    pauliY v = qubitVec (-Complex.I * v 1) (Complex.I * v 0) := rfl

private lemma isSelfAdjoint_pauliZ : IsSelfAdjoint pauliZ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, pauliZ_apply, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_two, qubitVec_apply_zero, qubitVec_apply_one, map_neg]
  ring

private lemma isSelfAdjoint_pauliX : IsSelfAdjoint pauliX := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, pauliX_apply, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_two, qubitVec_apply_zero, qubitVec_apply_one]
  ring

private lemma isSelfAdjoint_pauliY : IsSelfAdjoint pauliY := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, pauliY_apply, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_two, qubitVec_apply_zero, qubitVec_apply_one, map_mul, map_neg, Complex.conj_I]
  ring

private lemma isSelfAdjoint_real_smul {A : QubitSpace →L[ℂ] QubitSpace} (r : ℝ)
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (r • A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hA ⊢
  intro u v
  simp only [ContinuousLinearMap.coe_coe, smul_apply, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  exact congrArg ((r : ℂ) * ·) (hA u v)

/-- Real `R_y(2θ)` rotation gate on `QubitSpace`:
`rotY θ (z₀, z₁) = (cos θ · z₀ - sin θ · z₁, sin θ · z₀ + cos θ · z₁)`. -/
noncomputable def rotY (θ : ℝ) : QubitSpace →L[ℂ] QubitSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        qubitVec ((Real.cos θ : ℂ) * v 0 - (Real.sin θ : ℂ) * v 1)
          ((Real.sin θ : ℂ) * v 0 + (Real.cos θ : ℂ) * v 1)
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one] <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one] <;> ring }

private lemma rotY_ket0 (θ : ℝ) :
    circuitState rotY ket0 θ = qubitVec (Real.cos θ : ℂ) (Real.sin θ : ℂ) := by
  rw [circuitState_eq]
  ext i; fin_cases i <;> simp [rotY, ket0, qubitVec_apply_zero, qubitVec_apply_one]

/-- Every rotation gate `rotY θ` is unitary on `QubitSpace`. -/
theorem rotY_mem_unitary (θ : ℝ) : rotY θ ∈ unitary (QubitSpace →L[ℂ] QubitSpace) := by
  have hadj : ContinuousLinearMap.adjoint (rotY θ) = rotY (-θ) := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp only [rotY, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, qubitVec_apply_zero,
      qubitVec_apply_one, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, map_sub, map_add,
      map_mul, map_neg, Complex.conj_ofReal]
    ring
  have hmul : ∀ φ : ℝ, rotY φ * rotY (-φ) = 1 := fun φ ↦ by
    ext v i
    fin_cases i
    · change (Real.cos φ : ℂ) * ((Real.cos (-φ) : ℂ) * v 0 - (Real.sin (-φ) : ℂ) * v 1) -
          (Real.sin φ : ℂ) * ((Real.sin (-φ) : ℂ) * v 0 + (Real.cos (-φ) : ℂ) * v 1) = v 0
      rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq φ
      linear_combination v 0 * hcs
    · change (Real.sin φ : ℂ) * ((Real.cos (-φ) : ℂ) * v 0 - (Real.sin (-φ) : ℂ) * v 1) +
          (Real.cos φ : ℂ) * ((Real.sin (-φ) : ℂ) * v 0 + (Real.cos (-φ) : ℂ) * v 1) = v 1
      rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq φ
      linear_combination v 1 * hcs
  refine ⟨?_, ?_⟩
  · change ContinuousLinearMap.adjoint (rotY θ) * rotY θ = 1
    rw [hadj]
    simpa [neg_neg] using hmul (-θ)
  · change rotY θ * ContinuousLinearMap.adjoint (rotY θ) = 1
    rw [hadj]
    exact hmul θ

private lemma contDiff_qubitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ qubitVec (f x) (g x)) := by
  have heq : (fun x ↦ qubitVec (f x) (g x)) =
      fun x ↦ f x • ket0 + g x • ket1 := by
    funext x
    ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one, ket0, ket1]
  rw [heq]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma isSimpleEigenvalueAt_neg_pauliZ :
    IsSimpleEigenvalueAt (-pauliZ) ket0 (-1) := by
  rw [isSimpleEigenvalueAt_iff]
  refine ⟨?_, ?_⟩
  · rw [isEigenstateAt_iff]
    refine ⟨norm_qubitVec_real 1 0 (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [pauliZ_apply, ket0, qubitVec_apply_zero, qubitVec_apply_one]
  · intro w hw horth
    have hw0 : w 0 = 0 := by
      simpa [ket0, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, qubitVec_apply_zero,
        qubitVec_apply_one] using horth
    have hw1 : w 1 = 0 := by
      have h1 := congrArg (fun u : QubitSpace ↦ u 1) hw
      change -(-(w 1)) = ((-1 : ℝ) : ℂ) * w 1 at h1
      norm_num at h1
      have : (2 : ℂ) * w 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    ext i; fin_cases i <;> simp [hw0, hw1]

private lemma isSimpleEigenvalueAt_pos_pauliZ :
    IsSimpleEigenvalueAt pauliZ ket0 1 := by
  rw [isSimpleEigenvalueAt_iff]
  refine ⟨?_, ?_⟩
  · rw [isEigenstateAt_iff]
    refine ⟨norm_qubitVec_real 1 0 (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [pauliZ_apply, ket0, qubitVec_apply_zero, qubitVec_apply_one]
  · intro w hw horth
    have hw0 : w 0 = 0 := by
      simpa [ket0, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, qubitVec_apply_zero,
        qubitVec_apply_one] using horth
    have hw1 : w 1 = 0 := by
      have h1 := congrArg (fun u : QubitSpace ↦ u 1) hw
      change -(w 1) = ((1 : ℝ) : ℂ) * w 1 at h1
      norm_num at h1
      have : (2 : ℂ) * w 1 = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    ext i; fin_cases i <;> simp [hw0, hw1]

/-- Standard orthonormal eigenbasis `(ket0, ket1)` of `QubitSpace`. -/
private noncomputable def stdQubitBasis : OrthonormalBasis (Fin 2) ℂ QubitSpace :=
  EuclideanSpace.basisFun (Fin 2) ℂ

private lemma stdQubitBasis_zero : stdQubitBasis 0 = ket0 := by
  ext i; fin_cases i <;>
    simp [stdQubitBasis, ket0, qubitVec_apply_zero, qubitVec_apply_one,
      EuclideanSpace.basisFun_apply]

private lemma stdQubitBasis_one : stdQubitBasis 1 = ket1 := by
  ext i; fin_cases i <;>
    simp [stdQubitBasis, ket1, qubitVec_apply_zero, qubitVec_apply_one,
      EuclideanSpace.basisFun_apply]

end QubitPrimitives

section NonDegenerateWitnesses

/-- Non-degenerate 2D complex Hamiltonian witness:
`H_witness(x, y) = -(1 + y^2) (cos x · cos(y^2) · σ_z + sin x · cos(y^2) · σ_x + sin(y^2) · σ_y)`.
Its exact ground energy is `E₀(x, y) = -(1 + y^2)` (nonzero second derivative `-2` along `y`),
while its first-order Taylor expansion at `0` is `H₁(x, y) = -σ_z - x σ_x`, whose exact ground
state is prepared by the 1-parameter real rotation circuit `rotY`. For `y ≠ 0`, `rotY` strictly
cannot prepare the complex exact ground state (`E_tilde(x, y) = -(1 + y^2) cos(y^2) > E₀(x, y)`),
yet all energy derivatives up to order 2 match at `0` by `theorem_1_variational_energy`. -/
noncomputable def witnessComplexHamiltonian (R : EuclideanSpace ℝ (Fin 2)) :
    QubitSpace →L[ℂ] QubitSpace :=
  let x : ℝ := R 0
  let y : ℝ := R 1
  (-(1 + y ^ 2) * (Real.cos x * Real.cos (y ^ 2))) • pauliZ +
    (-(1 + y ^ 2) * (Real.sin x * Real.cos (y ^ 2))) • pauliX +
    (-(1 + y ^ 2) * Real.sin (y ^ 2)) • pauliY

/-- Exact smooth normalized ground state of `witnessComplexHamiltonian`. -/
noncomputable def witnessComplexGroundState (R : EuclideanSpace ℝ (Fin 2)) : QubitSpace :=
  let x : ℝ := R 0
  let y : ℝ := R 1
  qubitVec
    ((Real.cos (x / 2) * Real.cos (y ^ 2 / 2) : ℝ) -
      Complex.I * (Real.sin (x / 2) * Real.sin (y ^ 2 / 2) : ℝ))
    ((Real.sin (x / 2) * Real.cos (y ^ 2 / 2) : ℝ) +
      Complex.I * (Real.cos (x / 2) * Real.sin (y ^ 2 / 2) : ℝ))

/-- Exact smooth normalized ground state of the first-order Taylor Hamiltonian
`H₁(x, y) = -σ_z - x σ_x` at `R₀ = 0`. -/
noncomputable def witnessTaylorGroundState (R : EuclideanSpace ℝ (Fin 2)) : QubitSpace :=
  qubitVec (Real.cos (Real.arctan (R 0) / 2) : ℂ) (Real.sin (Real.arctan (R 0) / 2) : ℂ)

/-- Non-degenerate 2D real Hamiltonian witness for `theorem_1_coord` (order `n = 2`):
`H_real(x, y) = -(1 + y^2) (cos(x + y^2) σ_z + sin(x + y^2) σ_x)`. -/
noncomputable def witnessRealHamiltonian (R : EuclideanSpace ℝ (Fin 2)) :
    QubitSpace →L[ℂ] QubitSpace :=
  let x : ℝ := R 0
  let y : ℝ := R 1
  (-(1 + y ^ 2) * Real.cos (x + y ^ 2)) • pauliZ +
    (-(1 + y ^ 2) * Real.sin (x + y ^ 2)) • pauliX

/-- Exact smooth normalized ground state of `witnessRealHamiltonian`. -/
noncomputable def witnessRealGroundState (R : EuclideanSpace ℝ (Fin 2)) : QubitSpace :=
  qubitVec (Real.cos ((R 0 + R 1 ^ 2) / 2) : ℂ) (Real.sin ((R 0 + R 1 ^ 2) / 2) : ℂ)

private lemma witnessRealHamiltonian_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) witnessRealHamiltonian := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0) :=
    (coordProj 0).contDiff
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 1) :=
    (coordProj 1).contDiff
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ -(1 + R 1 ^ 2)) :=
    (contDiff_const.add (hy.pow 2)).neg
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0 + R 1 ^ 2) :=
    hx.add (hy.pow 2)
  exact ((ha.mul (Real.contDiff_cos.comp harg)).smul contDiff_const).add
    ((ha.mul (Real.contDiff_sin.comp harg)).smul contDiff_const)

private lemma witnessComplexHamiltonian_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) witnessComplexHamiltonian := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0) :=
    (coordProj 0).contDiff
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 1) :=
    (coordProj 1).contDiff
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ -(1 + R 1 ^ 2)) :=
    (contDiff_const.add (hy.pow 2)).neg
  have hcx : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (R 0)) :=
    Real.contDiff_cos.comp hx
  have hsx : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (R 0)) :=
    Real.contDiff_sin.comp hx
  have hcy2 : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (R 1 ^ 2)) :=
    Real.contDiff_cos.comp (hy.pow 2)
  have hsy2 : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (R 1 ^ 2)) :=
    Real.contDiff_sin.comp (hy.pow 2)
  exact (((ha.mul (hcx.mul hcy2)).smul contDiff_const).add
    ((ha.mul (hsx.mul hcy2)).smul contDiff_const)).add
    ((ha.mul hsy2).smul contDiff_const)

private lemma witnessTaylorGroundState_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) witnessTaylorGroundState := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0) :=
    (coordProj 0).contDiff
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (R 0) / 2) :=
    (Real.contDiff_arctan.comp hx).div_const 2
  exact contDiff_qubitVec
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp harg))
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp harg))

private lemma taylor1_pauli_eq {H : EuclideanSpace ℝ (Fin 2) → QubitSpace →L[ℂ] QubitSpace}
    (hH0 : H 0 = -pauliZ)
    (hHf : HasFDerivAt H ((-(coordProj 0)).smulRight pauliX) 0)
    (R : EuclideanSpace ℝ (Fin 2)) :
    taylorHamiltonian H 0 1 R = (-1 : ℝ) • pauliZ + (-R 0) • pauliX := by
  rw [taylorHamiltonian_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hH0, hHf.fderiv, sub_zero,
    ContinuousLinearMap.smulRight_apply, neg_apply, coordProj_apply, neg_smul]

private lemma witnessTaylorGroundState_eigen (R : EuclideanSpace ℝ (Fin 2)) :
    IsEigenstateAt ((-1 : ℝ) • pauliZ + (-R 0) • pauliX)
      (witnessTaylorGroundState R) (-Real.sqrt (1 + R 0 ^ 2)) := by
  rw [isEigenstateAt_iff]
  set x : ℝ := R 0
  set α : ℝ := Real.arctan x / 2
  have h2α : 2 * α = Real.arctan x := by dsimp only [α]; ring
  have hcos2 : Real.cos (2 * α) = (Real.sqrt (1 + x ^ 2))⁻¹ := by
    rw [h2α, Real.cos_arctan, one_div]
  have hsin2 : Real.sin (2 * α) = x * (Real.sqrt (1 + x ^ 2))⁻¹ := by
    rw [h2α, Real.sin_arctan, div_eq_mul_inv]
  have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt (1 + x ^ 2) * Real.cos (2 * α) = 1 := by
    rw [hcos2, mul_inv_cancel₀ hsq_pos.ne']
  have h2 : Real.sqrt (1 + x ^ 2) * Real.sin (2 * α) = x := by
    rw [hsin2, mul_left_comm, mul_inv_cancel₀ hsq_pos.ne', mul_one]
  refine ⟨norm_qubitVec_real _ _ (Real.cos_sq_add_sin_sq α), ?_⟩
  ext i
  fin_cases i
  · change ((-1 : ℝ) : ℂ) * (Real.cos α : ℂ) + (-x : ℝ) * (Real.sin α : ℂ) =
        ((-Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ)
    have hre : (-1 : ℝ) * Real.cos α + -x * Real.sin α = -Real.sqrt (1 + x ^ 2) * Real.cos α := by
      have hc : Real.cos (2 * α) * Real.cos α + Real.sin (2 * α) * Real.sin α = Real.cos α := by
        rw [← Real.cos_sub]; ring_nf
      calc (-1 : ℝ) * Real.cos α + -x * Real.sin α
          = -(Real.sqrt (1 + x ^ 2) * Real.cos (2 * α) * Real.cos α +
              Real.sqrt (1 + x ^ 2) * Real.sin (2 * α) * Real.sin α) := by rw [h1, h2]; ring
        _ = -Real.sqrt (1 + x ^ 2) *
              (Real.cos (2 * α) * Real.cos α + Real.sin (2 * α) * Real.sin α) := by ring
        _ = -Real.sqrt (1 + x ^ 2) * Real.cos α := by rw [hc]
    exact_mod_cast hre
  · change ((-1 : ℝ) : ℂ) * -(Real.sin α : ℂ) + (-x : ℝ) * (Real.cos α : ℂ) =
        ((-Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) * (Real.sin α : ℂ)
    have hre : (-1 : ℝ) * -Real.sin α + -x * Real.cos α = -Real.sqrt (1 + x ^ 2) * Real.sin α := by
      have hs : Real.sin (2 * α) * Real.cos α - Real.cos (2 * α) * Real.sin α = Real.sin α := by
        rw [← Real.sin_sub]; ring_nf
      calc (-1 : ℝ) * -Real.sin α + -x * Real.cos α
          = -(Real.sqrt (1 + x ^ 2) * Real.sin (2 * α) * Real.cos α -
              Real.sqrt (1 + x ^ 2) * Real.cos (2 * α) * Real.sin α) := by rw [h1, h2]; ring
        _ = -Real.sqrt (1 + x ^ 2) *
              (Real.sin (2 * α) * Real.cos α - Real.cos (2 * α) * Real.sin α) := by ring
        _ = -Real.sqrt (1 + x ^ 2) * Real.sin α := by rw [hs]
    exact_mod_cast hre

private lemma hasFDerivAt_zero_add_sq :
    HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 1 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  have h := (hasDerivAt_pow 2 ((0 : EuclideanSpace ℝ (Fin 2)) 1)).comp_hasFDerivAt 0
    (coordProj 1).hasFDerivAt
  have heq : (((2 : ℕ) : ℝ) * ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ (2 - 1)) • coordProj 1 =
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    ext v; simp
  rw [heq] at h
  exact h

private lemma hasFDerivAt_neg_one_add_sq :
    HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ -(1 + R 1 ^ 2))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  have h := ((hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).add
    hasFDerivAt_zero_add_sq).neg
  rw [add_zero, neg_zero] at h
  exact h

private lemma witnessRealHamiltonian_fderiv :
    HasFDerivAt witnessRealHamiltonian ((-(coordProj 0)).smulRight pauliX) 0 := by
  have hpx : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0) (coordProj 0) 0 :=
    (coordProj 0).hasFDerivAt
  have harg : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0 + R 1 ^ 2) (coordProj 0) 0 := by
    have h := hpx.add hasFDerivAt_zero_add_sq
    rw [add_zero] at h
    exact h
  have hcos : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (R 0 + R 1 ^ 2))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := (Real.hasDerivAt_cos (0 + 0 ^ 2)).comp_hasFDerivAt 0 harg
    have heq : (-Real.sin (0 + 0 ^ 2)) • coordProj 0 = (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext v; simp
    rw [heq] at h
    exact h
  have hsin : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (R 0 + R 1 ^ 2))
      (coordProj 0) 0 := by
    have h := (Real.hasDerivAt_sin (0 + 0 ^ 2)).comp_hasFDerivAt 0 harg
    have heq : (Real.cos (0 + 0 ^ 2)) • coordProj 0 = coordProj 0 := by
      ext v; simp
    rw [heq] at h
    exact h
  have hc1 : HasFDerivAt
      (fun R : EuclideanSpace ℝ (Fin 2) ↦ -(1 + R 1 ^ 2) * Real.cos (R 0 + R 1 ^ 2))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := hasFDerivAt_neg_one_add_sq.mul hcos
    rw [smul_zero, smul_zero, add_zero] at h
    exact h
  have hc2 : HasFDerivAt
      (fun R : EuclideanSpace ℝ (Fin 2) ↦ -(1 + R 1 ^ 2) * Real.sin (R 0 + R 1 ^ 2))
      (-(coordProj 0)) 0 := by
    have h := hasFDerivAt_neg_one_add_sq.mul hsin
    have heq : (-(1 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2)) • coordProj 0 +
        Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) •
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = -(coordProj 0) := by
      ext v; simp
    rw [heq] at h
    exact h
  have htot := (hc1.smul_const pauliZ).add (hc2.smul_const pauliX)
  rw [ContinuousLinearMap.zero_smulRight, zero_add] at htot
  exact htot

private lemma witnessComplexHamiltonian_fderiv :
    HasFDerivAt witnessComplexHamiltonian ((-(coordProj 0)).smulRight pauliX) 0 := by
  have hpx : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0) (coordProj 0) 0 :=
    (coordProj 0).hasFDerivAt
  have hcx : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (R 0))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := (Real.hasDerivAt_cos 0).comp_hasFDerivAt 0 hpx
    have heq : (-Real.sin 0) • coordProj 0 = (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext v; simp
    rw [heq] at h
    exact h
  have hsx : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (R 0)) (coordProj 0) 0 := by
    have h := (Real.hasDerivAt_sin 0).comp_hasFDerivAt 0 hpx
    have heq : (Real.cos 0) • coordProj 0 = coordProj 0 := by
      ext v; simp
    rw [heq] at h
    exact h
  have hcy2 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (R 1 ^ 2))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := (Real.hasDerivAt_cos (0 ^ 2)).comp_hasFDerivAt 0 hasFDerivAt_zero_add_sq
    rw [smul_zero] at h
    exact h
  have hsy2 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (R 1 ^ 2))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := (Real.hasDerivAt_sin (0 ^ 2)).comp_hasFDerivAt 0 hasFDerivAt_zero_add_sq
    rw [smul_zero] at h
    exact h
  have hprod1 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (R 0) * Real.cos (R 1 ^ 2))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := hcx.mul hcy2
    rw [smul_zero, smul_zero, add_zero] at h
    exact h
  have hprod2 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (R 0) * Real.cos (R 1 ^ 2))
      (coordProj 0) 0 := by
    have h := hsx.mul hcy2
    have heq : Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 0) •
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) • coordProj 0 = coordProj 0 := by
      ext v; simp
    rw [heq] at h
    exact h
  have hc1 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦
      -(1 + R 1 ^ 2) * (Real.cos (R 0) * Real.cos (R 1 ^ 2)))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := hasFDerivAt_neg_one_add_sq.mul hprod1
    rw [smul_zero, smul_zero, add_zero] at h
    exact h
  have hc2 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦
      -(1 + R 1 ^ 2) * (Real.sin (R 0) * Real.cos (R 1 ^ 2))) (-(coordProj 0)) 0 := by
    have h := hasFDerivAt_neg_one_add_sq.mul hprod2
    have heq : (-(1 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2)) • coordProj 0 +
        (Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 0) *
          Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2)) •
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = -(coordProj 0) := by
      ext v; simp
    rw [heq] at h
    exact h
  have hc3 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦
      -(1 + R 1 ^ 2) * Real.sin (R 1 ^ 2)) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := hasFDerivAt_neg_one_add_sq.mul hsy2
    rw [smul_zero, smul_zero, add_zero] at h
    exact h
  have htot := ((hc1.smul_const pauliZ).add (hc2.smul_const pauliX)).add (hc3.smul_const pauliY)
  rw [ContinuousLinearMap.zero_smulRight, ContinuousLinearMap.zero_smulRight,
    zero_add, add_zero] at htot
  exact htot

/-- **Non-degenerate intended-domain joint-hypothesis witness for `theorem_1_coord`, `lemma_1`,
`corollary_1_coord`, `lemma_2_real_overlap_gauge`, and `second_order_energy_deriv_coord`** on
`EuclideanSpace ℝ (Fin 2)` and `QubitSpace` (`n = 2`), demonstrating non-vacuity on a genuinely
2D-parameter-dependent Hamiltonian with `H ≠ taylorHamiltonian H 0 1`, `ψ₀ ≠ φ₀`, and nonzero
second energy derivative `∂²E₀/∂y²(0) = -2 ≠ 0`. -/
theorem witness_theorem_1_coord_nondegenerate :
    let H := witnessRealHamiltonian
    let ψ₀ := witnessRealGroundState
    let φ₀ := witnessTaylorGroundState
    let E₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun R ↦ -(1 + R 1 ^ 2)
    let θ_opt : EuclideanSpace ℝ (Fin 2) → ℝ := fun R ↦ (R 0 + R 1 ^ 2) / 2
    let R₀ : EuclideanSpace ℝ (Fin 2) := 0
    (∀ p ≤ 2, ∀ j : Fin p → Fin 2,
      coordPartialDeriv E₀ j R₀ =
        coordPartialDeriv (energyExpectation H (fun R ↦ circuitState rotY ket0 (θ_opt R))) j R₀) ∧
    coordPartialDeriv E₀ ![1, 1] R₀ = -2 ∧
    H (WithLp.toLp 2 ![0, 1]) ≠ taylorHamiltonian H R₀ 1 (WithLp.toLp 2 ![0, 1]) ∧
    ψ₀ (WithLp.toLp 2 ![0, 1]) ≠ φ₀ (WithLp.toLp 2 ![0, 1]) := by
  intro H ψ₀ φ₀ E₀ θ_opt R₀
  let E_taylor : EuclideanSpace ℝ (Fin 2) → ℝ := fun R ↦ -Real.sqrt (1 + R 0 ^ 2)
  have hH_cd : ContDiffAt ℝ (2 : ℕ) H R₀ :=
    witnessRealHamiltonian_contDiff.contDiffAt.of_le (by simp)
  have hψ₀_cd : ContDiffAt ℝ (2 : ℕ) ψ₀ R₀ := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ (R 0 + R 1 ^ 2) / 2) :=
      ((coordProj 0).contDiff.add ((coordProj 1).contDiff.pow 2)).div_const 2
    exact (contDiff_qubitVec
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp harg))
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp harg))).contDiffAt.of_le (by simp)
  have hφ₀_cd : ContDiffAt ℝ (2 - 1 : ℕ) φ₀ R₀ :=
    witnessTaylorGroundState_contDiff.contDiffAt.of_le (by simp)
  have hE₀_cd : ContDiffAt ℝ (2 - 1 : ℕ) E₀ R₀ := by
    have h : ContDiff ℝ (⊤ : ℕ∞) E₀ :=
      (contDiff_const.add ((coordProj 1).contDiff.pow 2)).neg
    exact h.contDiffAt.of_le (by simp)
  have hEt_cd : ContDiffAt ℝ (2 - 1 : ℕ) E_taylor R₀ := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ 1 + R 0 ^ 2) :=
      contDiff_const.add ((coordProj 0).contDiff.pow 2)
    have harg : ContDiffAt ℝ (2 - 1 : ℕ) (fun R : EuclideanSpace ℝ (Fin 2) ↦ 1 + R 0 ^ 2) R₀ :=
      h0.contDiffAt.of_le (by simp)
    have hpos : (1 : ℝ) + R₀ 0 ^ 2 ≠ 0 := by norm_num [R₀]
    exact (ContDiffAt.sqrt harg hpos).neg
  have hcirc_eq : (fun R ↦ circuitState rotY ket0 (θ_opt R)) = ψ₀ :=
    funext fun R ↦ rotY_ket0 (θ_opt R)
  have hH0 : H R₀ = -pauliZ := by
    simp [H, witnessRealHamiltonian, R₀]
  have hψ₀0 : ψ₀ R₀ = ket0 := by
    ext i; fin_cases i <;>
      simp [ψ₀, witnessRealGroundState, R₀, ket0, qubitVec_apply_zero, qubitVec_apply_one]
  have hE₀0 : E₀ R₀ = -1 := by simp [E₀, R₀]
  have hHsa : IsSelfAdjoint (H R₀) := by rw [hH0]; exact isSelfAdjoint_pauliZ.neg
  have hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀) := by
    rw [hH0, hψ₀0, hE₀0]; exact isSimpleEigenvalueAt_neg_pauliZ
  have heig₀ : ∀ᶠ R in 𝓝 R₀, IsEigenstateAt (H R) (ψ₀ R) (E₀ R) := by
    refine Filter.Eventually.of_forall fun R ↦ ?_
    rw [isEigenstateAt_iff]
    set α : ℝ := (R 0 + R 1 ^ 2) / 2
    have h2α : 2 * α = R 0 + R 1 ^ 2 := by dsimp only [α]; ring
    refine ⟨norm_qubitVec_real _ _ (Real.cos_sq_add_sin_sq α), ?_⟩
    ext i; fin_cases i
    · change ((-(1 + R 1 ^ 2) * Real.cos (R 0 + R 1 ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ) +
          ((-(1 + R 1 ^ 2) * Real.sin (R 0 + R 1 ^ 2) : ℝ) : ℂ) * (Real.sin α : ℂ) =
          ((-(1 + R 1 ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ)
      have hre : (-(1 + R 1 ^ 2) * Real.cos (R 0 + R 1 ^ 2)) * Real.cos α +
          (-(1 + R 1 ^ 2) * Real.sin (R 0 + R 1 ^ 2)) * Real.sin α =
          -(1 + R 1 ^ 2) * Real.cos α := by
        have hc : Real.cos (2 * α) * Real.cos α + Real.sin (2 * α) * Real.sin α = Real.cos α := by
          rw [← Real.cos_sub]; ring_nf
        rw [← h2α]
        linear_combination -(1 + R 1 ^ 2) * hc
      exact_mod_cast hre
    · change ((-(1 + R 1 ^ 2) * Real.cos (R 0 + R 1 ^ 2) : ℝ) : ℂ) * -(Real.sin α : ℂ) +
          ((-(1 + R 1 ^ 2) * Real.sin (R 0 + R 1 ^ 2) : ℝ) : ℂ) * (Real.cos α : ℂ) =
          ((-(1 + R 1 ^ 2) : ℝ) : ℂ) * (Real.sin α : ℂ)
      have hre : (-(1 + R 1 ^ 2) * Real.cos (R 0 + R 1 ^ 2)) * -Real.sin α +
          (-(1 + R 1 ^ 2) * Real.sin (R 0 + R 1 ^ 2)) * Real.cos α =
          -(1 + R 1 ^ 2) * Real.sin α := by
        have hs : Real.sin (2 * α) * Real.cos α - Real.cos (2 * α) * Real.sin α = Real.sin α := by
          rw [← Real.sin_sub]; ring_nf
        rw [← h2α]
        linear_combination -(1 + R 1 ^ 2) * hs
      exact_mod_cast hre
  have htaylor_eq : ∀ R, taylorHamiltonian H R₀ 1 R = (-1 : ℝ) • pauliZ + (-R 0) • pauliX :=
    taylor1_pauli_eq hH0 witnessRealHamiltonian_fderiv
  have heigt : ∀ᶠ R in 𝓝 R₀,
      IsEigenstateAt (taylorHamiltonian H R₀ (2 - 1) R) (φ₀ R) (E_taylor R) :=
    Filter.Eventually.of_forall fun R ↦ by
      simpa only [Nat.reduceSub, htaylor_eq R] using witnessTaylorGroundState_eigen R
  have hφ0 : φ₀ R₀ = ψ₀ R₀ := by
    rw [hψ₀0]
    ext i; fin_cases i <;>
      simp [φ₀, witnessTaylorGroundState, R₀, ket0, qubitVec_apply_zero, qubitVec_apply_one]
  have hEt0 : E_taylor R₀ = E₀ R₀ := by simp [E_taylor, E₀, R₀]
  have hgauge₀ : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (ψ₀ R)) = 0 :=
    Filter.Eventually.of_forall fun R ↦ by
      rw [hψ₀0, ket0]
      dsimp only [ψ₀, witnessRealGroundState]
      rw [inner_qubitVec]
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero, Complex.ofReal_im]
  have hgauget : ∀ᶠ R in 𝓝 R₀, Complex.im (inner ℂ (ψ₀ R₀) (φ₀ R)) = 0 :=
    Filter.Eventually.of_forall fun R ↦ by
      rw [hψ₀0, ket0]
      dsimp only [φ₀, witnessTaylorGroundState]
      rw [inner_qubitVec]
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero, Complex.ofReal_im]
  have hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖circuitState rotY ket0 (θ_opt R)‖ = 1 :=
    Filter.Eventually.of_forall fun R ↦ by
      rw [rotY_ket0]; exact norm_qubitVec_real _ _ (Real.cos_sq_add_sin_sq _)
  have hprepare : ∃ δ > 0, ∀ R : EuclideanSpace ℝ (Fin 2), 0 < ‖R - R₀‖ → ‖R - R₀‖ < δ →
      (∃ θ : ℝ, circuitState rotY ket0 θ = φ₀ R) ∧
      (∀ θ : ℝ, ‖circuitState rotY ket0 (θ_opt R) - ψ₀ R‖ ≤
        ‖circuitState rotY ket0 θ - ψ₀ R‖) :=
    ⟨1, zero_lt_one, fun R _ _ ↦
      ⟨⟨Real.arctan (R 0) / 2, rotY_ket0 _⟩,
       fun θ ↦ by rw [show circuitState rotY ket0 (θ_opt R) = ψ₀ R from rotY_ket0 _, sub_self,
         norm_zero]; exact norm_nonneg _⟩⟩
  refine ⟨fun p hp j ↦ theorem_1_coord (by norm_num) (by norm_num)
      hH_cd hψ₀_cd hφ₀_cd hE₀_cd hEt_cd (hcirc_eq.symm ▸ hψ₀_cd) hHsa hsimple heig₀ heigt
      hφ0 hEt0 hgauge₀ hgauget hnorm_ψ hprepare hp j, ?_, ?_, ?_⟩
  · rw [coordPartialDeriv_eq_iteratedFDerivAlong]
    have hlist : (List.ofFn fun a : Fin 2 ↦ EuclideanSpace.single (![(1 : Fin 2), 1] a) (1 : ℝ)) =
        [EuclideanSpace.single (1 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
      simp [List.ofFn_succ]
    rw [hlist, TauCeti.iteratedFDerivAlong_cons_apply]
    have h1 : TauCeti.iteratedFDerivAlong ℝ [EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] E₀ =
        fun R ↦ -2 * R 1 := by
      funext R
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
      have hd : HasFDerivAt E₀ (-(2 * R 1) • coordProj 1) R := by
        have h := ((hasFDerivAt_const (1 : ℝ) R).add
          ((hasDerivAt_pow 2 (R 1)).comp_hasFDerivAt R (coordProj 1).hasFDerivAt)).neg
        have heq : -((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            (((2 : ℕ) : ℝ) * R 1 ^ (2 - 1)) • coordProj 1) = -(2 * R 1) • coordProj 1 := by
          ext v; simp [neg_smul]
        rw [heq] at h
        exact h
      rw [hd.fderiv]
      simp [coordProj]
    rw [h1]
    have hd2 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) * coordProj 1 R)
        ((-2 : ℝ) • coordProj 1) R₀ :=
      ((coordProj 1).hasFDerivAt (x := R₀)).const_mul (-2 : ℝ)
    change fderiv ℝ (fun R : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) * coordProj 1 R) R₀ _ = _
    rw [hd2.fderiv]
    simp [coordProj]
  · intro heq
    have happ := congrArg (fun A : QubitSpace →L[ℂ] QubitSpace ↦ Complex.re ((A ket0) 1)) heq
    rw [htaylor_eq] at happ
    have hre_eq : -(1 + (1 : ℝ) ^ 2) * Real.sin (0 + 1 ^ 2) = -(0 : ℝ) := by
      have h1 : (Complex.sin 1).re = 0 := by
        simpa [H, witnessRealHamiltonian, pauliZ_apply, pauliX_apply, ket0, qubitVec_apply_zero,
          qubitVec_apply_one, Complex.real_smul] using happ
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sin, Complex.ofReal_re] at h1
      norm_num [h1]
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    norm_num at hre_eq
    linarith
  · intro heq
    have h1 := congrArg (fun u : QubitSpace ↦ Complex.re (u 1)) heq
    simp only [ψ₀, φ₀, witnessRealGroundState, witnessTaylorGroundState, qubitVec_apply_one,
      Complex.ofReal_re] at h1
    change Real.sin ((0 + (1 : ℝ) ^ 2) / 2) = Real.sin (Real.arctan 0 / 2) at h1
    have hpos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    norm_num [Real.arctan_zero] at h1
    linarith

/-- **Non-degenerate VQE energy-minimization witness for `theorem_1_variational_energy`** on
`witnessComplexHamiltonian` (`N = 2`, `n = 2`, `rotY` ansatz):
1. The exact ground state `witnessComplexGroundState` is genuinely complex for `y ≠ 0`, so the
   1-parameter real circuit `rotY` achieves
   `E_tilde(x, y) = -(1 + y^2) cos(y^2) > -(1 + y^2) = E₀(x, y)` strictly for `y ≠ 0` (the
   circuit cannot prepare the exact ground state).
2. Yet `rotY` prepares the exact ground state of `H₁(x, y) = -σ_z - x σ_x`, and
   `theorem_1_variational_energy` gives `iteratedFDeriv ℝ p E₀ 0 = iteratedFDeriv ℝ p E_tilde 0`
   for all `p ≤ 2` (with nonzero second derivative `-2`). -/
theorem witness_theorem_1_variational_nondegenerate :
    let H := witnessComplexHamiltonian
    let E₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun R ↦ -(1 + R 1 ^ 2)
    let θ_opt : EuclideanSpace ℝ (Fin 2) → ℝ := fun R ↦ R 0 / 2
    let E_tilde := energyExpectation H (fun R ↦ circuitState rotY ket0 (θ_opt R))
    let R₀ : EuclideanSpace ℝ (Fin 2) := 0
    (∀ p ≤ 2, iteratedFDeriv ℝ p E₀ R₀ = iteratedFDeriv ℝ p E_tilde R₀) ∧
    E₀ (WithLp.toLp 2 ![0, 1]) < E_tilde (WithLp.toLp 2 ![0, 1]) := by
  intro H E₀ θ_opt E_tilde R₀
  let ψ₀ := witnessComplexGroundState
  let φ₀ := witnessTaylorGroundState
  let E_taylor : EuclideanSpace ℝ (Fin 2) → ℝ := fun R ↦ -Real.sqrt (1 + R 0 ^ 2)
  have hEtilde_formula : ∀ R : EuclideanSpace ℝ (Fin 2), ∀ θ : ℝ,
      energyExpectation H (fun _ ↦ circuitState rotY ket0 θ) R =
        -(1 + R 1 ^ 2) * Real.cos (R 1 ^ 2) * Real.cos (2 * θ - R 0) := by
    intro R θ
    rw [energyExpectation_eq_re_inner, rotY_ket0]
    set x := R 0; set y := R 1
    dsimp only [H, witnessComplexHamiltonian]
    simp only [add_apply, smul_apply, pauliZ_apply, pauliX_apply, pauliY_apply,
      qubitVec_apply_zero, qubitVec_apply_one, inner_add_right, ← Complex.coe_smul,
      inner_smul_right, inner_qubitVec, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, zero_mul, mul_zero,
      sub_zero, add_zero]
    have hcos_sub : Real.cos (2 * θ - x) =
        Real.cos (2 * θ) * Real.cos x + Real.sin (2 * θ) * Real.sin x := Real.cos_sub _ _
    rw [hcos_sub, Real.cos_two_mul, Real.sin_two_mul]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination (1 + y ^ 2) * Real.cos (y ^ 2) * Real.cos x * hcs
  have hEtilde_eq : E_tilde = fun R ↦ -(1 + R 1 ^ 2) * Real.cos (R 1 ^ 2) := by
    funext R
    have h := hEtilde_formula R (θ_opt R)
    have hsub : 2 * θ_opt R - R 0 = 0 := by dsimp only [θ_opt]; ring
    rw [hsub, Real.cos_zero, mul_one] at h
    simpa [E_tilde, energyExpectation_eq_re_inner] using h
  have hH_cd : ContDiffAt ℝ (2 : ℕ) H R₀ :=
    witnessComplexHamiltonian_contDiff.contDiffAt.of_le (by simp)
  have hψ₀_cd : ContDiffAt ℝ (2 : ℕ) ψ₀ R₀ := by
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 0 / 2) :=
      (coordProj 0).contDiff.div_const 2
    have hy : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 1 ^ 2 / 2) :=
      ((coordProj 1).contDiff.pow 2).div_const 2
    have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦
        ((Real.cos (R 0 / 2) * Real.cos (R 1 ^ 2 / 2) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (R 0 / 2) * Real.sin (R 1 ^ 2 / 2) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp ((Real.contDiff_cos.comp hx).mul
        (Real.contDiff_cos.comp hy))).sub
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          ((Real.contDiff_sin.comp hx).mul (Real.contDiff_sin.comp hy))))
    have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦
        ((Real.sin (R 0 / 2) * Real.cos (R 1 ^ 2 / 2) : ℝ) : ℂ) +
          Complex.I * ((Real.cos (R 0 / 2) * Real.sin (R 1 ^ 2 / 2) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp ((Real.contDiff_sin.comp hx).mul
        (Real.contDiff_cos.comp hy))).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          ((Real.contDiff_cos.comp hx).mul (Real.contDiff_sin.comp hy))))
    exact (contDiff_qubitVec hc1 hc2).contDiffAt.of_le (by simp)
  have hφ₀_cd : ContDiffAt ℝ (2 : ℕ) φ₀ R₀ :=
    witnessTaylorGroundState_contDiff.contDiffAt.of_le (by simp)
  have hE₀_cd : ContDiffAt ℝ (2 : ℕ) E₀ R₀ := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) E₀ := (contDiff_const.add ((coordProj 1).contDiff.pow 2)).neg
    exact h0.contDiffAt.of_le (by simp)
  have hEt_cd : ContDiffAt ℝ (2 : ℕ) E_taylor R₀ := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ 1 + R 0 ^ 2) :=
      contDiff_const.add ((coordProj 0).contDiff.pow 2)
    have harg : ContDiffAt ℝ (2 : ℕ) (fun R : EuclideanSpace ℝ (Fin 2) ↦ 1 + R 0 ^ 2) R₀ :=
      h0.contDiffAt.of_le (by simp)
    have hpos : (1 : ℝ) + R₀ 0 ^ 2 ≠ 0 := by norm_num [R₀]
    exact (ContDiffAt.sqrt harg hpos).neg
  have hEtilde_cd : ContDiffAt ℝ (2 : ℕ) E_tilde R₀ := by
    rw [hEtilde_eq]
    have hy : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦ R 1) :=
      (coordProj 1).contDiff
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun R : EuclideanSpace ℝ (Fin 2) ↦
        -(1 + R 1 ^ 2) * Real.cos (R 1 ^ 2)) :=
      ((contDiff_const.add (hy.pow 2)).neg).mul (Real.contDiff_cos.comp (hy.pow 2))
    exact h0.contDiffAt.of_le (by simp)
  have hsa : ∀ᶠ R in 𝓝 R₀, IsSelfAdjoint (H R) :=
    Filter.Eventually.of_forall fun R ↦
      ((isSelfAdjoint_real_smul _ isSelfAdjoint_pauliZ).add
        (isSelfAdjoint_real_smul _ isSelfAdjoint_pauliX)).add
        (isSelfAdjoint_real_smul _ isSelfAdjoint_pauliY)
  have hH0 : H R₀ = -pauliZ := by simp [H, witnessComplexHamiltonian, R₀]
  have hψ₀0 : ψ₀ R₀ = ket0 := by
    ext i; fin_cases i <;>
      simp [ψ₀, witnessComplexGroundState, R₀, ket0, qubitVec_apply_zero, qubitVec_apply_one]
  have hE₀0 : E₀ R₀ = -1 := by simp [E₀, R₀]
  have hsimple : IsSimpleEigenvalueAt (H R₀) (ψ₀ R₀) (E₀ R₀) := by
    rw [hH0, hψ₀0, hE₀0]; exact isSimpleEigenvalueAt_neg_pauliZ
  have hground₀ : ∀ᶠ R in 𝓝 R₀, IsGroundStateAt (H R) (ψ₀ R) (E₀ R) := by
    refine Filter.Eventually.of_forall fun R ↦ ?_
    rw [isGroundStateAt_iff]
    set x := R 0; set y := R 1
    set a := Real.cos (x / 2); set b := Real.sin (x / 2)
    set c := Real.cos (y ^ 2 / 2); set d := Real.sin (y ^ 2 / 2)
    have hab : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq (x / 2)
    have hcd : c ^ 2 + d ^ 2 = 1 := Real.cos_sq_add_sin_sq (y ^ 2 / 2)
    have hcx : Real.cos x = a ^ 2 - b ^ 2 := by
      have := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this; nlinarith [hab]
    have hsx : Real.sin x = 2 * a * b := by
      have := Real.sin_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this; linarith
    have hcy : Real.cos (y ^ 2) = c ^ 2 - d ^ 2 := by
      have := Real.cos_two_mul (y ^ 2 / 2)
      rw [show 2 * (y ^ 2 / 2) = y ^ 2 by ring] at this; nlinarith [hcd]
    have hsy : Real.sin (y ^ 2) = 2 * c * d := by
      have := Real.sin_two_mul (y ^ 2 / 2)
      rw [show 2 * (y ^ 2 / 2) = y ^ 2 by ring] at this; linarith
    have heig : IsEigenstateAt (H R) (ψ₀ R) (E₀ R) := by
      rw [isEigenstateAt_iff]
      refine ⟨?_, ?_⟩
      · have hsq : ‖ψ₀ R‖ ^ 2 = 1 := by
          dsimp only [ψ₀, witnessComplexGroundState]
          rw [norm_qubitVec_sq]
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
            Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
            sub_zero, add_zero, one_mul, zero_sub]
          nlinarith [hab, hcd]
        nlinarith [norm_nonneg (ψ₀ R)]
      · have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
        have hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast hcd
        have hcxC : (Real.cos (R 0) : ℂ) = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 := by exact_mod_cast hcx
        have hsxC : (Real.sin (R 0) : ℂ) = 2 * (a : ℂ) * (b : ℂ) := by exact_mod_cast hsx
        have hcyC : (Real.cos (R 1 ^ 2) : ℂ) = (c : ℂ) ^ 2 - (d : ℂ) ^ 2 := by exact_mod_cast hcy
        have hsyC : (Real.sin (R 1 ^ 2) : ℂ) = 2 * (c : ℂ) * (d : ℂ) := by exact_mod_cast hsy
        ext i
        match i with
        | 0 =>
          simp only [H, witnessComplexHamiltonian, ψ₀, witnessComplexGroundState, E₀, add_apply,
            smul_apply, pauliZ_apply, pauliX_apply, pauliY_apply, qubitVec_apply_zero,
            qubitVec_apply_one, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
            Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_pow, hcxC, hsxC, hcyC, hsyC]
          linear_combination
            -(1 + (R 1 : ℂ) ^ 2) * ((c : ℂ) ^ 2 - (d : ℂ) ^ 2) *
              ((a : ℂ) * (c : ℂ) + Complex.I * (b : ℂ) * (d : ℂ)) * habC -
            (1 + (R 1 : ℂ) ^ 2) *
              ((a : ℂ) * (c : ℂ) - Complex.I * (b : ℂ) * (d : ℂ)) * hcdC +
            (1 + (R 1 : ℂ) ^ 2) * (2 * (a : ℂ) * (c : ℂ) * (d : ℂ) ^ 2) * Complex.I_sq
        | 1 =>
          simp only [H, witnessComplexHamiltonian, ψ₀, witnessComplexGroundState, E₀, add_apply,
            smul_apply, pauliZ_apply, pauliX_apply, pauliY_apply, qubitVec_apply_zero,
            qubitVec_apply_one, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
            Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_pow, hcxC, hsxC, hcyC, hsyC]
          linear_combination
            -(1 + (R 1 : ℂ) ^ 2) * ((c : ℂ) ^ 2 - (d : ℂ) ^ 2) *
              ((b : ℂ) * (c : ℂ) - Complex.I * (a : ℂ) * (d : ℂ)) * habC -
            (1 + (R 1 : ℂ) ^ 2) *
              ((b : ℂ) * (c : ℂ) + Complex.I * (a : ℂ) * (d : ℂ)) * hcdC +
            (1 + (R 1 : ℂ) ^ 2) * (2 * (b : ℂ) * (c : ℂ) * (d : ℂ) ^ 2) * Complex.I_sq
    refine ⟨heig, fun v hv ↦ ?_⟩
    have hnorm_H : ∀ u : QubitSpace, ‖H R u‖ = (1 + y ^ 2) * ‖u‖ := by
      intro u
      have hsq : ‖H R u‖ ^ 2 = ((1 + y ^ 2) * ‖u‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        set nx := Real.sin x * Real.cos (y ^ 2)
        set ny := Real.sin (y ^ 2)
        set nz := Real.cos x * Real.cos (y ^ 2)
        have hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 := by
          have h1 : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
          have h2 : Real.cos (y ^ 2) ^ 2 + Real.sin (y ^ 2) ^ 2 = 1 :=
            Real.cos_sq_add_sin_sq (y ^ 2)
          nlinarith [h1, h2]
        have hcalc : ∀ (p q r s : ℝ),
            ((-(1 + y ^ 2) * nz) * p + (-(1 + y ^ 2) * nx) * r + (-(1 + y ^ 2) * ny) * s) ^ 2 +
            ((-(1 + y ^ 2) * nz) * q + (-(1 + y ^ 2) * nx) * s - (-(1 + y ^ 2) * ny) * r) ^ 2 +
            ((-(1 + y ^ 2) * nz) * (-r) + (-(1 + y ^ 2) * nx) * p - (-(1 + y ^ 2) * ny) * q) ^ 2 +
            ((-(1 + y ^ 2) * nz) * (-s) + (-(1 + y ^ 2) * nx) * q + (-(1 + y ^ 2) * ny) * p) ^ 2 =
            (1 + y ^ 2) ^ 2 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
          intro p q r s
          linear_combination (1 + y ^ 2) ^ 2 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * hunit
        simp only [H, witnessComplexHamiltonian, add_apply, smul_apply, pauliZ_apply, pauliX_apply,
          pauliY_apply, qubitVec_apply_zero, qubitVec_apply_one, PiLp.add_apply, PiLp.smul_apply,
          Complex.real_smul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero,
          add_zero, one_mul]
        linear_combination hcalc (u 0).re (u 0).im (u 1).re (u 1).im
      have hnn : 0 ≤ (1 + y ^ 2) * ‖u‖ := mul_nonneg (by positivity) (norm_nonneg u)
      nlinarith [norm_nonneg (H R u), hnn]
    have hcs : |Complex.re (inner ℂ v (H R v))| ≤ 1 + y ^ 2 := by
      calc |Complex.re (inner ℂ v (H R v))|
          ≤ ‖inner ℂ v (H R v)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖v‖ * ‖H R v‖ := norm_inner_le_norm _ _
        _ = 1 + y ^ 2 := by rw [hnorm_H v, hv]; ring
    simp only [E₀, RCLike.re_to_complex]
    linarith [(abs_le.mp hcs).1]
  have htaylor_eq : ∀ R, taylorHamiltonian H R₀ 1 R = (-1 : ℝ) • pauliZ + (-R 0) • pauliX :=
    taylor1_pauli_eq hH0 witnessComplexHamiltonian_fderiv
  have heigt : ∀ᶠ R in 𝓝 R₀,
      IsEigenstateAt (taylorHamiltonian H R₀ (2 - 1) R) (φ₀ R) (E_taylor R) :=
    Filter.Eventually.of_forall fun R ↦ by
      simpa only [Nat.reduceSub, htaylor_eq R] using witnessTaylorGroundState_eigen R
  have hEt0 : E_taylor R₀ = E₀ R₀ := by simp [E_taylor, E₀, R₀]
  have hproj0 : rankOneProj (φ₀ R₀) = rankOneProj (ψ₀ R₀) := by
    have hφ0 : φ₀ R₀ = ket0 := by
      ext i; fin_cases i <;>
        simp [φ₀, witnessTaylorGroundState, R₀, ket0, qubitVec_apply_zero, qubitVec_apply_one]
    rw [hφ0, hψ₀0]
  have hnorm_ψ : ∀ᶠ R in 𝓝 R₀, ‖circuitState rotY ket0 (θ_opt R)‖ = 1 :=
    Filter.Eventually.of_forall fun R ↦ by
      rw [rotY_ket0]; exact norm_qubitVec_real _ _ (Real.cos_sq_add_sin_sq _)
  have hprepare : ∃ δ > 0, ∀ R : EuclideanSpace ℝ (Fin 2), 0 < ‖R - R₀‖ → ‖R - R₀‖ < δ →
      (∃ θ : ℝ, circuitState rotY ket0 θ = φ₀ R) ∧
      (∀ θ : ℝ, energyExpectation H (fun r ↦ circuitState rotY ket0 (θ_opt r)) R ≤
        energyExpectation H (fun _ ↦ circuitState rotY ket0 θ) R) := by
    refine ⟨1, zero_lt_one, fun R _ hlt ↦ ⟨⟨Real.arctan (R 0) / 2, rotY_ket0 _⟩, fun θ ↦ ?_⟩⟩
    have h1 : energyExpectation H (fun r ↦ circuitState rotY ket0 (θ_opt r)) R =
        -(1 + R 1 ^ 2) * Real.cos (R 1 ^ 2) := by
      simpa [E_tilde] using congrFun hEtilde_eq R
    rw [h1, hEtilde_formula R θ]
    have hy1 : |R 1| < 1 := by
      have hle : |R 1| ≤ ‖R‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le R (1 : Fin 2)
      have hnorm_lt : ‖R‖ < 1 := by simpa [R₀] using hlt
      linarith
    have hy2_lt : R 1 ^ 2 < Real.pi / 2 := by
      have : R 1 ^ 2 < 1 := by nlinarith [(abs_lt.mp hy1).1, (abs_lt.mp hy1).2]
      linarith [Real.pi_gt_three]
    have hcos_pos : 0 < Real.cos (R 1 ^ 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [sq_nonneg (R 1), Real.pi_gt_three], hy2_lt⟩
    have hcoeff_pos : 0 < (1 + R 1 ^ 2) * Real.cos (R 1 ^ 2) := by positivity
    have hcos_le : Real.cos (2 * θ - R 0) ≤ 1 := Real.cos_le_one _
    nlinarith
  refine ⟨fun p hp ↦ theorem_1_variational_energy (by norm_num)
      hH_cd hψ₀_cd hφ₀_cd hE₀_cd hEt_cd hEtilde_cd hsa hsimple hground₀ heigt hEt0 hproj0
      hnorm_ψ hprepare p hp, ?_⟩
  rw [hEtilde_eq]
  change -(1 + (1 : ℝ) ^ 2) < -(1 + (1 : ℝ) ^ 2) * Real.cos ((1 : ℝ) ^ 2)
  have hcos_lt : Real.cos 1 < 1 := by
    have hle : Real.cos 1 ≤ 1 := Real.cos_le_one 1
    have hne : Real.cos 1 ≠ 1 := by
      intro h
      have hsin0 : Real.sin 1 = 0 := by nlinarith [Real.cos_sq_add_sin_sq 1]
      have hsin_pos : 0 < Real.sin 1 :=
        Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
      linarith
    exact lt_of_le_of_ne hle hne
  norm_num
  linarith

end NonDegenerateWitnesses

section FormalizationNoteCounterexamples

/-- **Formalization Note 1 (`main.tex:490-492`, Lemma 2 global phase ambiguity)**:
even for the constant Hamiltonian `H(R) = H₁(R) = -σ_z` on `ℝ` with simple ground state
`ket0` at `R₀ = 0`, two smooth normalized ground-state branches `ψ₀(R) = ket0` and
`φ(R) = exp(i R) • ket0` agreeing at `R₀ = 0` (`φ 0 = ψ₀ 0`) have distinct first derivatives
at `0` (`0 ≠ i • ket0`). Hence Lemma 2 requires fixing a consistent phase gauge (as in
`lemma_2_real_overlap_gauge` / `lemma_2_parallel_transport_gauge`) or passing to gauge-invariant
eigenprojectors (`lemma_2_eigenprojector`). -/
theorem counterexample_lemma_2_phase_ambiguity :
    let H : ℝ → QubitSpace →L[ℂ] QubitSpace := fun _ ↦ -pauliZ
    let ψ₀ : ℝ → QubitSpace := fun _ ↦ ket0
    let φ : ℝ → QubitSpace := fun R ↦ Complex.exp (R * Complex.I) • ket0
    ContDiff ℝ (⊤ : ℕ∞) H ∧
    ContDiff ℝ (⊤ : ℕ∞) ψ₀ ∧
    ContDiff ℝ (⊤ : ℕ∞) φ ∧
    IsSimpleEigenvalueAt (H 0) (ψ₀ 0) (-1) ∧
    (∀ R : ℝ, IsEigenstateAt (H R) (ψ₀ R) (-1)) ∧
    (∀ R : ℝ, IsEigenstateAt (taylorHamiltonian H 0 1 R) (φ R) (-1)) ∧
    φ 0 = ψ₀ 0 ∧
    fderiv ℝ ψ₀ 0 1 ≠ fderiv ℝ φ 0 1 := by
  intro H ψ₀ φ
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_const
  have hψ₀_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := contDiff_const
  have hphase_cd : ContDiff ℝ (⊤ : ℕ∞) (fun R : ℝ ↦ Complex.exp (R * Complex.I)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hphase_cd.smul contDiff_const
  have htaylor : ∀ R : ℝ, taylorHamiltonian H 0 1 R = -pauliZ := fun R ↦ by
    rw [taylorHamiltonian_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp [H, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, fderiv_const_apply]
  have hnorm_exp : ∀ R : ℝ, ‖Complex.exp (R * Complex.I)‖ = 1 := fun R ↦
    Complex.norm_exp_ofReal_mul_I R
  refine ⟨hH_cd, hψ₀_cd, hφ_cd, isSimpleEigenvalueAt_neg_pauliZ,
    fun _ ↦ isSimpleEigenvalueAt_neg_pauliZ.isEigenstateAt,
    fun R ↦ by
      rw [htaylor R]
      exact isSimpleEigenvalueAt_neg_pauliZ.isEigenstateAt.smul_phase (hnorm_exp R),
    by simp [φ, ψ₀], ?_⟩
  have hd_ψ : fderiv ℝ ψ₀ 0 1 = 0 := by simp [ψ₀, fderiv_const_apply]
  have hd_φ : fderiv ℝ φ 0 1 = Complex.I • ket0 := by
    have h0 : HasDerivAt (fun R : ℝ ↦ (R : ℂ)) (1 : ℂ) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h1 : HasDerivAt (fun R : ℝ ↦ (R : ℂ) * Complex.I) Complex.I 0 := by
      simpa using h0.mul_const Complex.I
    have h2 : HasDerivAt (fun R : ℝ ↦ Complex.exp ((R : ℂ) * Complex.I)) Complex.I 0 := by
      simpa using h1.cexp
    have h3 : HasDerivAt φ (Complex.I • ket0) 0 := h2.smul_const ket0
    simpa using congrArg (fun T : ℝ →L[ℝ] QubitSpace ↦ T 1) h3.hasFDerivAt.fderiv
  rw [hd_ψ, hd_φ]
  intro h
  have h0 := congrArg (fun u : QubitSpace ↦ u 0) h
  simp [ket0, qubitVec_apply_zero] at h0
  exact Complex.I_ne_zero h0.symm

/-- **Formalization Note 2 (`main.tex:579-583`, Appendix B Berry-curvature obstruction)**:
for the smooth 2D complex Hermitian Hamiltonian `H(x, y) = σ_z + x σ_x + y σ_y` on
`EuclideanSpace ℝ (Fin 2)` with simple eigenstate `ket0` (eigenvalue `1`) at `R₀ = 0`, NO `C^2`
normalized eigenstate branch `(v, lam)` near `0` can satisfy the paper's claim (`main.tex:579`)
that `Im ⟪v(R), ∂_x v(R)⟫ = 0` and `Im ⟪v(R), ∂_y v(R)⟫ = 0` on a neighborhood of `0`, because
the Berry curvature `2 Im ⟪∂_x v(0), ∂_y v(0)⟫ = 1/2 ≠ 0` is a gauge-invariant obstruction. -/
theorem counterexample_appendix_b_berry_curvature :
    let H : EuclideanSpace ℝ (Fin 2) → QubitSpace →L[ℂ] QubitSpace :=
      fun R ↦ pauliZ + R 0 • pauliX + R 1 • pauliY
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ey : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (∀ R, IsSelfAdjoint (H R)) ∧
    IsSimpleEigenvalueAt (H 0) ket0 1 ∧
    ¬ ∃ (v : EuclideanSpace ℝ (Fin 2) → QubitSpace) (lam : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiffAt ℝ 2 v 0 ∧ ContDiffAt ℝ 2 lam 0 ∧ v 0 = ket0 ∧ lam 0 = 1 ∧
      (∀ᶠ R in 𝓝 0, IsEigenstateAt (H R) (v R) (lam R)) ∧
      (∀ᶠ R in 𝓝 0, Complex.im (inner ℂ (v R) (fderiv ℝ v R ex)) = 0 ∧
        Complex.im (inner ℂ (v R) (fderiv ℝ v R ey)) = 0) := by
  intro H ex ey
  have hsa : ∀ R, IsSelfAdjoint (H R) := fun R ↦
    (isSelfAdjoint_pauliZ.add (isSelfAdjoint_real_smul _ isSelfAdjoint_pauliX)).add
      (isSelfAdjoint_real_smul _ isSelfAdjoint_pauliY)
  have hH0 : H 0 = pauliZ := by simp [H]
  refine ⟨hsa, hH0.symm ▸ isSimpleEigenvalueAt_pos_pauliZ, ?_⟩
  rintro ⟨v, lam, hv_cd, hlam_cd, hv0, hlam0, heig, hgauge⟩
  have hHf : HasFDerivAt H
      ((coordProj 0).smulRight pauliX + (coordProj 1).smulRight pauliY) 0 := by
    have h1 : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin 2) ↦ pauliZ + R 0 • pauliX)
        ((coordProj 0).smulRight pauliX) 0 := by
      have h := (hasFDerivAt_const pauliZ (0 : EuclideanSpace ℝ (Fin 2))).add
        ((coordProj 0).hasFDerivAt.smul_const pauliX)
      rw [zero_add] at h
      exact h
    exact h1.add ((coordProj 1).hasFDerivAt.smul_const pauliY)
  have hHx : fderiv ℝ H 0 ex = pauliX := by
    rw [hHf.fderiv]; simp [ex, coordProj]
  have hHy : fderiv ℝ H 0 ey = pauliY := by
    rw [hHf.fderiv]; simp [ey, coordProj]
  have hconn_x : (fun R ↦ inner ℂ (v R) (fderiv ℝ v R ex)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
    filter_upwards [heig.eventually_nhds, hv_cd.eventually (by simp), hgauge] with R hReig hRv hRg
    have hre : Complex.re (inner ℂ (v R) (fderiv ℝ v R ex)) = 0 :=
      re_inner_self_deriv_eq_zero (hRv.differentiableAt two_ne_zero)
        (hReig.mono fun r hr ↦ hr.norm_eq_one) ex
    exact Complex.ext hre hRg.1
  have hconn_y : (fun R ↦ inner ℂ (v R) (fderiv ℝ v R ey)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
    filter_upwards [heig.eventually_nhds, hv_cd.eventually (by simp), hgauge] with R hReig hRv hRg
    have hre : Complex.re (inner ℂ (v R) (fderiv ℝ v R ey)) = 0 :=
      re_inner_self_deriv_eq_zero (hRv.differentiableAt two_ne_zero)
        (hReig.mono fun r hr ↦ hr.norm_eq_one) ey
    exact Complex.ext hre hRg.2
  have hvx_cd : ContDiffAt ℝ (1 : ℕ) (TauCeti.iteratedFDerivAlong ℝ [ex] v) 0 :=
    contDiffAt_iteratedFDerivAlong hv_cd [ex] (by norm_num)
  have hvy_cd : ContDiffAt ℝ (1 : ℕ) (TauCeti.iteratedFDerivAlong ℝ [ey] v) 0 :=
    contDiffAt_iteratedFDerivAlong hv_cd [ey] (by norm_num)
  have hprop_sing : ∀ w : EuclideanSpace ℝ (Fin 2), properSublistSplits [w] = [] := by
    intro w
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    have ⟨h1, h2, _, _⟩ := properSublistSplits_length hp
    simp only [List.length_singleton] at h2
    omega
  have hdx_y : inner ℂ (fderiv ℝ v 0 ex) (fderiv ℝ v 0 ey) +
      inner ℂ (v 0) (TauCeti.iteratedFDerivAlong ℝ [ex, ey] v 0) = 0 := by
    have h0 : TauCeti.iteratedFDerivAlong ℝ [ex]
        (fun R ↦ inner ℂ (v R) (TauCeti.iteratedFDerivAlong ℝ [ey] v R)) 0 = 0 := by
      have heq : (fun R ↦ inner ℂ (v R) (TauCeti.iteratedFDerivAlong ℝ [ey] v R)) =ᶠ[𝓝 0]
          fun _ ↦ (0 : ℂ) :=
        hconn_y.mono fun R hR ↦ by simpa [TauCeti.iteratedFDerivAlong_cons_apply] using hR
      rw [(heq.iteratedFDerivAlong [ex]).eq_of_nhds, TauCeti.iteratedFDerivAlong_cons_apply,
        TauCeti.iteratedFDerivAlong_nil, fderiv_const_apply]
      rfl
    rw [iteratedFDerivAlong_inner_split (List.cons_ne_nil ex []) (hv_cd.of_le (by norm_num))
      hvy_cd, hprop_sing ex] at h0
    simpa [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil] using h0
  have hdy_x : inner ℂ (fderiv ℝ v 0 ey) (fderiv ℝ v 0 ex) +
      inner ℂ (v 0) (TauCeti.iteratedFDerivAlong ℝ [ey, ex] v 0) = 0 := by
    have h0 : TauCeti.iteratedFDerivAlong ℝ [ey]
        (fun R ↦ inner ℂ (v R) (TauCeti.iteratedFDerivAlong ℝ [ex] v R)) 0 = 0 := by
      have heq : (fun R ↦ inner ℂ (v R) (TauCeti.iteratedFDerivAlong ℝ [ex] v R)) =ᶠ[𝓝 0]
          fun _ ↦ (0 : ℂ) :=
        hconn_x.mono fun R hR ↦ by simpa [TauCeti.iteratedFDerivAlong_cons_apply] using hR
      rw [(heq.iteratedFDerivAlong [ey]).eq_of_nhds, TauCeti.iteratedFDerivAlong_cons_apply,
        TauCeti.iteratedFDerivAlong_nil, fderiv_const_apply]
      rfl
    rw [iteratedFDerivAlong_inner_split (List.cons_ne_nil ey []) (hv_cd.of_le (by norm_num))
      hvx_cd, hprop_sing ey] at h0
    simpa [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil] using h0
  have hschwarz : TauCeti.iteratedFDerivAlong ℝ [ex, ey] v 0 =
      TauCeti.iteratedFDerivAlong ℝ [ey, ex] v 0 :=
    iteratedFDerivAlong_swap_at ex ey [] hv_cd
  have hcurv0 : inner ℂ (fderiv ℝ v 0 ex) (fderiv ℝ v 0 ey) =
      inner ℂ (fderiv ℝ v 0 ey) (fderiv ℝ v 0 ex) := by
    rw [hschwarz] at hdx_y
    linear_combination hdx_y - hdy_x
  let mu : Fin 2 → ℝ := ![1, -1]
  have hbeig : ∀ j : Fin 2, H 0 (stdQubitBasis j) = (mu j : ℂ) • stdQubitBasis j := by
    intro j; fin_cases j
    · change H 0 (stdQubitBasis 0) = (mu 0 : ℂ) • stdQubitBasis 0
      rw [hH0, stdQubitBasis_zero]; exact isSimpleEigenvalueAt_pos_pauliZ.isEigenstateAt.apply_eq
    · change H 0 (stdQubitBasis 1) = (mu 1 : ℂ) • stdQubitBasis 1
      rw [hH0, stdQubitBasis_one]
      ext i; fin_cases i <;>
        simp [pauliZ_apply, ket1, mu, qubitVec_apply_zero, qubitVec_apply_one]
  have hnondeg : ∀ j : Fin 2, j ≠ 0 → lam 0 ≠ mu j := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · simp [hlam0, mu]; norm_num
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hvx : fderiv ℝ v 0 ex = ((1 : ℂ) / 2) • ket1 := by
    have hexp := eigenvector_deriv_expansion stdQubitBasis mu 0 (hsa 0) hHf.differentiableAt
      (hv_cd.differentiableAt two_ne_zero) (hlam_cd.differentiableAt two_ne_zero)
      (heig.mono fun R hR ↦ hR.apply_eq) (heig.mono fun R hR ↦ hR.norm_eq_one)
      (by rw [stdQubitBasis_zero, hv0]) hbeig hnondeg ex hgauge.self_of_nhds.1
    rw [herase, Finset.sum_singleton, stdQubitBasis_one, hHx, hv0, hlam0] at hexp
    have hcoeff : inner ℂ ket1 (pauliX ket0) = 1 := by
      rw [pauliX_apply, ket0, ket1, inner_qubitVec]
      simp [qubitVec_apply_zero, qubitVec_apply_one]
    rw [hcoeff] at hexp
    rw [hexp]
    congr 1
    simp only [mu, Matrix.cons_val_one]
    norm_num
  have hvy : fderiv ℝ v 0 ey = (Complex.I / 2) • ket1 := by
    have hexp := eigenvector_deriv_expansion stdQubitBasis mu 0 (hsa 0) hHf.differentiableAt
      (hv_cd.differentiableAt two_ne_zero) (hlam_cd.differentiableAt two_ne_zero)
      (heig.mono fun R hR ↦ hR.apply_eq) (heig.mono fun R hR ↦ hR.norm_eq_one)
      (by rw [stdQubitBasis_zero, hv0]) hbeig hnondeg ey hgauge.self_of_nhds.2
    rw [herase, Finset.sum_singleton, stdQubitBasis_one, hHy, hv0, hlam0] at hexp
    have hcoeff : inner ℂ ket1 (pauliY ket0) = Complex.I := by
      rw [pauliY_apply, ket0, ket1, inner_qubitVec]
      simp [qubitVec_apply_zero, qubitVec_apply_one]
    rw [hcoeff] at hexp
    rw [hexp]
    congr 1
    simp only [mu, Matrix.cons_val_one]
    norm_num
  rw [hvx, hvy, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at hcurv0
  have hk1 : inner ℂ ket1 ket1 = 1 := by rw [ket1, inner_qubitVec]; simp
  rw [hk1, mul_one, mul_one] at hcurv0
  have him := congrArg Complex.im hcurv0
  norm_num [Complex.div_im] at him

/-- **Formalization Note 3 (`main.tex:505` / `eqn:per` vs `main.tex:583`, bra-ket transposition in
Appendix A Eq. A9)**: for the smooth 1D complex Hermitian Hamiltonian `H(y) = σ_z + y σ_y` and its
exact normalized parallel-transport eigenstate
`v(y) = (cos(arctan y / 2), i sin(arctan y / 2))`, the true first derivative at `y = 0` matches
Appendix B Eq. (B6) (`main.tex:583`):
`fderiv ℝ v 0 1 = (⟪ket1, (∂H(0)) ket0⟫ / (1 - (-1))) • ket1 = (i / 2) • ket1`,
whereas the transposed bra-ket order printed in Appendix A Eq. (A9) (`eqn:per`, `main.tex:505`)
gives the complex conjugate `(-i / 2) • ket1 ≠ fderiv ℝ v 0 1`. -/
theorem counterexample_appendix_a_braket_order :
    let H : ℝ → QubitSpace →L[ℂ] QubitSpace := fun y ↦ pauliZ + y • pauliY
    let v : ℝ → QubitSpace := fun y ↦
      qubitVec (Real.cos (Real.arctan y / 2) : ℂ) (Complex.I * Real.sin (Real.arctan y / 2))
    let lam : ℝ → ℝ := fun y ↦ Real.sqrt (1 + y ^ 2)
    (∀ y, IsEigenstateAt (H y) (v y) (lam y)) ∧
    (∀ y, Complex.im (inner ℂ (v y) (fderiv ℝ v y 1)) = 0) ∧
    fderiv ℝ v 0 1 =
      (inner ℂ ket1 (fderiv ℝ H 0 1 ket0) / ((lam 0 - (-1) : ℝ) : ℂ)) • ket1 ∧
    fderiv ℝ v 0 1 ≠
      (inner ℂ ket0 (fderiv ℝ H 0 1 ket1) / ((lam 0 - (-1) : ℝ) : ℂ)) • ket1 := by
  intro H v lam
  have hHf : HasFDerivAt H ((ContinuousLinearMap.id ℝ ℝ).smulRight pauliY) 0 := by
    have h1 := (hasFDerivAt_const pauliZ (0 : ℝ)).add
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const pauliY)
    rw [zero_add] at h1
    exact h1
  have hH0 : fderiv ℝ H 0 1 = pauliY := by rw [hHf.fderiv]; simp
  have hv_deriv : ∀ y : ℝ, HasDerivAt v
      (qubitVec ((-(Real.sin (Real.arctan y / 2) / (2 * (1 + y ^ 2))) : ℝ) : ℂ)
        (Complex.I * ((Real.cos (Real.arctan y / 2) / (2 * (1 + y ^ 2)) : ℝ) : ℂ))) y := by
    intro y
    have hα : HasDerivAt (fun t ↦ Real.arctan t / 2) (1 / (1 + y ^ 2) / 2) y :=
      (Real.hasDerivAt_arctan y).div_const 2
    have hcos : HasDerivAt (fun t ↦ (Real.cos (Real.arctan t / 2) : ℂ))
        ((-(Real.sin (Real.arctan y / 2) / (2 * (1 + y ^ 2))) : ℝ) : ℂ) y := by
      have hpos : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
      have h := (((Real.hasDerivAt_cos _).comp y hα).congr_deriv (by
        field_simp : -(Real.sin (Real.arctan y / 2)) * (1 / (1 + y ^ 2) / 2) =
          -(Real.sin (Real.arctan y / 2) / (2 * (1 + y ^ 2))))).ofReal_comp
      exact h
    have hsin : HasDerivAt (fun t ↦ Complex.I * (Real.sin (Real.arctan t / 2) : ℂ))
        (Complex.I * ((Real.cos (Real.arctan y / 2) / (2 * (1 + y ^ 2)) : ℝ) : ℂ)) y := by
      have hpos : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
      have h := ((((Real.hasDerivAt_sin _).comp y hα).congr_deriv (by
        field_simp : Real.cos (Real.arctan y / 2) * (1 / (1 + y ^ 2) / 2) =
          Real.cos (Real.arctan y / 2) / (2 * (1 + y ^ 2)))).ofReal_comp).const_mul Complex.I
      exact h
    have hv_eq : v = fun t ↦
        (Real.cos (Real.arctan t / 2) : ℂ) • ket0 +
          (Complex.I * (Real.sin (Real.arctan t / 2) : ℂ)) • ket1 := by
      funext t; ext i; fin_cases i <;>
        simp [v, ket0, ket1, qubitVec_apply_zero, qubitVec_apply_one]
    have hval_eq :
        qubitVec ((-(Real.sin (Real.arctan y / 2) / (2 * (1 + y ^ 2))) : ℝ) : ℂ)
          (Complex.I * ((Real.cos (Real.arctan y / 2) / (2 * (1 + y ^ 2)) : ℝ) : ℂ)) =
        ((-(Real.sin (Real.arctan y / 2) / (2 * (1 + y ^ 2))) : ℝ) : ℂ) • ket0 +
          (Complex.I * ((Real.cos (Real.arctan y / 2) / (2 * (1 + y ^ 2)) : ℝ) : ℂ)) • ket1 := by
      ext i; fin_cases i <;> simp [ket0, ket1, qubitVec_apply_zero, qubitVec_apply_one]
    rw [hv_eq, hval_eq]
    exact (hcos.smul_const ket0).add (hsin.smul_const ket1)
  have heig : ∀ y, IsEigenstateAt (H y) (v y) (lam y) := by
    intro y
    rw [isEigenstateAt_iff]
    set α : ℝ := Real.arctan y / 2
    have h2α : 2 * α = Real.arctan y := by dsimp only [α]; ring
    have hsq_pos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.sqrt (1 + y ^ 2) * Real.cos (2 * α) = 1 := by
      rw [h2α, Real.cos_arctan, one_div, mul_inv_cancel₀ hsq_pos.ne']
    have h2 : Real.sqrt (1 + y ^ 2) * Real.sin (2 * α) = y := by
      rw [h2α, Real.sin_arctan, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hsq_pos.ne', mul_one]
    refine ⟨?_, ?_⟩
    · have hsq : ‖v y‖ ^ 2 = 1 := by
        dsimp only [v]
        rw [norm_qubitVec_sq, Complex.norm_real, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq α
      nlinarith [norm_nonneg (v y)]
    · ext i
      fin_cases i
      · change (Real.cos α : ℂ) + (y : ℝ) • (-Complex.I * (Complex.I * (Real.sin α : ℂ))) =
            (Real.sqrt (1 + y ^ 2) : ℂ) * (Real.cos α : ℂ)
        have hI : -Complex.I * (Complex.I * (Real.sin α : ℂ)) = (Real.sin α : ℂ) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        rw [hI, Complex.real_smul]
        have hre : Real.cos α + y * Real.sin α = Real.sqrt (1 + y ^ 2) * Real.cos α := by
          have hc : Real.cos (2 * α) * Real.cos α + Real.sin (2 * α) * Real.sin α = Real.cos α := by
            rw [← Real.cos_sub]; ring_nf
          calc Real.cos α + y * Real.sin α
              = Real.sqrt (1 + y ^ 2) * Real.cos (2 * α) * Real.cos α +
                  Real.sqrt (1 + y ^ 2) * Real.sin (2 * α) * Real.sin α := by rw [h1, h2]; ring
            _ = Real.sqrt (1 + y ^ 2) *
                  (Real.cos (2 * α) * Real.cos α + Real.sin (2 * α) * Real.sin α) := by ring
            _ = Real.sqrt (1 + y ^ 2) * Real.cos α := by rw [hc]
        exact_mod_cast hre
      · change -(Complex.I * (Real.sin α : ℂ)) + (y : ℝ) • (Complex.I * (Real.cos α : ℂ)) =
            (Real.sqrt (1 + y ^ 2) : ℂ) * (Complex.I * (Real.sin α : ℂ))
        rw [Complex.real_smul]
        have hre : y * Real.cos α - Real.sin α = Real.sqrt (1 + y ^ 2) * Real.sin α := by
          have hs : Real.sin (2 * α) * Real.cos α - Real.cos (2 * α) * Real.sin α = Real.sin α := by
            rw [← Real.sin_sub]; ring_nf
          calc y * Real.cos α - Real.sin α
              = Real.sqrt (1 + y ^ 2) * Real.sin (2 * α) * Real.cos α -
                  Real.sqrt (1 + y ^ 2) * Real.cos (2 * α) * Real.sin α := by rw [h1, h2]; ring
            _ = Real.sqrt (1 + y ^ 2) *
                  (Real.sin (2 * α) * Real.cos α - Real.cos (2 * α) * Real.sin α) := by ring
            _ = Real.sqrt (1 + y ^ 2) * Real.sin α := by rw [hs]
        have hC : (y : ℂ) * (Real.cos α : ℂ) - (Real.sin α : ℂ) =
            (Real.sqrt (1 + y ^ 2) : ℂ) * (Real.sin α : ℂ) := by exact_mod_cast hre
        linear_combination Complex.I * hC
  have hpt : ∀ y, Complex.im (inner ℂ (v y) (fderiv ℝ v y 1)) = 0 := by
    intro y
    have hf1 : fderiv ℝ v y 1 =
        qubitVec ((-(Real.sin (Real.arctan y / 2) / (2 * (1 + y ^ 2))) : ℝ) : ℂ)
          (Complex.I * ((Real.cos (Real.arctan y / 2) / (2 * (1 + y ^ 2)) : ℝ) : ℂ)) := by
      simpa using congrArg (fun T : ℝ →L[ℝ] QubitSpace ↦ T 1) (hv_deriv y).hasFDerivAt.fderiv
    rw [hf1]
    dsimp only [v]
    rw [inner_qubitVec]
    simp only [Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, zero_mul, mul_zero, sub_zero, add_zero, one_mul]
    ring
  have hv0_deriv : fderiv ℝ v 0 1 = (Complex.I / 2) • ket1 := by
    have hf1 : fderiv ℝ v 0 1 =
        qubitVec ((-(Real.sin (Real.arctan 0 / 2) / (2 * (1 + (0 : ℝ) ^ 2))) : ℝ) : ℂ)
          (Complex.I * ((Real.cos (Real.arctan 0 / 2) / (2 * (1 + (0 : ℝ) ^ 2)) : ℝ) : ℂ)) := by
      simpa using congrArg (fun T : ℝ →L[ℝ] QubitSpace ↦ T 1) (hv_deriv 0).hasFDerivAt.fderiv
    rw [hf1]
    ext i; fin_cases i <;>
      simp [ket1, qubitVec_apply_zero, qubitVec_apply_one, div_eq_mul_inv]
  have hcoeff_right : inner ℂ ket1 (pauliY ket0) = Complex.I := by
    rw [pauliY_apply, ket0, ket1, inner_qubitVec]
    simp [qubitVec_apply_zero, qubitVec_apply_one]
  have hcoeff_wrong : inner ℂ ket0 (pauliY ket1) = -Complex.I := by
    rw [pauliY_apply, ket0, ket1, inner_qubitVec]
    simp [qubitVec_apply_zero, qubitVec_apply_one]
  refine ⟨heig, hpt, ?_, ?_⟩
  · rw [hv0_deriv, hH0, hcoeff_right]
    congr 1
    simp only [lam, sq, mul_zero, add_zero, Real.sqrt_one, sub_neg_eq_add]
    norm_num
  · rw [hv0_deriv, hH0, hcoeff_wrong]
    simp only [lam, sq, mul_zero, add_zero, Real.sqrt_one, sub_neg_eq_add]
    intro h
    have h1 := congrArg (fun u : QubitSpace ↦ Complex.im (u 1)) h
    norm_num [ket1, qubitVec_apply_one, Complex.div_im] at h1

/-- **Formalization Note 4 (`main.tex:471`, extra factor of 2 in Appendix A Lemma 1 proof)**:
for `H(t) = diag(1, 2)` and `φ(t) = (cos t, sin t)` at `t = 0` (`n = 2`), the lower-order
normalization sum `S₁ = 2 ⟪φ'(0), φ'(0)⟫ = 2` satisfies the exact identity
`2 Re ⟪φ''(0), H(0) φ(0)⟫ = - C(0) · Re(S₁) = -2`, whereas the right-hand side printed at
`main.tex:471`, `-2 Re[C(0) · S₁] = -4`, differs by a factor of 2. -/
theorem counterexample_lemma_1_proof_factor_two :
    let H : ℝ → QubitSpace →L[ℂ] QubitSpace := fun _ ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ qubitVec (v 0) (2 * v 1)
          map_add' := fun u v ↦ by
            ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one, mul_add]
          map_smul' := fun c v ↦ by
            ext i; fin_cases i <;> simp [qubitVec_apply_zero, qubitVec_apply_one]; ring }
    let φ : ℝ → QubitSpace := fun t ↦ qubitVec (Real.cos t : ℂ) (Real.sin t : ℂ)
    let S₁ : ℂ := ((properSublistSplits [(1 : ℝ), 1]).map fun p ↦
      inner ℂ (TauCeti.iteratedFDerivAlong ℝ p.1 φ 0)
        (TauCeti.iteratedFDerivAlong ℝ p.2 φ 0)).sum
    IsEigenstateAt (H 0) (φ 0) 1 ∧
    (∀ t, ‖φ t‖ = 1) ∧
    2 * Complex.re (inner ℂ (TauCeti.iteratedFDerivAlong ℝ [(1 : ℝ), 1] φ 0) (H 0 (φ 0))) =
      -Complex.re ((energyExpectation H φ 0 : ℂ) * S₁) ∧
    2 * Complex.re (inner ℂ (TauCeti.iteratedFDerivAlong ℝ [(1 : ℝ), 1] φ 0) (H 0 (φ 0))) ≠
      -2 * Complex.re ((energyExpectation H φ 0 : ℂ) * S₁) := by
  intro H φ S₁
  have hφ0 : φ 0 = ket0 := by
    ext i; fin_cases i <;> simp [φ, ket0, qubitVec_apply_zero, qubitVec_apply_one]
  have heig : IsEigenstateAt (H 0) (φ 0) 1 := by
    rw [isEigenstateAt_iff, hφ0]
    refine ⟨norm_qubitVec_real 1 0 (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [H, ket0, qubitVec_apply_zero, qubitVec_apply_one]
  have hnorm : ∀ t, ‖φ t‖ = 1 := fun t ↦ norm_qubitVec_real _ _ (Real.cos_sq_add_sin_sq t)
  have hφ1 : TauCeti.iteratedFDerivAlong ℝ [(1 : ℝ)] φ =
      fun t ↦ qubitVec (-(Real.sin t : ℂ)) (Real.cos t : ℂ) := by
    funext t
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
      simpa using (Real.hasDerivAt_cos t).ofReal_comp
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos t : ℂ) t :=
      (Real.hasDerivAt_sin t).ofReal_comp
    have hφ_eq : φ = fun s ↦ (Real.cos s : ℂ) • ket0 + (Real.sin s : ℂ) • ket1 := by
      funext s; ext i; fin_cases i <;>
        simp [φ, ket0, ket1, qubitVec_apply_zero, qubitVec_apply_one]
    have hval_eq : qubitVec (-(Real.sin t : ℂ)) (Real.cos t : ℂ) =
        (-(Real.sin t : ℂ)) • ket0 + (Real.cos t : ℂ) • ket1 := by
      ext i; fin_cases i <;> simp [ket0, ket1, qubitVec_apply_zero, qubitVec_apply_one]
    have hcomb : HasDerivAt φ (qubitVec (-(Real.sin t : ℂ)) (Real.cos t : ℂ)) t := by
      rw [hφ_eq, hval_eq]
      exact (hcos.smul_const ket0).add (hsin.smul_const ket1)
    simpa using congrArg (fun T : ℝ →L[ℝ] QubitSpace ↦ T 1) hcomb.hasFDerivAt.fderiv
  have hφ2 : TauCeti.iteratedFDerivAlong ℝ [(1 : ℝ), 1] φ 0 = -ket0 := by
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hφ1]
    have h1 : HasDerivAt (fun s : ℝ ↦ (-(Real.sin s) : ℝ) |> (Complex.ofReal : ℝ → ℂ))
        (-1 : ℂ) 0 := by
      simpa using ((Real.hasDerivAt_sin 0).neg).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (0 : ℂ) 0 := by
      simpa using (Real.hasDerivAt_cos 0).ofReal_comp
    have hf_eq : (fun s ↦ qubitVec (-(Real.sin s : ℂ)) (Real.cos s : ℂ)) =
        fun s ↦ (((-(Real.sin s) : ℝ) : ℂ)) • ket0 + (Real.cos s : ℂ) • ket1 := by
      funext s; ext i; fin_cases i <;>
        simp [ket0, ket1, qubitVec_apply_zero, qubitVec_apply_one]
    have hval_eq : -ket0 = (-1 : ℂ) • ket0 + (0 : ℂ) • ket1 := by
      ext i; fin_cases i <;> simp [ket0, ket1, qubitVec_apply_zero, qubitVec_apply_one]
    have hcomb : HasDerivAt (fun s ↦ qubitVec (-(Real.sin s : ℂ)) (Real.cos s : ℂ)) (-ket0) 0 := by
      rw [hf_eq, hval_eq]
      exact (h1.smul_const ket0).add (h2.smul_const ket1)
    simpa using congrArg (fun T : ℝ →L[ℝ] QubitSpace ↦ T 1) hcomb.hasFDerivAt.fderiv
  have hS1 : S₁ = 2 := by
    dsimp only [S₁]
    rw [properSublistSplits_pair]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hφ1]
    rw [inner_qubitVec]
    simp
    norm_num
  have hC0 : energyExpectation H φ 0 = 1 := heig.energyExpectation_eq
  have hLHS :
      2 * Complex.re (inner ℂ (TauCeti.iteratedFDerivAlong ℝ [(1 : ℝ), 1] φ 0) (H 0 (φ 0))) =
      -2 := by
    rw [hφ2, heig.apply_eq, hφ0, Complex.ofReal_one, one_smul, inner_neg_left, ket0, inner_qubitVec]
    simp
  refine ⟨heig, hnorm, ?_, ?_⟩
  · rw [hLHS, hC0, hS1]; norm_num
  · rw [hLHS, hC0, hS1]; norm_num

end FormalizationNoteCounterexamples

end

end Papers.arxiv_2207_11274
