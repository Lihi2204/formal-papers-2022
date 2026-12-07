module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrikant Utagi, Subhashish Banerjee, R.
   Srikanth, "On the eternal non-Markovianity of non-unital quantum channels", arXiv:2203.10625
   (v1), https://arxiv.org/abs/2203.10625, DOI: https://doi.org/10.1142/S0219749923500399.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2203_10625.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Qubit Pauli Affine Representation and Eternally Non-Markovian Pauli Channel

This module formalizes the qubit Pauli specialization of the affine Bloch representation and the
Hall--Cresser--Li--Andersson eternally non-Markovian (ENM) Pauli channel from Section I of Shrikant
Utagi, Subhashish Banerjee, and R. Srikanth, *On the eternal non-Markovianity of non-unital quantum
channels* (`arXiv:2203.10625v2`, L177--195).

## Main declarations

- `Papers.arxiv_2203_10625.pauliBasis`, `Papers.arxiv_2203_10625.qubitGellMannBasis`:
  normalized Pauli basis $G_j = \frac{1}{\sqrt{2}}\sigma_j$ instantiating
  `OrthonormalHermitianBasis (Fin 2) (Fin 3)` via `TauCeti.pauli`.
- `Papers.arxiv_2203_10625.qubitBlochVector`, `Papers.arxiv_2203_10625.qubitBlochMatrix`,
  `Papers.arxiv_2203_10625.qubitBlochShift`, `Papers.arxiv_2203_10625.qubitDensityOfBloch`:
  qubit Bloch coordinates, $3 \times 3$ damping matrix, and shift vector.
- `Papers.arxiv_2203_10625.pauliMasterGenerator`, `Papers.arxiv_2203_10625.enmPauliRates`,
  `Papers.arxiv_2203_10625.enmPauliChannel`,
  `Papers.arxiv_2203_10625.hasDerivAt_enmPauliChannel`,
  `Papers.arxiv_2203_10625.isEternallyCPIndivisible_enmPauliChannel`: canonical Pauli master
  equation, repaired Kraus realization, and eternal CP-indivisibility for all $0 < t_1 < t_2$.
- `Papers.arxiv_2203_10625.enmPauliLiteralKraus_not_tracePreserving`,
  `Papers.arxiv_2203_10625.enmPauliLiteralParam_master_counterexample`,
  `Papers.arxiv_2203_10625.enmPauliLiteralRates_master_counterexample`: errata counterexamples
  for the literal printed expressions in , , and
  .

## Source correspondence

- `arXiv_version.tex` L177--192:
  `pauliMasterGenerator`, `enmPauliRates`, `enmPauliLiteralRates`, `enmPauliParam`,
  `enmPauliLiteralKraus_not_tracePreserving`, `enmPauliLiteralParam_master_counterexample`,
  `enmPauliLiteralRates_master_counterexample`, `enmPauliChannel`,
  `hasDerivAt_enmPauliChannel`, `isEternallyCPIndivisible_enmPauliChannel`.

## Formalization Notes

-  (`arXiv_version.tex` L184) prints $E_1 = \sqrt{2k}\,\sigma_I$ instead of
  $\sqrt{1 - 2k}\,\sigma_I$, which violates trace preservation
  (`enmPauliLiteralKraus_not_tracePreserving`).
-  and  (`arXiv_version.tex` L182, L189) print
  $\gamma_3(t) = -\frac{c}{2}\tanh t$ (omitting $c$, refuted for $c \ne 1$ in
  `enmPauliLiteralRates_master_counterexample`) and $k = \frac{1}{4}(1 - e^{-c t})$
  instead of $k = \frac{1}{4}(1 - e^{-2c t})$ (`enmPauliLiteralParam_master_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10625

open Matrix Complex
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Canonical Qubit Pauli Basis and Qubit Affine Representation -/

/-- The three Pauli basis matrices $\sigma_X, \sigma_Y, \sigma_Z$ obtained from `TauCeti.pauli`. -/
def pauliBasis (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single j 1)

theorem pauliBasis_def (j : Fin 3) : pauliBasis j = TauCeti.pauli (Pi.single j 1) := by rfl

/-- Each Pauli basis matrix is Hermitian. -/
theorem isHermitian_pauliBasis (j : Fin 3) : (pauliBasis j).IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- Each Pauli basis matrix is traceless. -/
@[simp]
theorem trace_pauliBasis (j : Fin 3) : (pauliBasis j).trace = 0 := by
  rw [pauliBasis_def, TauCeti.trace_pauli]

/-- Entry formula for $\sigma_X = \mathrm{pauliBasis}\,0$. -/
theorem pauliBasis_zero_apply (a b : Fin 2) :
    pauliBasis 0 a b = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliBasis_def, TauCeti.pauli_apply]

/-- Entry formula for $\sigma_Y = \mathrm{pauliBasis}\,1$. -/
theorem pauliBasis_one_apply (a b : Fin 2) :
    pauliBasis 1 a b = if a = b then 0 else if a = 0 then -I else I := by
  fin_cases a <;> fin_cases b <;> simp [pauliBasis_def, TauCeti.pauli_apply]

/-- Entry formula for $\sigma_Z = \mathrm{pauliBasis}\,2$. -/
theorem pauliBasis_two_apply (a b : Fin 2) :
    pauliBasis 2 a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliBasis_def, TauCeti.pauli_apply]

/-- Each Pauli matrix squares to the $2 \times 2$ identity matrix. -/
@[simp]
theorem pauliBasis_mul_self (j : Fin 3) : pauliBasis j * pauliBasis j = 1 := by
  rw [pauliBasis_def, TauCeti.pauli_mul_self]
  have hdot : (Pi.single j (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ)) = 1 := by
    fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, Complex.ofReal_one, one_smul]

/-- Hilbert--Schmidt orthogonality $\mathrm{Tr}(\sigma_i \sigma_j) = 2\delta_{ij}$. -/
theorem trace_pauliBasis_mul_pauliBasis (i j : Fin 3) :
    (pauliBasis i * pauliBasis j).trace = if i = j then 2 else 0 := by
  rw [pauliBasis_def, pauliBasis_def, TauCeti.trace_pauli_mul_pauli]
  have hdot : (Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot]
  by_cases hij : i = j <;> simp [hij]

/-- Pauli conjugation identity $\sigma_j \sigma_k \sigma_j = \pm \sigma_k$. -/
theorem pauliBasis_conj (j k : Fin 3) :
    pauliBasis j * pauliBasis k * pauliBasis j =
      if j = k then pauliBasis k else -pauliBasis k := by
  by_cases hjk : j = k
  · subst hjk
    simp [pauliBasis_mul_self]
  · simp only [hjk, ↓reduceIte]
    have hanti : pauliBasis j * pauliBasis k = -(pauliBasis k * pauliBasis j) := by
      rw [pauliBasis_def, pauliBasis_def, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli]
      have hdot1 : (Pi.single j (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ)) = 0 := by
        fin_cases j <;> fin_cases k <;> try contradiction
        all_goals simp [dotProduct, Fin.sum_univ_three]
      have hdot2 : (Pi.single k (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ)) = 0 := by
        rw [dotProduct_comm, hdot1]
      have hcross : Pi.single j (1 : ℝ) ⨯₃ Pi.single k (1 : ℝ) =
          -(Pi.single k (1 : ℝ) ⨯₃ Pi.single j (1 : ℝ)) := by
        ext l
        fin_cases j <;> fin_cases k <;> try contradiction
        all_goals fin_cases l <;> simp [crossProduct]
      rw [hdot1, hdot2, Complex.ofReal_zero, zero_smul, zero_add, zero_add, hcross,
        LinearMap.map_neg, smul_neg]
    rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, pauliBasis_mul_self, Matrix.mul_one]

private lemma isHermitian_real_smul {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma pauli_eq_sum_pauliBasis (v : Fin 3 → ℝ) :
    TauCeti.pauli v = ∑ j : Fin 3, (v j : ℂ) • pauliBasis j := by
  have hv : v = ∑ j : Fin 3, v j • Pi.single j 1 := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, pauliBasis_def, Complex.coe_smul]

private lemma qubit_hermitian_decomp {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    H = (((Fintype.card (Fin 2) : ℝ)⁻¹ : ℂ) * H.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ i : Fin 3,
        (((Real.sqrt 2)⁻¹ • pauliBasis i * H).trace) • ((Real.sqrt 2)⁻¹ • pauliBasis i) := by
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := H - ((2⁻¹ : ℂ) * H.trace) • 1
  have htrH_im : H.trace.im = 0 := by
    have hconj : star H.trace = H.trace := by
      rw [← trace_conjTranspose, hH.eq]
    exact Complex.conj_eq_iff_im.mp hconj
  have hcoeff_real : (2⁻¹ : ℂ) * H.trace = ((2⁻¹ * H.trace.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [htrH_im]
  have hH₀_herm : H₀.IsHermitian := by
    simp only [H₀, hcoeff_real, Complex.coe_smul]
    exact hH.sub (isHermitian_real_smul isHermitian_one _)
  have hH₀_tr : H₀.trace = 0 := by
    simp only [H₀, trace_sub, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  let v := TauCeti.pauliCoord H₀
  have hH₀_eq : H₀ = ∑ j : Fin 3, (v j : ℂ) • pauliBasis j := by
    rw [← TauCeti.pauli_pauliCoord hH₀_herm hH₀_tr, pauli_eq_sum_pauliBasis]
  have hH_eq : H = ((2⁻¹ : ℂ) * H.trace) • 1 + ∑ j : Fin 3, (v j : ℂ) • pauliBasis j := by
    rw [← hH₀_eq]
    simp [H₀]
  have hv_tr (i : Fin 3) :
       (((Real.sqrt 2)⁻¹ • pauliBasis i * H).trace) • ((Real.sqrt 2)⁻¹ • pauliBasis i) =
        (v i : ℂ) • pauliBasis i := by
    have htr_i : (pauliBasis i * H).trace = 2 * (v i : ℂ) := by
      rw [hH_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
        trace_pauliBasis, smul_zero, zero_add, Matrix.mul_sum, trace_sum]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, trace_smul, pauliBasis_mul_self, trace_one,
          Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_comm]
      · intro j _ hji
        rw [Matrix.mul_smul, trace_smul, trace_pauliBasis_mul_pauliBasis]
        simp [hji.symm]
      · simp
    rw [Matrix.smul_mul, trace_smul, htr_i, Complex.real_smul,
      ← Complex.coe_smul ((Real.sqrt 2)⁻¹ : ℝ) (pauliBasis i), smul_smul]
    congr 1
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv,
        Complex.ofReal_ofNat]
    linear_combination (2 * (v i : ℂ)) * hsq
  simp only [Fintype.card_fin, Nat.cast_ofNat, Complex.ofReal_ofNat, hv_tr]
  exact hH_eq

/-- Orthonormal normalized Pauli basis $G_j = \frac{1}{\sqrt{2}}\sigma_j$ ($j \in \mathrm{Fin}\,3$)
instantiating `OrthonormalHermitianBasis (Fin 2) (Fin 3)`. -/
def qubitGellMannBasis : OrthonormalHermitianBasis (Fin 2) (Fin 3) where
  gen j := (Real.sqrt 2)⁻¹ • pauliBasis j
  isHermitian_gen j := isHermitian_real_smul (isHermitian_pauliBasis j) _
  trace_gen j := by simp
  trace_gen_mul_gen i j := by
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_pauliBasis_mul_pauliBasis,
      smul_smul, ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.real_smul]
    by_cases hij : i = j <;> simp [hij]
  decomp X := by
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (X + Xᴴ)
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ := (-(2⁻¹ : ℂ) * I) • (X - Xᴴ)
    have hH₁ : H₁.IsHermitian := by
      apply isHermitian_real_smul
      rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    have hH₂ : H₂.IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      have hstar : star (-(2⁻¹ : ℂ) * I) = (-(2⁻¹ : ℂ) * I) * (-1) := by simp
      rw [hstar, mul_smul]
      congr 1
      ext a b
      simp
    have hX : X = H₁ + I • H₂ := by
      ext a b
      simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      have hI2 : (I : ℂ) * (-(2⁻¹ : ℂ) * I) = 2⁻¹ := by
        calc I * (-(2⁻¹ : ℂ) * I) = -(2⁻¹ : ℂ) * (I * I) := by ring
          _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
      linear_combination -(X a b - (Xᴴ) a b) * hI2
    have hd1 := qubit_hermitian_decomp hH₁
    have hd2 := qubit_hermitian_decomp hH₂
    calc X = H₁ + I • H₂ := hX
      _ = ((((Fintype.card (Fin 2) : ℝ)⁻¹ : ℂ) * H₁.trace) • 1 +
            ∑ i : Fin 3, (((Real.sqrt 2)⁻¹ • pauliBasis i * H₁).trace) •
              ((Real.sqrt 2)⁻¹ • pauliBasis i)) +
          I • ((((Fintype.card (Fin 2) : ℝ)⁻¹ : ℂ) * H₂.trace) • 1 +
            ∑ i : Fin 3, (((Real.sqrt 2)⁻¹ • pauliBasis i * H₂).trace) •
              ((Real.sqrt 2)⁻¹ • pauliBasis i)) := by
          rw [← hd1, ← hd2]
      _ = (((Fintype.card (Fin 2) : ℝ)⁻¹ : ℂ) * (H₁ + I • H₂).trace) • 1 +
            ∑ i : Fin 3,
              (((Real.sqrt 2)⁻¹ • pauliBasis i * (H₁ + I • H₂)).trace) •
                ((Real.sqrt 2)⁻¹ • pauliBasis i) := by
          rw [smul_add, Finset.smul_sum, add_add_add_comm, ← Finset.sum_add_distrib]
          congr 1
          · rw [trace_add, trace_smul, smul_smul, ← add_smul]
            congr 1
            simp [smul_eq_mul]
            ring
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mul_add, Matrix.mul_smul _ I H₂, trace_add, trace_smul, smul_smul,
              ← add_smul, smul_eq_mul]
      _ = _ := by rw [← hX]

@[simp]
theorem qubitGellMannBasis_gen (j : Fin 3) :
    qubitGellMannBasis.gen j = (Real.sqrt 2)⁻¹ • pauliBasis j := by rfl

/-- Qubit state $\rho(r) = \frac{1}{2}(I_2 + \vec{r}\cdot\vec{\sigma})$ parameterized by a Bloch
vector $r : \mathrm{Fin}\,3 \to \mathbb{R}$. -/
def qubitDensityOfBloch (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℝ)⁻¹ • (1 + TauCeti.pauli r)

theorem qubitDensityOfBloch_def (r : Fin 3 → ℝ) :
    qubitDensityOfBloch r = (2 : ℝ)⁻¹ • (1 + TauCeti.pauli r) := by rfl

/-- Every matrix `qubitDensityOfBloch r` is Hermitian of unit trace. -/
theorem isHermitian_and_trace_qubitDensityOfBloch (r : Fin 3 → ℝ) :
    (qubitDensityOfBloch r).IsHermitian ∧ (qubitDensityOfBloch r).trace = 1 := by
  refine ⟨isHermitian_real_smul (isHermitian_one.add (TauCeti.isHermitian_pauli r)) _, ?_⟩
  simp [qubitDensityOfBloch_def, TauCeti.trace_pauli]

/-- Standard qubit Bloch vector $\vec{r}(\rho) = \mathrm{Re}\,\mathrm{Tr}(\vec{\sigma}\rho)$. -/
def qubitBlochVector (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  blochCoord qubitGellMannBasis ρ

theorem qubitBlochVector_def (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitBlochVector ρ = blochCoord qubitGellMannBasis ρ := by rfl

@[simp]
theorem qubitBlochVector_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) :
    qubitBlochVector ρ i = ((pauliBasis i * ρ).trace).re := by
  simp only [qubitBlochVector_def, blochCoord_apply, Fintype.card_fin, Nat.cast_ofNat,
    qubitGellMannBasis_gen, Matrix.smul_mul, trace_smul, smul_re, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul]

/-- Qubit $3 \times 3$ Bloch damping matrix $M_{ij} = \frac{1}{2}\mathrm{Re}\,\mathrm{Tr}(\sigma_i
\Phi(\sigma_j))$. -/
def qubitBlochMatrix (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  blochDampingMatrix qubitGellMannBasis Φ

theorem qubitBlochMatrix_def (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    qubitBlochMatrix Φ = blochDampingMatrix qubitGellMannBasis Φ := by rfl

@[simp]
theorem qubitBlochMatrix_apply (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 3) :
    qubitBlochMatrix Φ i j = 2⁻¹ * ((pauliBasis i * Φ (pauliBasis j)).trace).re := by
  have hlin : Φ ((Real.sqrt 2)⁻¹ • pauliBasis j) = (Real.sqrt 2)⁻¹ • Φ (pauliBasis j) := by
    rw [← Complex.coe_smul, LinearMap.map_smul, Complex.coe_smul]
  rw [qubitBlochMatrix_def, blochDampingMatrix_apply, qubitGellMannBasis_gen,
    qubitGellMannBasis_gen, hlin, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_smul, ← mul_inv, Real.mul_self_sqrt (by norm_num), smul_re, smul_eq_mul]

/-- Qubit Bloch shift vector $\tau_i = \frac{1}{2}\mathrm{Re}\,\mathrm{Tr}(\sigma_i \Phi(I_2))$. -/
def qubitBlochShift (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 3 → ℝ :=
  blochShiftVector qubitGellMannBasis Φ

theorem qubitBlochShift_def (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    qubitBlochShift Φ = blochShiftVector qubitGellMannBasis Φ := by rfl

@[simp]
theorem qubitBlochShift_apply (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 3) :
    qubitBlochShift Φ i = 2⁻¹ * ((pauliBasis i * Φ 1).trace).re := by
  have hlin : Φ ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Real.sqrt 2)⁻¹ • Φ 1 := by
    rw [← Complex.coe_smul, LinearMap.map_smul, Complex.coe_smul]
  rw [qubitBlochShift_def, blochShiftVector_apply, qubitGellMannBasis_gen,
    OrthonormalHermitianBasis.g0_def, Fintype.card_fin, Nat.cast_ofNat, hlin, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, trace_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num), smul_re, smul_eq_mul]

@[simp]
theorem qubitBlochVector_qubitDensityOfBloch (r : Fin 3 → ℝ) :
    qubitBlochVector (qubitDensityOfBloch r) = r := by
  ext i
  rw [qubitBlochVector_apply, qubitDensityOfBloch_def, Matrix.mul_smul, trace_smul,
    Matrix.mul_add, Matrix.mul_one, trace_add, trace_pauliBasis, zero_add, pauliBasis_def,
    TauCeti.trace_pauli_mul_pauli]
  have hdot : (Pi.single i (1 : ℝ) ⬝ᵥ r) = r i := by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, smul_re, smul_eq_mul]
  simp

/-! ### 2. Eternally Non-Markovian Pauli Channel (--) -/

/-- Canonical Pauli master-equation generator
$\mathcal{L}(t)[\rho] = \sum_{j=0}^2 \gamma_j(t)(\sigma_j \rho \sigma_j - \rho)$. -/
def pauliMasterGenerator (γ : Fin 3 → ℝ) : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun ρ := ∑ j : Fin 3, (γ j) • (pauliBasis j * ρ * pauliBasis j - ρ)
  map_add' ρ₁ ρ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm]

@[simp]
theorem pauliMasterGenerator_apply (γ : Fin 3 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliMasterGenerator γ ρ =
      ∑ j : Fin 3, (γ j) • (pauliBasis j * ρ * pauliBasis j - ρ) := by rfl

/-- Every Pauli master-equation generator annihilates the identity matrix, confirming unitality. -/
theorem isUnitalGenerator_pauliMasterGenerator (γ : Fin 3 → ℝ) :
    IsUnitalGenerator (pauliMasterGenerator γ) := by
  rw [isUnitalGenerator_iff, pauliMasterGenerator_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.mul_one, pauliBasis_mul_self, sub_self, smul_zero]

/-- Decay rates $\gamma_1 = \gamma_2 = c/2$, $\gamma_3(t) = -\frac{c}{2}\tanh(c t)$ of the
Hall--Cresser--Li--Andersson eternally non-Markovian Pauli channel. -/
def enmPauliRates (c t : ℝ) : Fin 3 → ℝ :=
  ![c / 2, c / 2, -(c / 2) * Real.tanh (c * t)]

@[simp]
theorem enmPauliRates_zero (c t : ℝ) : enmPauliRates c t 0 = c / 2 := by rfl

@[simp]
theorem enmPauliRates_one (c t : ℝ) : enmPauliRates c t 1 = c / 2 := by rfl

@[simp]
theorem enmPauliRates_two (c t : ℝ) : enmPauliRates c t 2 = -(c / 2) * Real.tanh (c * t) := by
  rfl

/-- For $c > 0$ and every $t > 0$, the third canonical rate of the ENM Pauli channel is strictly
negative. -/
theorem enmPauliRates_two_neg {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    enmPauliRates c t 2 < 0 := by
  rw [enmPauliRates_two]
  have hct : 0 < c * t := mul_pos hc ht
  have htanh : 0 < Real.tanh (c * t) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hct) (Real.cosh_pos _)
  nlinarith

/-- Literal printed decay rates $\gamma_1 = \gamma_2 = c/2$, $\gamma_3(t) = -\frac{c}{2}\tanh t$
in  (`arXiv_version.tex` L182, omitting $c$ inside $\tanh$). -/
def enmPauliLiteralRates (c t : ℝ) : Fin 3 → ℝ :=
  ![c / 2, c / 2, -(c / 2) * Real.tanh t]

@[simp]
theorem enmPauliLiteralRates_zero (c t : ℝ) : enmPauliLiteralRates c t 0 = c / 2 := by rfl

@[simp]
theorem enmPauliLiteralRates_one (c t : ℝ) : enmPauliLiteralRates c t 1 = c / 2 := by rfl

@[simp]
theorem enmPauliLiteralRates_two (c t : ℝ) :
    enmPauliLiteralRates c t 2 = -(c / 2) * Real.tanh t := by rfl

/-- Mixing parameter $k(c, t) = \frac{1}{4}(1 - e^{-c t})$ as printed in . -/
def enmPauliParam (c t : ℝ) : ℝ :=
  (1 - Real.exp (-c * t)) / 4

theorem enmPauliParam_def (c t : ℝ) : enmPauliParam c t = (1 - Real.exp (-c * t)) / 4 := by rfl

/-- The literal Kraus operators $E_1 = \sqrt{2k}\,I_2$, $E_2 = \sqrt{k}\,\sigma_X$,
$E_3 = \sqrt{k}\,\sigma_Y$ printed in . -/
def enmPauliLiteralKraus (k : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Real.sqrt (2 * k) • 1
  | 1 => Real.sqrt k • pauliBasis 0
  | 2 => Real.sqrt k • pauliBasis 1

/-- Errata counterexample for : at $t = 0$ (where $k = 0$), the literal Kraus tuple
in  evaluates to zero and fails trace preservation. -/
theorem enmPauliLiteralKraus_not_tracePreserving (c : ℝ) :
    ¬ IsTracePreservingMap (krausChannel (enmPauliLiteralKraus (enmPauliParam c 0))) := by
  intro htr
  have hk : enmPauliParam c 0 = 0 := by simp [enmPauliParam_def]
  have h1 := htr 1
  rw [hk] at h1
  simp [krausChannel_apply, Fin.sum_univ_three, enmPauliLiteralKraus] at h1

/-- Repaired Hall--Cresser--Li--Andersson Kraus operators $E_1 = \sqrt{1 - 2k}\,I_2$,
$E_2 = \sqrt{k}\,\sigma_X$, $E_3 = \sqrt{k}\,\sigma_Y$. -/
def enmPauliKraus (k : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Real.sqrt (1 - 2 * k) • 1
  | 1 => Real.sqrt k • pauliBasis 0
  | 2 => Real.sqrt k • pauliBasis 1

/-- Repaired eternally non-Markovian Pauli dynamical map $\mathcal{E}_{\mathrm{ENM}}(c, t)$ with
$k(t) = \frac{1}{4}(1 - e^{-2ct})$, solving $\dot{\mathcal{E}} = \mathcal{L}(t)\mathcal{E}$ for
. -/
def enmPauliChannel (c t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausChannel (enmPauliKraus (enmPauliParam (2 * c) t))

theorem enmPauliChannel_def (c t : ℝ) :
    enmPauliChannel c t = krausChannel (enmPauliKraus (enmPauliParam (2 * c) t)) := by rfl

/-- Closed-form Pauli-sum expression of `enmPauliChannel c t` for $c \ge 0$ and $t \ge 0$. -/
theorem enmPauliChannel_apply {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    enmPauliChannel c t ρ =
      ((1 + Real.exp (-(2 * c) * t)) / 2) • ρ +
        ((1 - Real.exp (-(2 * c) * t)) / 4) •
          (pauliBasis 0 * ρ * pauliBasis 0 + pauliBasis 1 * ρ * pauliBasis 1) := by
  have hexp_le : Real.exp (-(2 * c) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-(2 * c) * t) := Real.exp_pos _
  have hk_nonneg : 0 ≤ enmPauliParam (2 * c) t := by simp only [enmPauliParam_def]; linarith
  have hk_half : 0 ≤ 1 - 2 * enmPauliParam (2 * c) t := by
    simp only [enmPauliParam_def]; linarith
  rw [enmPauliChannel_def, krausChannel_apply, Fin.sum_univ_three]
  simp only [enmPauliKraus, conjTranspose_smul, star_trivial, conjTranspose_one,
    (isHermitian_pauliBasis 0).eq, (isHermitian_pauliBasis 1).eq, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [Real.mul_self_sqrt hk_half, Real.mul_self_sqrt hk_nonneg]
  have h1 : 1 - 2 * enmPauliParam (2 * c) t = (1 + Real.exp (-(2 * c) * t)) / 2 := by
    simp only [enmPauliParam_def]; ring
  rw [h1, enmPauliParam_def, smul_add, add_assoc]

/-- Errata counterexample for  (`arXiv_version.tex` L182, L189): even after fixing
$E_1 = \sqrt{1 - 2k}\,I_2$, using $k(t) = \frac{1}{4}(1 - e^{-c t})$ rather than
$\frac{1}{4}(1 - e^{-2c t})$ fails the master equation with rates
$(c/2, c/2, -\frac{c}{2}\tanh(ct))$ on $\sigma_Z$ for every $c > 0$ and $t > 0$. -/
theorem enmPauliLiteralParam_master_counterexample {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ¬ HasDerivAt (fun s ↦ krausChannel (enmPauliKraus (enmPauliParam c s)) (pauliBasis 2))
      (pauliMasterGenerator (enmPauliRates c t)
        (krausChannel (enmPauliKraus (enmPauliParam c t)) (pauliBasis 2))) t := by
  intro hd
  have heq : (fun s ↦ krausChannel (enmPauliKraus (enmPauliParam c s)) (pauliBasis 2)) =ᶠ[nhds t]
      fun s ↦ Real.exp (-c * s) • pauliBasis 2 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have he := enmPauliChannel_apply (by linarith : 0 ≤ c / 2) hs.le (pauliBasis 2)
    have h2 : 2 * (c / 2) = c := by ring
    rw [enmPauliChannel_def, h2] at he
    rw [he, pauliBasis_conj 0 2, pauliBasis_conj 1 2]
    simp only [(by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2), ↓reduceIte]
    module
  have hhexp : HasDerivAt (fun s ↦ Real.exp (-c * s) • pauliBasis 2)
      ((-c * Real.exp (-c * t)) • pauliBasis 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    exact (by simpa [mul_comm] using hlin.exp :
      HasDerivAt (fun s ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t).smul_const _
  have huniq := (hd.congr_of_eventuallyEq heq.symm).unique hhexp
  have heq_t : krausChannel (enmPauliKraus (enmPauliParam c t)) (pauliBasis 2) =
      Real.exp (-c * t) • pauliBasis 2 := heq.self_of_nhds
  rw [heq_t, pauliMasterGenerator_apply, Fin.sum_univ_three, enmPauliRates_zero,
    enmPauliRates_one, enmPauliRates_two] at huniq
  simp only [Matrix.mul_smul, Matrix.smul_mul] at huniq
  rw [pauliBasis_conj 0 2, pauliBasis_conj 1 2, pauliBasis_conj 2 2] at huniq
  simp only [(by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2), ↓reduceIte,
    sub_self, smul_zero, add_zero] at huniq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) huniq
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    pauliBasis_two_apply, ↓reduceIte, Complex.real_smul, mul_one,
    Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero] at h00
  have hmul : 0 < c * Real.exp (-c * t) := mul_pos hc (Real.exp_pos _)
  nlinarith

/-- For all $c \ge 0$ and $t \ge 0$, `enmPauliChannel c t` is a unital CPTP quantum channel. -/
theorem isQuantumChannel_enmPauliChannel {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    IsQuantumChannel (enmPauliChannel c t) ∧ IsUnitalMap (enmPauliChannel c t) := by
  let k := enmPauliParam (2 * c) t
  have hexp_le : Real.exp (-(2 * c) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-(2 * c) * t) := Real.exp_pos _
  have hk_nonneg : 0 ≤ k := by simp only [k, enmPauliParam_def]; linarith
  have hk_half : 0 ≤ 1 - 2 * k := by simp only [k, enmPauliParam_def]; linarith
  have hsumK : ∑ r : Fin 3, (enmPauliKraus k r)ᴴ * enmPauliKraus k r = 1 := by
    rw [Fin.sum_univ_three]
    simp only [enmPauliKraus, conjTranspose_smul, star_trivial, conjTranspose_one,
      (isHermitian_pauliBasis 0).eq, (isHermitian_pauliBasis 1).eq, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, pauliBasis_mul_self, smul_smul]
    rw [Real.mul_self_sqrt hk_half, Real.mul_self_sqrt hk_nonneg, ← add_smul, ← add_smul]
    have hcoeff : 1 - 2 * k + k + k = 1 := by ring
    rw [hcoeff, one_smul]
  refine ⟨isQuantumChannel_krausChannel hsumK, ?_⟩
  rw [isUnitalMap_iff, enmPauliChannel_apply hc ht]
  simp only [Matrix.mul_one, pauliBasis_mul_self]
  rw [← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_smul, ← add_smul]
  have hcoeff : (1 + Real.exp (-(2 * c) * t)) / 2 + (1 - Real.exp (-(2 * c) * t)) / 4 * 2 = 1 := by
    ring
  rw [hcoeff, one_smul]

private lemma enmPauli_rhs_basis (c t : ℝ) (h :
    (1 + Real.exp (-(2 * c) * t)) * (1 - Real.tanh (c * t)) = 2 * Real.exp (-(2 * c) * t)) :
    ∀ k : Fin 3,
      (-c * Real.exp (-(2 * c) * t)) • pauliBasis k +
        ((c / 2) * Real.exp (-(2 * c) * t)) •
          (pauliBasis 0 * pauliBasis k * pauliBasis 0 +
            pauliBasis 1 * pauliBasis k * pauliBasis 1) =
      pauliMasterGenerator (enmPauliRates c t)
        (((1 + Real.exp (-(2 * c) * t)) / 2) • pauliBasis k +
          ((1 - Real.exp (-(2 * c) * t)) / 4) •
            (pauliBasis 0 * pauliBasis k * pauliBasis 0 +
              pauliBasis 1 * pauliBasis k * pauliBasis 1)) := by
  intro k
  fin_cases k
  · change (-c * Real.exp (-(2 * c) * t)) • pauliBasis 0 +
        ((c / 2) * Real.exp (-(2 * c) * t)) •
          (pauliBasis 0 * pauliBasis 0 * pauliBasis 0 +
            pauliBasis 1 * pauliBasis 0 * pauliBasis 1) =
      pauliMasterGenerator (enmPauliRates c t)
        (((1 + Real.exp (-(2 * c) * t)) / 2) • pauliBasis 0 +
          ((1 - Real.exp (-(2 * c) * t)) / 4) •
            (pauliBasis 0 * pauliBasis 0 * pauliBasis 0 +
              pauliBasis 1 * pauliBasis 0 * pauliBasis 1))
    rw [pauliBasis_conj 0 0, pauliBasis_conj 1 0]
    simp only [↓reduceIte, (by decide : (1 : Fin 3) ≠ 0), add_neg_cancel, smul_zero,
      add_zero, pauliMasterGenerator_apply, Fin.sum_univ_three, enmPauliRates_zero,
      enmPauliRates_one, enmPauliRates_two, Matrix.mul_smul, Matrix.smul_mul]
    rw [pauliBasis_conj 0 0, pauliBasis_conj 1 0, pauliBasis_conj 2 0]
    simp only [↓reduceIte, (by decide : (1 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 0), sub_self, smul_zero, zero_add]
    have eq_mod :
        (-c * Real.exp (-(2 * c) * t)) • pauliBasis 0 =
          (-2 * (c / 2) * ((1 + Real.exp (-(2 * c) * t)) / 2) +
            -2 * (-(c / 2) * Real.tanh (c * t)) * ((1 + Real.exp (-(2 * c) * t)) / 2)) •
            pauliBasis 0 := by
      congr 1
      linear_combination (c / 2) * h
    rw [eq_mod]
    module
  · change (-c * Real.exp (-(2 * c) * t)) • pauliBasis 1 +
        ((c / 2) * Real.exp (-(2 * c) * t)) •
          (pauliBasis 0 * pauliBasis 1 * pauliBasis 0 +
            pauliBasis 1 * pauliBasis 1 * pauliBasis 1) =
      pauliMasterGenerator (enmPauliRates c t)
        (((1 + Real.exp (-(2 * c) * t)) / 2) • pauliBasis 1 +
          ((1 - Real.exp (-(2 * c) * t)) / 4) •
            (pauliBasis 0 * pauliBasis 1 * pauliBasis 0 +
              pauliBasis 1 * pauliBasis 1 * pauliBasis 1))
    rw [pauliBasis_conj 0 1, pauliBasis_conj 1 1]
    simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 1), neg_add_cancel, smul_zero,
      add_zero, pauliMasterGenerator_apply, Fin.sum_univ_three, enmPauliRates_zero,
      enmPauliRates_one, enmPauliRates_two, Matrix.mul_smul, Matrix.smul_mul]
    rw [pauliBasis_conj 0 1, pauliBasis_conj 1 1, pauliBasis_conj 2 1]
    simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 1), (by decide : (2 : Fin 3) ≠ 1),
      sub_self, smul_zero, add_zero]
    have eq_mod :
        (-c * Real.exp (-(2 * c) * t)) • pauliBasis 1 =
          (-2 * (c / 2) * ((1 + Real.exp (-(2 * c) * t)) / 2) +
            -2 * (-(c / 2) * Real.tanh (c * t)) * ((1 + Real.exp (-(2 * c) * t)) / 2)) •
            pauliBasis 1 := by
      congr 1
      linear_combination (c / 2) * h
    rw [eq_mod]
    module
  · change (-c * Real.exp (-(2 * c) * t)) • pauliBasis 2 +
        ((c / 2) * Real.exp (-(2 * c) * t)) •
          (pauliBasis 0 * pauliBasis 2 * pauliBasis 0 +
            pauliBasis 1 * pauliBasis 2 * pauliBasis 1) =
      pauliMasterGenerator (enmPauliRates c t)
        (((1 + Real.exp (-(2 * c) * t)) / 2) • pauliBasis 2 +
          ((1 - Real.exp (-(2 * c) * t)) / 4) •
            (pauliBasis 0 * pauliBasis 2 * pauliBasis 0 +
              pauliBasis 1 * pauliBasis 2 * pauliBasis 1))
    rw [pauliBasis_conj 0 2, pauliBasis_conj 1 2]
    simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2)]
    have hcollapse :
        (((1 + Real.exp (-(2 * c) * t)) / 2) • pauliBasis 2 +
          ((1 - Real.exp (-(2 * c) * t)) / 4) • (-pauliBasis 2 + -pauliBasis 2)) =
        Real.exp (-(2 * c) * t) • pauliBasis 2 := by
      module
    rw [hcollapse, pauliMasterGenerator_apply, Fin.sum_univ_three, enmPauliRates_zero,
      enmPauliRates_one, enmPauliRates_two]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [pauliBasis_conj 0 2, pauliBasis_conj 1 2, pauliBasis_conj 2 2]
    simp only [↓reduceIte, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2),
      sub_self, smul_zero, add_zero]
    module

/-- Master-equation evolution for `enmPauliChannel`: for $c \ge 0$ and $t > 0$, the repaired Kraus
channel satisfies $\frac{d}{dt}\mathcal{E}_{\mathrm{ENM}}(c,t)[\rho] =
\mathcal{L}(t)[\mathcal{E}_{\mathrm{ENM}}(c,t)[\rho]]$. -/
theorem hasDerivAt_enmPauliChannel {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun s ↦ enmPauliChannel c s ρ)
      (pauliMasterGenerator (enmPauliRates c t) (enmPauliChannel c t ρ)) t := by
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    ((1 + Real.exp (-(2 * c) * s)) / 2) • ρ +
      ((1 - Real.exp (-(2 * c) * s)) / 4) •
        (pauliBasis 0 * ρ * pauliBasis 0 + pauliBasis 1 * ρ * pauliBasis 1)
  have hfeq : f =ᶠ[nhds t] fun s ↦ enmPauliChannel c s ρ := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (enmPauliChannel_apply hc hs.le ρ).symm
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(2 * c) * s))
      (-(2 * c) * Real.exp (-(2 * c) * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * c) * s) (-(2 * c)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2 * c))
    simpa [mul_comm] using hlin.exp
  have hc1 : HasDerivAt (fun s ↦ (1 + Real.exp (-(2 * c) * s)) / 2)
      (-c * Real.exp (-(2 * c) * t)) t := by
    convert (hexp.const_add 1).div_const 2 using 1
    ring
  have hc2 : HasDerivAt (fun s ↦ (1 - Real.exp (-(2 * c) * s)) / 4)
      ((c / 2) * Real.exp (-(2 * c) * t)) t := by
    convert (hexp.const_sub 1).div_const 4 using 1
    ring
  have hf_deriv : HasDerivAt f
      ((-c * Real.exp (-(2 * c) * t)) • ρ +
        ((c / 2) * Real.exp (-(2 * c) * t)) •
          (pauliBasis 0 * ρ * pauliBasis 0 + pauliBasis 1 * ρ * pauliBasis 1)) t :=
    (hc1.smul_const ρ).add
      (hc2.smul_const (pauliBasis 0 * ρ * pauliBasis 0 + pauliBasis 1 * ρ * pauliBasis 1))
  refine (hf_deriv.congr_of_eventuallyEq hfeq.symm).congr_deriv ?_
  have htanh :
      1 - Real.tanh (c * t) =
        2 * Real.exp (-(2 * c) * t) / (1 + Real.exp (-(2 * c) * t)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (c * t) := Real.exp_pos _
    have hneg : Real.exp (-(c * t)) = (Real.exp (c * t))⁻¹ := Real.exp_neg (c * t)
    have hneg2 : Real.exp (-(2 * c) * t) = (Real.exp (c * t))⁻¹ ^ 2 := by
      have h2 : -(2 * c) * t = (2 : ℕ) * (-(c * t)) := by push_cast; ring
      rw [h2, Real.exp_nat_mul, hneg]
    rw [hneg, hneg2]
    field_simp [hpos.ne']
    ring
  have htanh_mul :
      (1 + Real.exp (-(2 * c) * t)) * (1 - Real.tanh (c * t)) =
        2 * Real.exp (-(2 * c) * t) := by
    have hden : 1 + Real.exp (-(2 * c) * t) ≠ 0 := by
      linarith [Real.exp_pos (-(2 * c) * t)]
    rw [htanh, mul_div_cancel₀ _ hden]
  let LHS : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ (-c * Real.exp (-(2 * c) * t)) • X +
        ((c / 2) * Real.exp (-(2 * c) * t)) •
          (pauliBasis 0 * X * pauliBasis 0 + pauliBasis 1 * X * pauliBasis 1)
      map_add' := fun X Y ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      map_smul' := fun z X ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add,
          smul_comm (_ : ℝ) z] }
  let RHS : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    (pauliMasterGenerator (enmPauliRates c t)).comp (enmPauliChannel c t)
  change LHS ρ = RHS ρ
  have h1 : LHS 1 = RHS 1 := by
    simp only [LHS, RHS, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      Matrix.mul_one, pauliBasis_mul_self]
    rw [isUnitalMap_iff.mp (isQuantumChannel_enmPauliChannel hc ht.le).2,
      isUnitalGenerator_iff.mp (isUnitalGenerator_pauliMasterGenerator _)]
    module
  have hgen (k : Fin 3) : LHS (qubitGellMannBasis.gen k) = RHS (qubitGellMannBasis.gen k) := by
    rw [qubitGellMannBasis_gen, ← Complex.coe_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    simp only [LHS, RHS, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      enmPauliChannel_apply hc ht.le]
    exact enmPauli_rhs_basis c t htanh_mul k
  conv_lhs => rw [qubitGellMannBasis.decomp ρ]
  conv_rhs => rw [qubitGellMannBasis.decomp ρ]
  simp only [map_add, LinearMap.map_smul, map_sum, h1, hgen]

/-- Errata counterexample for  (`arXiv_version.tex` L182): for every
$c > 0$ with $c \ne 1$ and every $t > 0$, the literal printed rates
$(c/2, c/2, -\frac{c}{2}\tanh t)$ (omitting $c$ inside $\tanh$) fail the master equation of
`enmPauliChannel c` on $\sigma_X$. -/
theorem enmPauliLiteralRates_master_counterexample {c t : ℝ} (hc : 0 < c) (hc1 : c ≠ 1)
    (ht : 0 < t) :
    ¬ HasDerivAt (fun s ↦ enmPauliChannel c s (pauliBasis 0))
      (pauliMasterGenerator (enmPauliLiteralRates c t)
        (enmPauliChannel c t (pauliBasis 0))) t := by
  intro hd
  have huniq := (hasDerivAt_enmPauliChannel hc.le ht (pauliBasis 0)).unique hd
  have hch : enmPauliChannel c t (pauliBasis 0) =
      ((1 + Real.exp (-(2 * c) * t)) / 2) • pauliBasis 0 := by
    rw [enmPauliChannel_apply hc.le ht.le, pauliBasis_conj 0 0, pauliBasis_conj 1 0]
    simp only [↓reduceIte, (by decide : (1 : Fin 3) ≠ 0), add_neg_cancel, smul_zero, add_zero]
  rw [hch] at huniq
  simp only [pauliMasterGenerator_apply, Fin.sum_univ_three, enmPauliRates_zero,
    enmPauliRates_one, enmPauliRates_two, enmPauliLiteralRates_zero, enmPauliLiteralRates_one,
    enmPauliLiteralRates_two, Matrix.mul_smul, Matrix.smul_mul] at huniq
  rw [pauliBasis_conj 0 0, pauliBasis_conj 1 0, pauliBasis_conj 2 0] at huniq
  simp only [↓reduceIte, (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
    sub_self, smul_zero, zero_add] at huniq
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) huniq
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    pauliBasis_zero_apply, (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte, Complex.real_smul,
    mul_one] at h01
  norm_cast at h01
  norm_num at h01
  have htanh : Real.tanh (c * t) = Real.tanh t := by
    rcases h01 with (h | rfl) | hzero
    · exact h
    · exact absurd hc (by norm_num)
    · have : 0 < Real.exp (-(2 * c * t)) := Real.exp_pos _; linarith
  have hxy : ∀ x : ℝ,
      Real.tanh x = ((Real.exp x) ^ 2 - 1) / ((Real.exp x) ^ 2 + 1) := fun x ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp [hx]
  rw [hxy (c * t), hxy t] at htanh
  set u : ℝ := Real.exp (c * t)
  set v : ℝ := Real.exp t
  have hu2 : 0 < u ^ 2 + 1 := by positivity
  have hv2 : 0 < v ^ 2 + 1 := by positivity
  have hcross := (div_eq_div_iff hu2.ne' hv2.ne').mp htanh
  have huv : u ^ 2 = v ^ 2 := by nlinarith
  have huv_eq : u = v := by
    have hu_pos : 0 < u := Real.exp_pos _
    have hv_pos : 0 < v := Real.exp_pos _
    nlinarith
  have hct : c * t = t := Real.exp_injective huv_eq
  exact hc1 ((mul_eq_right₀ ht.ne').mp hct)

/-- Entrywise action of `enmPauliChannel c t` for $c \ge 0$ and $t \ge 0$: diagonal populations
mix toward $\frac{1}{2}$ at rate $e^{-2ct}$, while off-diagonal coherences decay by
$\frac{1 + e^{-2ct}}{2}$. -/
theorem enmPauliChannel_matrix_entries {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    enmPauliChannel c t ρ 0 0 =
        ((1 + Real.exp (-(2 * c) * t)) / 2 : ℝ) * ρ 0 0 +
          ((1 - Real.exp (-(2 * c) * t)) / 2 : ℝ) * ρ 1 1 ∧
      enmPauliChannel c t ρ 1 1 =
        ((1 - Real.exp (-(2 * c) * t)) / 2 : ℝ) * ρ 0 0 +
          ((1 + Real.exp (-(2 * c) * t)) / 2 : ℝ) * ρ 1 1 ∧
      enmPauliChannel c t ρ 0 1 =
        ((1 + Real.exp (-(2 * c) * t)) / 2 : ℝ) * ρ 0 1 ∧
      enmPauliChannel c t ρ 1 0 =
        ((1 + Real.exp (-(2 * c) * t)) / 2 : ℝ) * ρ 1 0 := by
  rw [enmPauliChannel_apply hc ht]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      pauliBasis_zero_apply, pauliBasis_one_apply, Complex.real_smul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), zero_mul, mul_zero,
      one_mul, mul_one, add_zero, zero_add]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  }

/-- For every $c > 0$, `enmPauliChannel c` is **eternally CP-indivisible**: for all
$0 < t_1 < t_2$, there is no completely positive intermediate map $\Phi$ satisfying
$\mathcal{E}_{\mathrm{ENM}}(c, t_2) = \Phi \circ \mathcal{E}_{\mathrm{ENM}}(c, t_1)$. -/
theorem isEternallyCPIndivisible_enmPauliChannel {c : ℝ} (hc : 0 < c) :
    IsEternallyCPIndivisible (enmPauliChannel c) := by
  rw [isEternallyCPIndivisible_iff]
  intro t₁ t₂ ht₁ ht₁₂ ⟨Φ, hΦ, hcomp⟩
  have hchoi : (choiBipartiteMatrix Φ).PosSemidef :=
    (isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef Φ).mp hΦ
  set u : ℝ := Real.exp (-(2 * c) * t₁)
  set w : ℝ := Real.exp (-(2 * c) * t₂)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hwu : w < u := Real.exp_lt_exp.mpr (by nlinarith)
  have h1u_pos : 0 < 1 + u := by linarith
  have ht₂_pos : 0 ≤ t₂ := le_trans ht₁.le ht₁₂.le
  have hE (i j : Fin 2) : enmPauliChannel c t₁ (Matrix.single i j 1) =
      if i = j then
        ((1 + u) / 2) • Matrix.single i i 1 + ((1 - u) / 2) • Matrix.single (1 - i) (1 - i) 1
      else ((1 + u) / 2) • Matrix.single i j 1 := by
    ext a b; have hent := enmPauliChannel_matrix_entries hc.le ht₁.le (Matrix.single i j 1)
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> dsimp only
    all_goals first
      | simpa [u, Complex.real_smul] using hent.1
      | simpa [u, Complex.real_smul] using hent.2.1
      | simpa [u, Complex.real_smul] using hent.2.2.1
      | simpa [u, Complex.real_smul] using hent.2.2.2
  have hcomp_app (X : Matrix (Fin 2) (Fin 2) ℂ) :
      Φ (enmPauliChannel c t₁ X) = enmPauliChannel c t₂ X := by
    simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hcomp X).symm
  have hΦ_diag_sum :
      Φ (Matrix.single 0 0 1) 0 0 + Φ (Matrix.single 1 1 1) 1 1 =
        (((u + w) / u : ℝ) : ℂ) := by
    have h0 := hcomp_app (Matrix.single 0 0 1)
    have h1 := hcomp_app (Matrix.single 1 1 1)
    have ht2_0 : enmPauliChannel c t₂ (Matrix.single 0 0 1) 0 0 = ((1 + w) / 2 : ℝ) := by
      simpa [w] using (enmPauliChannel_matrix_entries hc.le ht₂_pos (Matrix.single 0 0 1)).1
    have ht2_1 : enmPauliChannel c t₂ (Matrix.single 1 1 1) 1 1 = ((1 + w) / 2 : ℝ) := by
      simpa [w] using (enmPauliChannel_matrix_entries hc.le ht₂_pos (Matrix.single 1 1 1)).2.1
    have hId : Φ 1 = 1 := by
      have hI1 := isUnitalMap_iff.mp (isQuantumChannel_enmPauliChannel hc.le ht₁.le).2
      have hI2 := isUnitalMap_iff.mp (isQuantumChannel_enmPauliChannel hc.le ht₂_pos).2
      have := hcomp_app 1; rwa [hI1, hI2] at this
    have hsplit1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have hΦ00_11 : Φ (Matrix.single 0 0 1) 0 0 + Φ (Matrix.single 1 1 1) 0 0 = 1 := by
      have := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hId
      simpa [hsplit1, map_add] using this
    have hΦ11_sum : Φ (Matrix.single 0 0 1) 1 1 + Φ (Matrix.single 1 1 1) 1 1 = 1 := by
      have := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hId
      simpa [hsplit1, map_add] using this
    rw [hE 0 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_zero, ← Complex.coe_smul,
      ← Complex.coe_smul, map_add, LinearMap.map_smul, LinearMap.map_smul] at h0
    rw [hE 1 1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self, ← Complex.coe_smul,
      ← Complex.coe_smul, map_add, LinearMap.map_smul, LinearMap.map_smul] at h1
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ht2_0, ht2_1] at h00 h11
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    push_cast at h00 h11 ⊢
    field_simp [hu_c]
    linear_combination h00 + h11 - ((1 - u) / 2 : ℂ) * (hΦ00_11 + hΦ11_sum)
  have hΦ01 : Φ (Matrix.single 0 1 1) 0 1 = (((1 + w) / (1 + u) : ℝ) : ℂ) := by
    have h := hcomp_app (Matrix.single 0 1 1)
    have ht2 : enmPauliChannel c t₂ (Matrix.single 0 1 1) 0 1 = ((1 + w) / 2 : ℝ) := by
      simpa [w] using (enmPauliChannel_matrix_entries hc.le ht₂_pos (Matrix.single 0 1 1)).2.2.1
    rw [hE 0 1, ite_eq_right_iff.mpr (fun h01 ↦ nomatch h01), ← Complex.coe_smul,
      LinearMap.map_smul] at h
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp only [Matrix.smul_apply, smul_eq_mul, ht2] at h01
    have hden : (1 + (u : ℂ)) ≠ 0 := by exact_mod_cast h1u_pos.ne'
    push_cast at h01 ⊢
    field_simp [hden] at h01 ⊢
    exact h01
  have hΦ10 : Φ (Matrix.single 1 0 1) 1 0 = (((1 + w) / (1 + u) : ℝ) : ℂ) := by
    have h := hcomp_app (Matrix.single 1 0 1)
    have ht2 : enmPauliChannel c t₂ (Matrix.single 1 0 1) 1 0 = ((1 + w) / 2 : ℝ) := by
      simpa [w] using (enmPauliChannel_matrix_entries hc.le ht₂_pos (Matrix.single 1 0 1)).2.2.2
    rw [hE 1 0, ite_eq_right_iff.mpr (fun h10 ↦ nomatch h10), ← Complex.coe_smul,
      LinearMap.map_smul] at h
    have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp only [Matrix.smul_apply, smul_eq_mul, ht2] at h10
    have hden : (1 + (u : ℂ)) ≠ 0 := by exact_mod_cast h1u_pos.ne'
    push_cast at h10 ⊢
    field_simp [hden] at h10 ⊢
    exact h10
  let v : Fin 2 × Fin 2 → ℂ :=
    fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hv_nonneg : 0 ≤ (star v ⬝ᵥ choiBipartiteMatrix Φ *ᵥ v).re :=
    RCLike.nonneg_iff.mp (hchoi.dotProduct_mulVec_nonneg v) |>.1
  have hv_eval :
      star v ⬝ᵥ choiBipartiteMatrix Φ *ᵥ v =
        (2⁻¹ : ℂ) * (Φ (Matrix.single 0 0 1) 0 0 + Φ (Matrix.single 1 1 1) 1 1 -
          Φ (Matrix.single 0 1 1) 0 1 - Φ (Matrix.single 1 0 1) 1 0) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      choiBipartiteMatrix_apply, Fintype.card_fin, Nat.cast_ofNat, Pi.star_apply, v,
      Complex.real_smul]
    norm_num
    ring
  rw [hv_eval, hΦ_diag_sum, hΦ01, hΦ10] at hv_nonneg
  have hre :
      ((2⁻¹ : ℂ) * ((((u + w) / u : ℝ) : ℂ) - (((1 + w) / (1 + u) : ℝ) : ℂ) -
        (((1 + w) / (1 + u) : ℝ) : ℂ))).re =
      ((w - u) * (1 - u)) / (2 * u * (1 + u)) := by
    have hcast :
        (2⁻¹ : ℂ) * ((((u + w) / u : ℝ) : ℂ) - (((1 + w) / (1 + u) : ℝ) : ℂ) -
          (((1 + w) / (1 + u) : ℝ) : ℂ)) =
        ((((w - u) * (1 - u)) / (2 * u * (1 + u)) : ℝ) : ℂ) := by
      push_cast
      field_simp [hu_pos.ne', h1u_pos.ne']
      ring
    rw [hcast, Complex.ofReal_re]
  rw [hre] at hv_nonneg
  have hneg : ((w - u) * (1 - u)) / (2 * u * (1 + u)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (by positivity)
  linarith

end Papers.arxiv_2203_10625
