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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2203_10625.PauliENM

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Unital Channels and Eternal Non-Markovianity

Formalizes Section IV of Utagi, Banerjee, and Srikanth, *On the eternal non-Markovianity of
non-unital quantum channels* (`arXiv:2203.10625v2`, L445--532).

## Main declarations

- `Papers.arxiv_2203_10625.pauliPlusADGenerator`,
  `Papers.arxiv_2203_10625.pauliKossakowskiGenerator`,
  `Papers.arxiv_2203_10625.printedKossakowskiMatrix`,
  `Papers.arxiv_2203_10625.repairedKossakowskiMatrix`:  generator,
  Kossakowski form, spectra, and L459--465 erratum.
- `Papers.arxiv_2203_10625.IsPhaseCovariant`, `Papers.arxiv_2203_10625.phaseCovariantGenerator`,
  `Papers.arxiv_2203_10625.nonUnitalPhaseCovENMChannel`: phase-covariant generator (L469--471
  equal-rate erratum) and explicit non-unital CPTP channel with $\gamma_z(t) < 0$.
- `Papers.arxiv_2203_10625.ququartDirectSumGenerator`,
  `Papers.arxiv_2203_10625.ququartDirectSumChannel`: ququart (`Fin 2 ⊕ Fin 2`) direct-sum
  generator, L495--528 product-Kraus erratum, and eternal CP-indivisibility.

## Source correspondence

- `arXiv_version.tex` L445--465: `pauliPlusADGenerator`,
  `pauliKossakowskiGenerator`, `repairedKossakowskiMatrix`, `eigenvalues_repairedKossakowskiMatrix`,
  `pauliPlusADGenerator_ne_printedKossakowski`,
  `printedKossakowskiMatrix_one_add_not_mem_eigenvalues`.
- `arXiv_version.tex` L467--475: `IsPhaseCovariant`, `phaseCovariantGenerator`,
  `isUnitalGenerator_phaseCovariantGenerator_equal_rates`, `nonUnitalPhaseCovENMChannel`,
  `not_isCPDivisible_nonUnitalPhaseCovENMChannel`,
  `not_isPurelyNonUnitalNonMarkovian_nonUnitalPhaseCovENMChannel`.
- `arXiv_version.tex` L477--532: `ququartDirectSumGenerator`,
  `literalQuquartKraus_not_tracePreserving`, `ququartDirectSumChannel`,
  `hasDerivAt_ququartDirectSumChannel`, `isEternallyCPIndivisible_ququartDirectSumChannel`.

## Formalization Notes

- `arXiv_version.tex` L459--465 prints the Kossakowski diagonal entries as $1 + \gamma/2$
  instead of $1 + \gamma/4$ and states eigenvalues $1 + \gamma, 1, -\tanh t$ instead of
  $1 + \gamma/2, 1, -\tanh t$ (`pauliPlusADGenerator_ne_printedKossakowski`,
  `printedKossakowskiMatrix_one_add_not_mem_eigenvalues`).
- `arXiv_version.tex` L467--471 prints equal rates $\gamma$ on $\sigma_+$ and $\sigma_-$ (which
  produces a unital generator; `isUnitalGenerator_phaseCovariantGenerator_equal_rates`) and writes
  $e^{i\mathcal{E}\sigma_z}$ instead of $e^{i\theta\sigma_z}$.
- `arXiv_version.tex` L495--528 defines padded operators $M_1 = \sqrt{2k}\,I_4$, $M_2, M_3$ with
  $I_2$ lower blocks, and $N_2$ with $I_2$ upper block; $\{M_j N_l\}$ violates trace preservation
  (`literalQuquartKraus_not_tracePreserving`), repaired by `ququartDirectSumChannel`.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_10625

open Matrix Complex Polynomial
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Pauli-ENM Plus Amplitude-Damping Generator and Kossakowski Matrix -/

/-- Qubit lowering operator $\sigma_- = \frac{1}{2}(\sigma_X + i\sigma_Y)$. -/
def adLowering : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (pauliBasis 0 + I • pauliBasis 1)
/-- Qubit raising operator $\sigma_+ = \frac{1}{2}(\sigma_X - i\sigma_Y)$. -/
def adRaising : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (pauliBasis 0 - I • pauliBasis 1)

private lemma adLowering_eq_single : adLowering = Matrix.single 0 1 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> {
    simp only [Fin.zero_eta, Fin.mk_one, adLowering, pauliBasis_zero_apply, pauliBasis_one_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), and_self, and_false,
      false_and, mul_neg, Complex.I_mul_I]; ring }

private lemma adRaising_eq_single : adRaising = Matrix.single 1 0 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> {
    simp only [Fin.zero_eta, Fin.mk_one, adRaising, pauliBasis_zero_apply, pauliBasis_one_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), and_self, and_false,
      false_and, mul_neg, Complex.I_mul_I]; ring }

@[simp] private lemma conjTranspose_adLowering : adLoweringᴴ = adRaising := by
  rw [adLowering_eq_single, adRaising_eq_single, conjTranspose_single, star_one]
@[simp] private lemma conjTranspose_adRaising : adRaisingᴴ = adLowering := by
  rw [adRaising_eq_single, adLowering_eq_single, conjTranspose_single, star_one]

/-- Combined Pauli-ENM plus amplitude-damping qubit superoperator generator. -/
def pauliPlusADGenerator (t γ : ℝ) : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  pauliMasterGenerator ![1, 1, -Real.tanh t] + (γ : ℂ) • gklsGenerator 0 ![adLowering]

theorem pauliPlusADGenerator_def (t γ : ℝ) : pauliPlusADGenerator t γ =
    pauliMasterGenerator ![1, 1, -Real.tanh t] +
      (γ : ℂ) • gklsGenerator 0 ![adLowering] := by rfl

@[simp] theorem pauliPlusADGenerator_apply (t γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliPlusADGenerator t γ ρ = pauliMasterGenerator ![1, 1, -Real.tanh t] ρ + (γ : ℂ) •
      (adLowering * ρ * adRaising - (2⁻¹ : ℂ) •
        (adRaising * adLowering * ρ + ρ * adRaising * adLowering)) := by
  simp [pauliPlusADGenerator_def, gklsGenerator_apply, one_div]

/-- Action of `pauliPlusADGenerator` on $I_2$ equals $\gamma\,\sigma_Z$. -/
theorem pauliPlusADGenerator_apply_one (t γ : ℝ) :
    pauliPlusADGenerator t γ 1 = (γ : ℂ) • pauliBasis 2 := by
  rw [pauliPlusADGenerator_apply,
    isUnitalGenerator_iff.mp (isUnitalGenerator_pauliMasterGenerator _), zero_add]
  congr 1; ext a b; fin_cases a <;> fin_cases b <;> {
    simp only [Fin.zero_eta, Fin.mk_one, adLowering_eq_single, adRaising_eq_single,
      pauliBasis_two_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), and_self, and_false,
      false_and]; ring }

/-- For $\gamma \ne 0$, `pauliPlusADGenerator t γ` is not unital-generating. -/
theorem not_isUnitalGenerator_pauliPlusADGenerator {t γ : ℝ} (hγ : γ ≠ 0) :
    ¬ IsUnitalGenerator (pauliPlusADGenerator t γ) := by
  rw [isUnitalGenerator_iff, pauliPlusADGenerator_apply_one]; intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp [pauliBasis_two_apply, hγ] at h00

/-- Pauli-basis Kossakowski superoperator $\sum_{j,k} d_{jk}(\sigma_j\rho\sigma_k -
\frac{1}{2}\{\sigma_k\sigma_j, \rho\})$. -/
def pauliKossakowskiGenerator (d : Matrix (Fin 3) (Fin 3) ℂ) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun ρ := ∑ j : Fin 3, ∑ k : Fin 3, d j k • (pauliBasis j * ρ * pauliBasis k -
    (2⁻¹ : ℂ) • (pauliBasis k * pauliBasis j * ρ + ρ * pauliBasis k * pauliBasis j))
  map_add' ρ₁ ρ₂ := by
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul]; ring
  map_smul' c ρ := by
    ext a b; simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul]; ring

@[simp] theorem pauliKossakowskiGenerator_apply (d : Matrix (Fin 3) (Fin 3) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : pauliKossakowskiGenerator d ρ = ∑ j : Fin 3, ∑ k : Fin 3,
      d j k • (pauliBasis j * ρ * pauliBasis k - (2⁻¹ : ℂ) •
        (pauliBasis k * pauliBasis j * ρ + ρ * pauliBasis k * pauliBasis j)) := by rfl

private def kossakowskiTemplate (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j k ↦ if j = 0 ∧ k = 0 then (a : ℂ) else if j = 0 ∧ k = 1 then -I * (b : ℂ)
    else if j = 1 ∧ k = 0 then I * (b : ℂ) else if j = 1 ∧ k = 1 then (a : ℂ)
    else if j = 2 ∧ k = 2 then (c : ℂ) else 0

/-- Printed $3 \times 3$ decoherence matrix $\mathbf{d}$ with diagonal entries $1 + \gamma/2$. -/
def printedKossakowskiMatrix (t γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  kossakowskiTemplate (1 + γ / 2) (γ / 4) (-Real.tanh t)

/-- Repaired Pauli-basis Kossakowski matrix with diagonal entries $1 + \gamma/4$. -/
def repairedKossakowskiMatrix (t γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  kossakowskiTemplate (1 + γ / 4) (γ / 4) (-Real.tanh t)

/-- `pauliPlusADGenerator t γ` equals the Kossakowski generator of `repairedKossakowskiMatrix`. -/
theorem pauliPlusADGenerator_eq_repairedKossakowski (t γ : ℝ) :
    pauliPlusADGenerator t γ = pauliKossakowskiGenerator (repairedKossakowskiMatrix t γ) := by
  have hr2 : (![1, 1, -Real.tanh t] : Fin 3 → ℝ) 2 = -Real.tanh t := by rfl
  ext ρ a b; simp only [pauliPlusADGenerator_apply, pauliMasterGenerator_apply,
    pauliKossakowskiGenerator_apply, Fin.sum_univ_three, repairedKossakowskiMatrix,
    kossakowskiTemplate, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hr2]
  fin_cases a <;> fin_cases b <;> {
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, pauliBasis_zero_apply, pauliBasis_one_apply,
      pauliBasis_two_apply, adLowering_eq_single, adRaising_eq_single, Matrix.single_apply,
      Complex.real_smul, smul_eq_mul, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
      (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 1), and_self, and_false, false_and, zero_smul, add_zero, zero_add]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring }

/-- For $\gamma \ne 0$, `printedKossakowskiMatrix` does not generate `pauliPlusADGenerator`. -/
theorem pauliPlusADGenerator_ne_printedKossakowski (t : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    pauliKossakowskiGenerator (printedKossakowskiMatrix t γ) ≠ pauliPlusADGenerator t γ := by
  intro heq
  have happ := congr_arg (fun ℒ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) ↦ ℒ (pauliBasis 2) 0 0)
    (heq.trans (pauliPlusADGenerator_eq_repairedKossakowski t γ))
  have hsub : pauliKossakowskiGenerator (printedKossakowskiMatrix t γ) (pauliBasis 2) 0 0 -
      pauliKossakowskiGenerator (repairedKossakowskiMatrix t γ) (pauliBasis 2) 0 0 = -(γ : ℂ) := by
    simp only [pauliKossakowskiGenerator_apply, Fin.sum_univ_three, printedKossakowskiMatrix,
      repairedKossakowskiMatrix, kossakowskiTemplate, Matrix.of_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      pauliBasis_zero_apply, pauliBasis_one_apply, pauliBasis_two_apply, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 3) ≠ 1),
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), and_self, and_false,
      false_and, zero_smul, add_zero, zero_add]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [happ, sub_self] at hsub; exact hγ (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hsub.symm))

private lemma isHermitian_kossakowskiTemplate (a b c : ℝ) :
    (kossakowskiTemplate a b c).IsHermitian := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [kossakowskiTemplate]

/-- `printedKossakowskiMatrix t γ` is Hermitian. -/
theorem isHermitian_printedKossakowskiMatrix (t γ : ℝ) :
    (printedKossakowskiMatrix t γ).IsHermitian :=
  isHermitian_kossakowskiTemplate (1 + γ / 2) (γ / 4) (-Real.tanh t)

/-- `repairedKossakowskiMatrix t γ` is Hermitian. -/
theorem isHermitian_repairedKossakowskiMatrix (t γ : ℝ) :
    (repairedKossakowskiMatrix t γ).IsHermitian :=
  isHermitian_kossakowskiTemplate (1 + γ / 4) (γ / 4) (-Real.tanh t)

private lemma range_eigenvalues_kossakowskiTemplate {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : M.IsHermitian) (a b c : ℝ) (hM : M = kossakowskiTemplate a b c) :
    Set.range hH.eigenvalues = {a + b, a - b, c} := by
  subst hM
  have hchar : (kossakowskiTemplate a b c).charpoly =
      (X - C ((a + b : ℝ) : ℂ)) * (X - C ((a - b : ℝ) : ℂ)) * (X - C (c : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
      (by decide : ¬((0 : Fin 3) = 1)), (by decide : ¬((0 : Fin 3) = 2)),
      (by decide : ¬((1 : Fin 3) = 0)), (by decide : ¬((1 : Fin 3) = 2)),
      (by decide : ¬((2 : Fin 3) = 0)), (by decide : ¬((2 : Fin 3) = 1)), not_false_eq_true,
      kossakowskiTemplate, Matrix.of_apply, and_self, and_false, false_and, ↓reduceIte,
      map_zero, neg_zero, mul_zero, zero_mul, add_zero, sub_zero]
    rw [show (-C (-I * (b : ℂ))) * (-C (I * (b : ℂ))) = C (b : ℂ) ^ 2 by
      rw [neg_mul_neg, ← map_mul, show (-I * (b : ℂ)) * (I * (b : ℂ)) = (b : ℂ) ^ 2 by
        linear_combination -(b : ℂ) ^ 2 * Complex.I_mul_I, map_pow]]
    push_cast; simp only [map_add, map_sub]; ring
  ext x; have hcoe (r : ℝ) : (RCLike.ofReal r : ℂ) = (r : ℂ) := by rfl
  have heval := congr_arg (fun p : ℂ[X] ↦ Polynomial.eval (x : ℂ) p = 0)
    (hH.charpoly_eq.symm.trans hchar)
  simp only [Fin.prod_univ_three, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, hcoe, mul_eq_zero, sub_eq_zero, Complex.ofReal_inj] at heval
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [show (∃ i : Fin 3, hH.eigenvalues i = x) ↔
      (x = hH.eigenvalues 0 ∨ x = hH.eigenvalues 1) ∨ x = hH.eigenvalues 2 from
    ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
      by rintro ((h | h) | h) <;> [exact ⟨0, h.symm⟩; exact ⟨1, h.symm⟩; exact ⟨2, h.symm⟩]⟩]
  simpa [or_assoc] using heval

/-- Eigenvalue set $\{1 + \frac{3\gamma}{4}, 1 + \frac{\gamma}{4}, -\tanh t\}$ of
`printedKossakowskiMatrix t γ`. -/
theorem eigenvalues_printedKossakowskiMatrix (t γ : ℝ) :
    Set.range (isHermitian_printedKossakowskiMatrix t γ).eigenvalues =
      {1 + 3 * γ / 4, 1 + γ / 4, -Real.tanh t} := by
  rw [range_eigenvalues_kossakowskiTemplate (isHermitian_printedKossakowskiMatrix t γ)
      (1 + γ / 2) (γ / 4) (-Real.tanh t) rfl, show (1 + γ / 2) + γ / 4 = 1 + 3 * γ / 4 by ring,
    show (1 + γ / 2) - γ / 4 = 1 + γ / 4 by ring]

/-- For $t \ge 0$ and $\gamma > 0$, $1 + \gamma$ is not an eigenvalue of
`printedKossakowskiMatrix`. -/
theorem printedKossakowskiMatrix_one_add_not_mem_eigenvalues {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ) :
    1 + γ ∉ Set.range (isHermitian_printedKossakowskiMatrix t γ).eigenvalues := by
  rw [eigenvalues_printedKossakowskiMatrix, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, not_or]
  have htanh : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Eigenvalue set $\{1 + \frac{\gamma}{2}, 1, -\tanh t\}$ of `repairedKossakowskiMatrix t γ`. -/
theorem eigenvalues_repairedKossakowskiMatrix (t γ : ℝ) :
    Set.range (isHermitian_repairedKossakowskiMatrix t γ).eigenvalues =
      {1 + γ / 2, 1, -Real.tanh t} := by
  rw [range_eigenvalues_kossakowskiTemplate (isHermitian_repairedKossakowskiMatrix t γ)
      (1 + γ / 4) (γ / 4) (-Real.tanh t) rfl, show (1 + γ / 4) + γ / 4 = 1 + γ / 2 by ring,
    show (1 + γ / 4) - γ / 4 = 1 by ring]

/-- For $t > 0$, $-\tanh t < 0$ is a negative eigenvalue of `repairedKossakowskiMatrix t γ`. -/
theorem repairedKossakowskiMatrix_neg_eigenvalue {t : ℝ} (ht : 0 < t) (γ : ℝ) :
    -Real.tanh t ∈ Set.range (isHermitian_repairedKossakowskiMatrix t γ).eigenvalues ∧
      -Real.tanh t < 0 := by
  rw [eigenvalues_repairedKossakowskiMatrix, Real.tanh_eq_sinh_div_cosh]
  exact ⟨by simp, neg_neg_iff_pos.mpr (div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t))⟩

/-! ### 2. Phase-Covariant Non-Unital Eternally Non-Markovian Qubit Channel -/

/-- Diagonal phase-rotation unitary $\mathrm{diag}(e^{i\theta}, e^{-i\theta})$. -/
def phaseRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (I * θ), Complex.exp (-I * θ)]

/-- Phase-covariance symmetry $e^{i\theta\sigma_Z}\Phi(\rho)e^{-i\theta\sigma_Z} =
\Phi(e^{i\theta\sigma_Z}\rho e^{-i\theta\sigma_Z})$ for qubit superoperators. -/
def IsPhaseCovariant (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
    Φ (phaseRotation θ * ρ * (phaseRotation θ)ᴴ) = phaseRotation θ * Φ ρ * (phaseRotation θ)ᴴ

@[simp] theorem isPhaseCovariant_iff {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ} :
    IsPhaseCovariant Φ ↔ ∀ (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      Φ (phaseRotation θ * ρ * (phaseRotation θ)ᴴ) =
        phaseRotation θ * Φ ρ * (phaseRotation θ)ᴴ := by rfl

private lemma phaseRotation_conj_entries (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (phaseRotation θ * ρ * (phaseRotation θ)ᴴ) 0 0 = ρ 0 0 ∧
      (phaseRotation θ * ρ * (phaseRotation θ)ᴴ) 1 1 = ρ 1 1 ∧
      (phaseRotation θ * ρ * (phaseRotation θ)ᴴ) 0 1 =
        Complex.exp (I * θ) * ρ 0 1 * star (Complex.exp (-I * θ)) ∧
      (phaseRotation θ * ρ * (phaseRotation θ)ᴴ) 1 0 =
        Complex.exp (-I * θ) * ρ 1 0 * star (Complex.exp (I * θ)) := by
  have hnorm (z : ℂ) (hz : star z = -z) : Complex.exp z * star (Complex.exp z) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def, hz, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  have h1 := hnorm _ (by simp [mul_comm] : star (I * θ) = -(I * θ))
  have h2 := hnorm _ (by simp [mul_comm] : star (-I * θ) = -(-I * θ))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [phaseRotation, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply, conjTranspose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_zero, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0),
    zero_mul, mul_zero, add_zero, zero_add] <;>
    first | linear_combination ρ 0 0 * h1 | linear_combination ρ 1 1 * h2

/-- Phase-covariant qubit GKLS generator with rates $(\gamma_z, \gamma_+, \gamma_-)$. -/
def phaseCovariantGenerator (γz γplus γminus : ℝ) : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  pauliMasterGenerator ![0, 0, γz] +
    (γplus : ℂ) • gklsGenerator 0 ![adRaising] + (γminus : ℂ) • gklsGenerator 0 ![adLowering]

private lemma phaseCovariantGenerator_entries (γz γplus γminus : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseCovariantGenerator γz γplus γminus ρ 0 0 = -(γplus : ℂ) * ρ 0 0 + (γminus : ℂ) * ρ 1 1 ∧
      phaseCovariantGenerator γz γplus γminus ρ 1 1 = (γplus : ℂ) * ρ 0 0 - (γminus : ℂ) * ρ 1 1 ∧
      phaseCovariantGenerator γz γplus γminus ρ 0 1 =
        (-(2 * (γz : ℂ) + ((γplus : ℂ) + (γminus : ℂ)) / 2)) * ρ 0 1 ∧
      phaseCovariantGenerator γz γplus γminus ρ 1 0 =
        (-(2 * (γz : ℂ) + ((γplus : ℂ) + (γminus : ℂ)) / 2)) * ρ 1 0 := by
  have hr2 : (![0, 0, γz] : Fin 3 → ℝ) 2 = γz := by rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [phaseCovariantGenerator, LinearMap.add_apply, LinearMap.smul_apply,
      pauliMasterGenerator_apply, gklsGenerator_apply, Fin.sum_univ_three, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, hr2, Matrix.zero_mul, Matrix.mul_zero, sub_self,
      smul_zero, zero_smul, zero_add, adLowering_eq_single, adRaising_eq_single,
      conjTranspose_single, star_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, pauliBasis_two_apply, Matrix.single_apply,
      Complex.real_smul, smul_eq_mul, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
      (by decide : (1 : Fin 2) ≠ 0), and_self, and_false, false_and]; ring }

/-- `phaseCovariantGenerator` satisfies `IsPhaseCovariant` for all real rates. -/
theorem isPhaseCovariant_phaseCovariantGenerator (γz γplus γminus : ℝ) :
    IsPhaseCovariant (phaseCovariantGenerator γz γplus γminus) := by
  intro θ ρ; have hc1 := phaseRotation_conj_entries θ ρ
  have hc2 := phaseRotation_conj_entries θ (phaseCovariantGenerator γz γplus γminus ρ)
  have he1 := phaseCovariantGenerator_entries γz γplus γminus
    (phaseRotation θ * ρ * (phaseRotation θ)ᴴ)
  have he2 := phaseCovariantGenerator_entries γz γplus γminus ρ
  ext a b; fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [he1.1, hc2.1, he2.1, hc1.1, hc1.2.1]
  · rw [he1.2.2.1, hc2.2.2.1, he2.2.2.1, hc1.2.2.1]; ring
  · rw [he1.2.2.2, hc2.2.2.2, he2.2.2.2, hc1.2.2.2]; ring
  · rw [he1.2.1, hc2.2.1, he2.2.1, hc1.1, hc1.2.1]

/-- Action of `phaseCovariantGenerator` on $I_2$ equals $(\gamma_- - \gamma_+)\,\sigma_Z$. -/
theorem phaseCovariantGenerator_apply_one (γz γplus γminus : ℝ) :
    phaseCovariantGenerator γz γplus γminus 1 = ((γminus - γplus : ℝ) : ℂ) • pauliBasis 2 := by
  have he := phaseCovariantGenerator_entries γz γplus γminus 1
  ext a b; fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h := he.1; simp only [Matrix.one_apply_eq, pauliBasis_two_apply, Matrix.smul_apply,
      smul_eq_mul, ↓reduceIte, Complex.ofReal_sub] at h ⊢; linear_combination h
  · simpa [pauliBasis_two_apply] using he.2.2.1
  · simpa [pauliBasis_two_apply] using he.2.2.2
  · have h := he.2.1; simp only [Matrix.one_apply_eq, pauliBasis_two_apply, Matrix.smul_apply,
      smul_eq_mul, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Complex.ofReal_sub] at h ⊢
    linear_combination h

/-- When $\gamma_+ = \gamma_- = \gamma$, `phaseCovariantGenerator γz γ γ` is unital-generating. -/
theorem isUnitalGenerator_phaseCovariantGenerator_equal_rates (γz γ : ℝ) :
    IsUnitalGenerator (phaseCovariantGenerator γz γ γ) := by
  rw [isUnitalGenerator_iff, phaseCovariantGenerator_apply_one, sub_self, Complex.ofReal_zero,
    zero_smul]

/-- Whenever $\gamma_+ \ne \gamma_-$, `phaseCovariantGenerator γz γplus γminus` is non-unital. -/
theorem not_isUnitalGenerator_phaseCovariantGenerator {γz γplus γminus : ℝ} (hne : γplus ≠ γminus) :
    ¬ IsUnitalGenerator (phaseCovariantGenerator γz γplus γminus) := by
  rw [isUnitalGenerator_iff, phaseCovariantGenerator_apply_one]; intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp only [Matrix.smul_apply, pauliBasis_two_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Matrix.zero_apply, Complex.ofReal_eq_zero] at h00
  exact hne (sub_eq_zero.mp h00).symm

/-- Transverse Bloch damping factor $\eta_\perp(t) = \frac{e^{-t} + e^{-2t}}{2}$. -/
def nonUnitalPhaseCovEtaPerp (t : ℝ) : ℝ := (Real.exp (-t) + Real.exp (-2 * t)) / 2
/-- Longitudinal Bloch damping factor $\eta_z(t) = e^{-3t}$. -/
def nonUnitalPhaseCovEtaZ (t : ℝ) : ℝ := Real.exp (-3 * t)
/-- Longitudinal Bloch shift $\tau_z(t) = \frac{1}{2}(1 - e^{-t})^2$. -/
def nonUnitalPhaseCovTauZ (t : ℝ) : ℝ := (1 - Real.exp (-t)) ^ 2 / 2

/-- Explicit non-unital phase-covariant qubit dynamical map with affine Bloch parameters
$(\eta_\perp, \eta_z, \tau_z) = (\frac{e^{-t} + e^{-2t}}{2}, e^{-3t}, \frac{(1 - e^{-t})^2}{2})$. -/
def nonUnitalPhaseCovENMChannel (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := Matrix.of fun a b ↦ match a, b with
    | 0, 0 => (((1 + nonUnitalPhaseCovEtaZ t + nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 0 0 +
        (((1 - nonUnitalPhaseCovEtaZ t + nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 1 1
    | 0, 1 => (nonUnitalPhaseCovEtaPerp t : ℂ) * ρ 0 1
    | 1, 0 => (nonUnitalPhaseCovEtaPerp t : ℂ) * ρ 1 0
    | 1, 1 => (((1 - nonUnitalPhaseCovEtaZ t - nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 0 0 +
        (((1 + nonUnitalPhaseCovEtaZ t - nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 1 1
  map_add' ρ₁ ρ₂ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.add_apply] <;> ring
  map_smul' c ρ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.smul_apply, RingHom.id_apply, smul_eq_mul] <;> ring

@[simp] private lemma nonUnitalPhaseCovENMChannel_00 (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    nonUnitalPhaseCovENMChannel t ρ 0 0 = (((1 + nonUnitalPhaseCovEtaZ t +
      nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 0 0 + (((1 - nonUnitalPhaseCovEtaZ t +
      nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 1 1 := by rfl
@[simp] private lemma nonUnitalPhaseCovENMChannel_01 (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    nonUnitalPhaseCovENMChannel t ρ 0 1 = (nonUnitalPhaseCovEtaPerp t : ℂ) * ρ 0 1 := by rfl
@[simp] private lemma nonUnitalPhaseCovENMChannel_10 (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    nonUnitalPhaseCovENMChannel t ρ 1 0 = (nonUnitalPhaseCovEtaPerp t : ℂ) * ρ 1 0 := by rfl
@[simp] private lemma nonUnitalPhaseCovENMChannel_11 (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    nonUnitalPhaseCovENMChannel t ρ 1 1 = (((1 - nonUnitalPhaseCovEtaZ t -
      nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 0 0 + (((1 + nonUnitalPhaseCovEtaZ t -
      nonUnitalPhaseCovTauZ t) / 2 : ℝ) : ℂ) * ρ 1 1 := by rfl

/-- At $t = 0$, `nonUnitalPhaseCovENMChannel 0` is the identity superoperator. -/
@[simp] theorem nonUnitalPhaseCovENMChannel_zero :
    nonUnitalPhaseCovENMChannel 0 = LinearMap.id := by
  ext ρ a b; fin_cases a <;> fin_cases b <;>
    simp [nonUnitalPhaseCovEtaPerp, nonUnitalPhaseCovEtaZ, nonUnitalPhaseCovTauZ]

/-- `nonUnitalPhaseCovENMChannel t` is phase-covariant for all $t \in \mathbb{R}$. -/
theorem isPhaseCovariant_nonUnitalPhaseCovENMChannel (t : ℝ) :
    IsPhaseCovariant (nonUnitalPhaseCovENMChannel t) := by
  intro θ ρ; have hc1 := phaseRotation_conj_entries θ ρ
  have hc2 := phaseRotation_conj_entries θ (nonUnitalPhaseCovENMChannel t ρ)
  ext a b; fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simpa [hc1.1, hc1.2.1] using hc2.1.symm
  · rw [hc2.2.2.1, nonUnitalPhaseCovENMChannel_01, nonUnitalPhaseCovENMChannel_01, hc1.2.2.1]; ring
  · rw [hc2.2.2.2, nonUnitalPhaseCovENMChannel_10, nonUnitalPhaseCovENMChannel_10, hc1.2.2.2]; ring
  · simpa [hc1.1, hc1.2.1] using hc2.2.1.symm

private lemma exp_neg_mul_nat (k : ℕ) (s : ℝ) : Real.exp (-(k : ℝ) * s) = Real.exp (-s) ^ k := by
  rw [show -(k : ℝ) * s = (k : ℕ) * (-s) by ring, Real.exp_nat_mul]

/-- For every $t \ge 0$, `nonUnitalPhaseCovENMChannel t` is a CPTP quantum channel. -/
theorem isQuantumChannel_nonUnitalPhaseCovENMChannel {t : ℝ} (ht : 0 ≤ t) :
    IsQuantumChannel (nonUnitalPhaseCovENMChannel t) := by
  set u : ℝ := Real.exp (-t); have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hηp : nonUnitalPhaseCovEtaPerp t = (u + u ^ 2) / 2 := by
    rw [nonUnitalPhaseCovEtaPerp, show (-2 : ℝ) * t = -(2 : ℕ) * t by norm_num, exp_neg_mul_nat 2]
  have hηz : nonUnitalPhaseCovEtaZ t = u ^ 3 := by
    rw [nonUnitalPhaseCovEtaZ, show (-3 : ℝ) * t = -(3 : ℕ) * t by norm_num, exp_neg_mul_nat 3]
  have hτz : nonUnitalPhaseCovTauZ t = (1 - u) ^ 2 / 2 := by rfl
  rw [isQuantumChannel_iff, isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef]
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩, fun ρ ↦ ?_⟩
  · ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
      simp [choiBipartiteMatrix_apply, Complex.real_smul]
  · let a0 := 1 + nonUnitalPhaseCovEtaZ t + nonUnitalPhaseCovTauZ t
    let c0 := 1 + nonUnitalPhaseCovEtaZ t - nonUnitalPhaseCovTauZ t
    let d1 := 1 - nonUnitalPhaseCovEtaZ t - nonUnitalPhaseCovTauZ t
    let d2 := 1 - nonUnitalPhaseCovEtaZ t + nonUnitalPhaseCovTauZ t
    let ηp := nonUnitalPhaseCovEtaPerp t
    have hquad : star v ⬝ᵥ choiBipartiteMatrix (nonUnitalPhaseCovENMChannel t) *ᵥ v =
        ((4⁻¹ * (d1 * ((v (0, 1)).re ^ 2 + (v (0, 1)).im ^ 2) +
          d2 * ((v (1, 0)).re ^ 2 + (v (1, 0)).im ^ 2) +
          a0 * ((v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2) +
          c0 * ((v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2) +
          4 * ηp * ((v (0, 0)).re * (v (1, 1)).re + (v (0, 0)).im * (v (1, 1)).im)) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        choiBipartiteMatrix_apply, Fintype.card_fin, Nat.cast_ofNat, Pi.star_apply,
        nonUnitalPhaseCovENMChannel_00, nonUnitalPhaseCovENMChannel_01,
        nonUnitalPhaseCovENMChannel_10, nonUnitalPhaseCovENMChannel_11, Matrix.single_apply,
        Complex.real_smul, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0),
        and_self, and_false, false_and]
      apply Complex.ext <;> { simp only [Complex.add_re, Complex.mul_re, Complex.add_im,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, Complex.zero_im]; norm_num; ring }
    rw [hquad]; refine RCLike.nonneg_iff.mpr ⟨?_, by rfl⟩
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hd1 : 0 ≤ d1 := by
      simp only [d1, hηz, hτz]; nlinarith [mul_nonneg (sub_nonneg.mpr hu_le) (sq_nonneg u)]
    have hd2 : 0 ≤ d2 := by
      simp only [d2, hηz, hτz]; nlinarith [mul_nonneg (sub_nonneg.mpr hu_le) (sq_nonneg u)]
    have ha0 : 0 < a0 := by simp only [a0, hηz, hτz]; positivity
    have hdet : 0 ≤ a0 * c0 - 4 * ηp ^ 2 := by
      rw [show a0 * c0 - 4 * ηp ^ 2 = (1 - u) ^ 2 * ((1 + u) ^ 2 * (1 + u ^ 2) - (1 - u) ^ 2 / 4)
        by simp only [a0, c0, ηp, hηp, hηz, hτz]; ring]
      exact mul_nonneg (sq_nonneg _) (by nlinarith)
    have hcore : 0 ≤ a0 * (a0 * ((v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2) +
        c0 * ((v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2) +
        4 * ηp * ((v (0, 0)).re * (v (1, 1)).re + (v (0, 0)).im * (v (1, 1)).im)) := by
      rw [show a0 * (a0 * ((v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2) +
          c0 * ((v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2) +
          4 * ηp * ((v (0, 0)).re * (v (1, 1)).re + (v (0, 0)).im * (v (1, 1)).im)) =
          (a0 * (v (0, 0)).re + 2 * ηp * (v (1, 1)).re) ^ 2 +
          (a0 * (v (0, 0)).im + 2 * ηp * (v (1, 1)).im) ^ 2 +
          (a0 * c0 - 4 * ηp ^ 2) * ((v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2) by ring]; positivity
    linarith [nonneg_of_mul_nonneg_right hcore ha0, show 0 ≤ d1 * ((v (0, 1)).re ^ 2 +
      (v (0, 1)).im ^ 2) + d2 * ((v (1, 0)).re ^ 2 + (v (1, 0)).im ^ 2) by positivity]
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, nonUnitalPhaseCovENMChannel_00,
      nonUnitalPhaseCovENMChannel_11]; push_cast; ring

/-- For every $t > 0$, `nonUnitalPhaseCovENMChannel t` is genuinely non-unital. -/
theorem not_isUnitalMap_nonUnitalPhaseCovENMChannel {t : ℝ} (ht : 0 < t) :
    ¬ IsUnitalMap (nonUnitalPhaseCovENMChannel t) := by
  rw [isUnitalMap_iff]; intro h
  have hre := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
  simp only [nonUnitalPhaseCovENMChannel_00, Matrix.one_apply_eq, mul_one, Complex.add_re,
    Complex.ofReal_re, Complex.one_re, nonUnitalPhaseCovTauZ] at hre
  nlinarith [sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)))]

/-- Canonical dephasing rate $\gamma_z(t) = -\frac{1 - e^{-t}}{4(1 + e^{-t})}$. -/
def nonUnitalPhaseCovRateZ (t : ℝ) : ℝ := -(1 - Real.exp (-t)) / (4 * (1 + Real.exp (-t)))
/-- Canonical excitation rate $\gamma_+(t) = \frac{3}{2} - \frac{1}{4}(1 - e^{-t})(3 - e^{-t})$. -/
def nonUnitalPhaseCovRatePlus (t : ℝ) : ℝ := 3 / 2 - (1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 4
/-- Canonical relaxation rate $\gamma_-(t) = \frac{3}{2} + \frac{1}{4}(1 - e^{-t})(3 - e^{-t})$. -/
def nonUnitalPhaseCovRateMinus (t : ℝ) : ℝ := 3 / 2 + (1 - Real.exp (-t)) * (3 - Real.exp (-t)) / 4

/-- For all $t > 0$, $\gamma_z(t) < 0$, $\gamma_+(t) \ne \gamma_-(t)$, and
$\gamma_+(t), \gamma_-(t) > 0$. -/
theorem nonUnitalPhaseCovRates_properties {t : ℝ} (ht : 0 < t) :
    nonUnitalPhaseCovRateZ t < 0 ∧ nonUnitalPhaseCovRatePlus t ≠ nonUnitalPhaseCovRateMinus t ∧
      0 < nonUnitalPhaseCovRatePlus t ∧ 0 < nonUnitalPhaseCovRateMinus t := by
  set u : ℝ := Real.exp (-t); have hu_pos : 0 < u := Real.exp_pos (-t)
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨div_neg_of_neg_of_pos (by linarith) (by linarith), fun heq ↦ ?_, ?_, ?_⟩
  · rw [nonUnitalPhaseCovRatePlus, nonUnitalPhaseCovRateMinus] at heq; nlinarith
  · rw [nonUnitalPhaseCovRatePlus]; nlinarith
  · rw [nonUnitalPhaseCovRateMinus]; nlinarith

/-- `nonUnitalPhaseCovENMChannel` solves the time-local phase-covariant master equation. -/
theorem hasDerivAt_nonUnitalPhaseCovENMChannel (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun s ↦ nonUnitalPhaseCovENMChannel s ρ)
      (phaseCovariantGenerator (nonUnitalPhaseCovRateZ t) (nonUnitalPhaseCovRatePlus t)
        (nonUnitalPhaseCovRateMinus t) (nonUnitalPhaseCovENMChannel t ρ)) t := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ((2⁻¹ : ℂ) * (ρ 0 0 + ρ 1 1)) • 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := ((2⁻¹ : ℂ) * (ρ 0 0 - ρ 1 1)) • pauliBasis 2
  let C : Matrix (Fin 2) (Fin 2) ℂ := ((2⁻¹ : ℂ) * (ρ 0 0 + ρ 1 1)) • pauliBasis 2
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = b then 0 else ρ a b
  have hfun (s : ℝ) : nonUnitalPhaseCovENMChannel s ρ = A + nonUnitalPhaseCovEtaZ s • B +
      nonUnitalPhaseCovTauZ s • C + nonUnitalPhaseCovEtaPerp s • D := by
    ext a b; fin_cases a <;> fin_cases b <;> {
      simp only [Fin.zero_eta, Fin.mk_one, nonUnitalPhaseCovENMChannel_00,
        nonUnitalPhaseCovENMChannel_01, nonUnitalPhaseCovENMChannel_10,
        nonUnitalPhaseCovENMChannel_11, A, B, C, D, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, pauliBasis_two_apply, Matrix.of_apply, Complex.real_smul, smul_eq_mul,
        ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
      push_cast; ring }
  simp only [funext hfun]
  have hexp (c : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
    (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)
  have hexp1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by simpa using hexp (-1)
  have hτ : HasDerivAt nonUnitalPhaseCovTauZ ((1 - Real.exp (-t)) * Real.exp (-t)) t :=
    (((hexp1.const_sub 1).pow 2).div_const 2).congr_deriv (by push_cast; ring)
  have hηp : HasDerivAt nonUnitalPhaseCovEtaPerp ((-Real.exp (-t) - 2 * Real.exp (-2 * t)) / 2) t :=
    ((hexp1.add (hexp (-2))).div_const 2).congr_deriv (by ring)
  refine ((((hasDerivAt_const t A).add ((hexp (-3)).smul_const B)).add
    (hτ.smul_const C)).add (hηp.smul_const D)).congr_deriv ?_
  have he := phaseCovariantGenerator_entries (nonUnitalPhaseCovRateZ t)
    (nonUnitalPhaseCovRatePlus t) (nonUnitalPhaseCovRateMinus t) (nonUnitalPhaseCovENMChannel t ρ)
  have hu2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by simpa using exp_neg_mul_nat 2 t
  have hu3 : Real.exp (-3 * t) = Real.exp (-t) ^ 3 := by simpa using exp_neg_mul_nat 3 t
  have hden : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  have hoff : (-(2 * nonUnitalPhaseCovRateZ t + 3 / 2) * nonUnitalPhaseCovEtaPerp t : ℝ) =
      (-Real.exp (-t) - 2 * Real.exp (-2 * t)) / 2 := by
    simp only [nonUnitalPhaseCovRateZ, nonUnitalPhaseCovEtaPerp, hu2]; field_simp [hden]; ring
  have hsumR : (nonUnitalPhaseCovRatePlus t : ℂ) + (nonUnitalPhaseCovRateMinus t : ℂ) = 3 := by
    rw [← Complex.ofReal_add, show nonUnitalPhaseCovRatePlus t + nonUnitalPhaseCovRateMinus t = 3
      by simp [nonUnitalPhaseCovRatePlus, nonUnitalPhaseCovRateMinus]]; norm_num
  have hoffC : (((-Real.exp (-t) - 2 * Real.exp (-2 * t)) / 2 : ℝ) : ℂ) =
      -(2 * (nonUnitalPhaseCovRateZ t : ℂ) + 3 / 2) * (nonUnitalPhaseCovEtaPerp t : ℂ) := by
    rw [← hoff]; push_cast; ring
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      pauliBasis_two_apply, Matrix.of_apply, Complex.real_smul, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), B, C, D]
  · rw [he.1]; simp only [nonUnitalPhaseCovENMChannel_00, nonUnitalPhaseCovENMChannel_11,
      nonUnitalPhaseCovEtaZ, nonUnitalPhaseCovTauZ, nonUnitalPhaseCovRatePlus,
      nonUnitalPhaseCovRateMinus, hu3, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat]; ring
  · rw [he.2.2.1, nonUnitalPhaseCovENMChannel_01, hsumR, hoffC]; ring
  · rw [he.2.2.2, nonUnitalPhaseCovENMChannel_10, hsumR, hoffC]; ring
  · rw [he.2.1]; simp only [nonUnitalPhaseCovENMChannel_00, nonUnitalPhaseCovENMChannel_11,
      nonUnitalPhaseCovEtaZ, nonUnitalPhaseCovTauZ, nonUnitalPhaseCovRatePlus,
      nonUnitalPhaseCovRateMinus, hu3, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat]; ring

/-- On every subinterval $[a, b] \subseteq [0, \infty)$ with $a < b$, there exist
$a < t_1 < t_2 \le b$ admitting no completely positive intermediate map $\Phi$ with
$\mathcal{E}_{\mathrm{pc}}(t_2) = \Phi \circ \mathcal{E}_{\mathrm{pc}}(t_1)$. -/
theorem nonUnitalPhaseCovENMChannel_not_cpDivisible_subinterval {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : ∃ t₁ t₂ : ℝ, a < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      ¬ ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        IsCompletelyPositiveMap Φ ∧
          nonUnitalPhaseCovENMChannel t₂ = Φ.comp (nonUnitalPhaseCovENMChannel t₁) := by
  let t₁ : ℝ := (a + b) / 2; let u : ℝ := Real.exp (-t₁)
  have hu_pos : 0 < u := Real.exp_pos (-t₁)
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by simp only [t₁]; linarith)
  let δ : ℝ := min ((b - a) / 2) ((1 - u) / 4); let t₂ : ℝ := t₁ + δ
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨t₁, t₂, by simp only [t₁]; linarith, by simp only [t₂]; linarith,
    by have := min_le_left ((b - a) / 2) ((1 - u) / 4); simp only [t₂, t₁, δ]; linarith, ?_⟩
  rintro ⟨Φ, hΦ, hcomp⟩
  have hchoi := (isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef Φ).mp hΦ
  set r : ℝ := Real.exp (-δ); have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_ge : 1 - δ ≤ r := by linarith [Real.add_one_le_exp (-δ)]
  have hδ_le : δ ≤ (1 - u) / 4 := min_le_right _ _
  have hcomp_app (X : Matrix (Fin 2) (Fin 2) ℂ) :
      Φ (nonUnitalPhaseCovENMChannel t₁ X) = nonUnitalPhaseCovENMChannel t₂ X := by
    simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hcomp X).symm
  have hw : Real.exp (-t₂) = r * u := by simp only [t₂, neg_add, Real.exp_add, u, r]; ring
  have hηz1 : nonUnitalPhaseCovEtaZ t₁ = u ^ 3 := by
    simpa [nonUnitalPhaseCovEtaZ, u] using exp_neg_mul_nat 3 t₁
  have hηz2 : nonUnitalPhaseCovEtaZ t₂ = r ^ 3 * u ^ 3 := by
    rw [nonUnitalPhaseCovEtaZ, show (-3 : ℝ) * t₂ = -(3 : ℕ) * t₂ by norm_num,
      exp_neg_mul_nat 3, hw]; ring
  have hηp1 : nonUnitalPhaseCovEtaPerp t₁ = (u + u ^ 2) / 2 := by
    rw [nonUnitalPhaseCovEtaPerp, show (-2 : ℝ) * t₁ = -(2 : ℕ) * t₁ by norm_num, exp_neg_mul_nat 2]
  have hηp2 : nonUnitalPhaseCovEtaPerp t₂ = (r * u + (r * u) ^ 2) / 2 := by
    rw [nonUnitalPhaseCovEtaPerp, show (-2 : ℝ) * t₂ = -(2 : ℕ) * t₂ by norm_num,
      exp_neg_mul_nat 2, hw]
  have hΦ_diag :
      Φ (Matrix.single 0 0 1) 0 0 + Φ (Matrix.single 1 1 1) 1 1 = ((1 + r ^ 3 : ℝ) : ℂ) := by
    let τ₁ := nonUnitalPhaseCovTauZ t₁
    let X0 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![((1 + u ^ 3 - τ₁ : ℝ) : ℂ), (-(1 - u ^ 3 - τ₁) : ℝ)]
    let X1 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![(-(1 - u ^ 3 + τ₁) : ℝ), ((1 + u ^ 3 + τ₁ : ℝ) : ℂ)]
    have hX01 : nonUnitalPhaseCovENMChannel t₁ X0 = ((2 * u ^ 3 : ℝ) : ℂ) • Matrix.single 0 0 1 ∧
        nonUnitalPhaseCovENMChannel t₁ X1 = ((2 * u ^ 3 : ℝ) : ℂ) • Matrix.single 1 1 1 := by
      constructor <;> { ext i j; fin_cases i <;> fin_cases j <;> {
        simp only [Fin.zero_eta, Fin.mk_one, nonUnitalPhaseCovENMChannel_00,
          nonUnitalPhaseCovENMChannel_01, nonUnitalPhaseCovENMChannel_10,
          nonUnitalPhaseCovENMChannel_11, X0, X1, τ₁, hηz1, Matrix.diagonal_apply,
          Matrix.smul_apply, Matrix.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0),
          and_self, and_false, false_and]; push_cast; ring } }
    have h0 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hcomp_app X0)
    have h1 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) (hcomp_app X1)
    rw [hX01.1, map_smul] at h0; rw [hX01.2, map_smul] at h1
    simp only [Matrix.smul_apply, smul_eq_mul, nonUnitalPhaseCovENMChannel_00,
      nonUnitalPhaseCovENMChannel_11, hηz2, X0, X1, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte] at h0 h1
    have h2u : ((2 * u ^ 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * u ^ 3 ≠ 0)
    apply mul_left_cancel₀ h2u; push_cast at h0 h1 ⊢; linear_combination h0 + h1
  have hΦ_off (i j : Fin 2) (hij : i ≠ j) :
      Φ (Matrix.single i j 1) i j = ((r * (1 + r * u) / (1 + u) : ℝ) : ℂ) := by
    have hEij (s : ℝ) : nonUnitalPhaseCovENMChannel s (Matrix.single i j 1) =
        (nonUnitalPhaseCovEtaPerp s : ℂ) • Matrix.single i j 1 := by
      ext a b; fin_cases i <;> fin_cases j <;> try contradiction
      all_goals fin_cases a <;> fin_cases b <;> simp
    have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (hcomp_app (Matrix.single i j 1))
    rw [hEij t₁, hEij t₂, map_smul, hηp1, hηp2] at h
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, and_self, ↓reduceIte,
      mul_one] at h
    have hfac : (((u + u ^ 2) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : _ ≠ (0 : ℝ))
    have h1u_ne : (1 + (u : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + u ≠ 0)
    apply mul_left_cancel₀ hfac; rw [h]; push_cast; field_simp [h1u_ne]
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hv_nonneg := RCLike.nonneg_iff.mp (hchoi.dotProduct_mulVec_nonneg v) |>.1
  have hv_eval : star v ⬝ᵥ choiBipartiteMatrix Φ *ᵥ v = (2⁻¹ : ℂ) * (Φ (Matrix.single 0 0 1) 0 0 +
      Φ (Matrix.single 1 1 1) 1 1 - Φ (Matrix.single 0 1 1) 0 1 - Φ (Matrix.single 1 0 1) 1 0) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      choiBipartiteMatrix_apply, Fintype.card_fin, Nat.cast_ofNat, Pi.star_apply, v,
      Complex.real_smul]; norm_num; ring
  rw [hv_eval, hΦ_diag, hΦ_off 0 1 (by decide), hΦ_off 1 0 (by decide)] at hv_nonneg
  have hcast : (2⁻¹ : ℂ) * (((1 + r ^ 3 : ℝ) : ℂ) - ((r * (1 + r * u) / (1 + u) : ℝ) : ℂ) -
        ((r * (1 + r * u) / (1 + u) : ℝ) : ℂ)) =
      (((1 - r) * ((1 + u) + (u - 1) * r - (1 + u) * r ^ 2) / (2 * (1 + u)) : ℝ) : ℂ) := by
    have h1u : 1 + u ≠ 0 := by linarith
    push_cast; field_simp [h1u]; ring
  rw [hcast, RCLike.re_to_complex, Complex.ofReal_re] at hv_nonneg
  have hQ_neg : (1 + u) + (u - 1) * r - (1 + u) * r ^ 2 < 0 := by
    set s : ℝ := 1 - r
    rw [show (1 + u) + (u - 1) * r - (1 + u) * r ^ 2 =
        -(1 - u) + s * (3 + u) - (1 + u) * s ^ 2 by simp only [s]; ring]; nlinarith
  linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith : 0 < 1 - r) hQ_neg)
    (by linarith : 0 < 2 * (1 + u))]

/-- `nonUnitalPhaseCovENMChannel` is not CP-divisible on $[0, \infty)$. -/
theorem not_isCPDivisible_nonUnitalPhaseCovENMChannel :
    ¬ IsCPDivisible nonUnitalPhaseCovENMChannel := by
  rw [isCPDivisible_iff]; intro hCP
  obtain ⟨t₁, t₂, ht₁, ht₁₂, _, hno⟩ := nonUnitalPhaseCovENMChannel_not_cpDivisible_subinterval
    (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Φ, hΦ, hcomp⟩ := hCP ht₁.le ht₁₂.le; exact hno ⟨Φ, hΦ.isCompletelyPositiveMap, hcomp⟩

private lemma nonUnitalPhaseCovENMChannel_pauliBasis (s : ℝ) (j : Fin 3) :
    nonUnitalPhaseCovENMChannel s (pauliBasis j) =
      (![nonUnitalPhaseCovEtaPerp s, nonUnitalPhaseCovEtaPerp s, nonUnitalPhaseCovEtaZ s] j : ℂ) •
        pauliBasis j := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> {
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonUnitalPhaseCovENMChannel_00,
        nonUnitalPhaseCovENMChannel_01, nonUnitalPhaseCovENMChannel_10,
        nonUnitalPhaseCovENMChannel_11, pauliBasis_zero_apply, pauliBasis_one_apply,
        pauliBasis_two_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)] <;>
      push_cast <;> ring }

private lemma qubitBlochMatrix_nonUnitalPhaseCovENMChannel (s : ℝ) :
    qubitBlochMatrix (nonUnitalPhaseCovENMChannel s) =
      Matrix.diagonal
        ![nonUnitalPhaseCovEtaPerp s, nonUnitalPhaseCovEtaPerp s, nonUnitalPhaseCovEtaZ s] := by
  ext i j
  rw [qubitBlochMatrix_apply, nonUnitalPhaseCovENMChannel_pauliBasis s j, Matrix.mul_smul,
    trace_smul, trace_pauliBasis_mul_pauliBasis, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hij : i = j
  · simp [hij]; ring
  · simp [hij]

/-- The phase-covariant ENM channel `nonUnitalPhaseCovENMChannel` is **not** purely non-unital
non-Markovian (`arXiv_version.tex` L475): no CP-divisible unital quantum-channel family shares
its Bloch damping matrix $M(t)$. -/
theorem not_isPurelyNonUnitalNonMarkovian_nonUnitalPhaseCovENMChannel :
    ¬ IsPurelyNonUnitalNonMarkovian qubitGellMannBasis nonUnitalPhaseCovENMChannel := by
  rw [isPurelyNonUnitalNonMarkovian_iff]
  rintro ⟨⟨ℰ_u, hu_ch, hcp, hbloch⟩, _⟩
  let t₁ : ℝ := 1 / 2; let u : ℝ := Real.exp (-t₁)
  have hu_pos : 0 < u := Real.exp_pos (-t₁)
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by simp only [t₁]; norm_num)
  let δ : ℝ := min (1 / 2) ((1 - u) / 4); let t₂ : ℝ := t₁ + δ
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have ht₁0 : 0 ≤ t₁ := by simp only [t₁]; positivity
  have ht₁₂ : t₁ ≤ t₂ := by dsimp [t₂]; linarith
  have ht₂0 : 0 ≤ t₂ := ht₁0.trans ht₁₂
  obtain ⟨Φ, hΦ, hcomp⟩ := isCPDivisible_iff.mp hcp (t₁ := t₁) (t₂ := t₂) ht₁0 ht₁₂
  have hchoi := (isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef Φ).mp
    hΦ.isCompletelyPositiveMap
  set r : ℝ := Real.exp (-δ); have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_ge : 1 - δ ≤ r := by linarith [Real.add_one_le_exp (-δ)]
  have hδ_le : δ ≤ (1 - u) / 4 := min_le_right _ _
  have hw : Real.exp (-t₂) = r * u := by simp only [t₂, neg_add, Real.exp_add, u, r]; ring
  have hηz1 : nonUnitalPhaseCovEtaZ t₁ = u ^ 3 := by
    simpa [nonUnitalPhaseCovEtaZ, u] using exp_neg_mul_nat 3 t₁
  have hηz2 : nonUnitalPhaseCovEtaZ t₂ = r ^ 3 * u ^ 3 := by
    rw [nonUnitalPhaseCovEtaZ, show (-3 : ℝ) * t₂ = -(3 : ℕ) * t₂ by norm_num,
      exp_neg_mul_nat 3, hw]; ring
  have hηp1 : nonUnitalPhaseCovEtaPerp t₁ = (u + u ^ 2) / 2 := by
    rw [nonUnitalPhaseCovEtaPerp, show (-2 : ℝ) * t₁ = -(2 : ℕ) * t₁ by norm_num, exp_neg_mul_nat 2]
  have hηp2 : nonUnitalPhaseCovEtaPerp t₂ = (r * u + (r * u) ^ 2) / 2 := by
    rw [nonUnitalPhaseCovEtaPerp, show (-2 : ℝ) * t₂ = -(2 : ℕ) * t₂ by norm_num,
      exp_neg_mul_nat 2, hw]
  have hcomp_bloch := (blochComposition_eq qubitGellMannBasis (Φ₂₁ := Φ) (Φ₁₀ := ℰ_u t₁)
    (hu_ch t₁ ht₁0).1.isStarPreservingMap (hu_ch t₁ ht₁0).1.isTracePreservingMap).1
  rw [← hcomp, ← hbloch t₁ ht₁0, ← hbloch t₂ ht₂0, ← qubitBlochMatrix_def,
    ← qubitBlochMatrix_def, ← qubitBlochMatrix_def, qubitBlochMatrix_nonUnitalPhaseCovENMChannel,
    qubitBlochMatrix_nonUnitalPhaseCovENMChannel] at hcomp_bloch
  have hηp1_ne : nonUnitalPhaseCovEtaPerp t₁ ≠ 0 := by rw [hηp1]; positivity
  have hηz1_ne : nonUnitalPhaseCovEtaZ t₁ ≠ 0 := by rw [hηz1]; positivity
  have hMΦ : qubitBlochMatrix Φ = Matrix.diagonal
      ![r * (1 + r * u) / (1 + u), r * (1 + r * u) / (1 + u), r ^ 3] := by
    ext i j
    have he := congr_fun (congr_fun hcomp_bloch i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_apply] at he
    have hj_ne : (![nonUnitalPhaseCovEtaPerp t₁, nonUnitalPhaseCovEtaPerp t₁,
        nonUnitalPhaseCovEtaZ t₁] : Fin 3 → ℝ) j ≠ 0 := by
      fin_cases j <;> simpa using ‹_›
    have hsolve : qubitBlochMatrix Φ i j =
        (if i = j then ![nonUnitalPhaseCovEtaPerp t₂, nonUnitalPhaseCovEtaPerp t₂,
          nonUnitalPhaseCovEtaZ t₂] i else 0) /
        ![nonUnitalPhaseCovEtaPerp t₁, nonUnitalPhaseCovEtaPerp t₁, nonUnitalPhaseCovEtaZ t₁] j :=
      eq_div_of_mul_eq hj_ne he.symm
    rw [hsolve]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp only [Fin.reduceFinMk, Matrix.diagonal_apply, ↓reduceIte,
        (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
        (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_div]
    · rw [hηp2, hηp1]; field_simp [(by positivity : 1 + u ≠ 0)]
    · rw [hηp2, hηp1]; field_simp [(by positivity : 1 + u ≠ 0)]
    · rw [hηz2, hηz1]; field_simp [pow_ne_zero 3 hu_pos.ne']
  have hΦ1 : Φ 1 = 1 := by
    have h1 := LinearMap.congr_fun hcomp 1
    rw [LinearMap.comp_apply, isUnitalMap_iff.mp (hu_ch t₁ ht₁0).2,
      isUnitalMap_iff.mp (hu_ch t₂ (by linarith)).2] at h1
    exact h1.symm
  have hΦ_pauli (j : Fin 3) : Φ (pauliBasis j) = (qubitBlochMatrix Φ j j : ℂ) • pauliBasis j := by
    have hY_herm : (Φ (pauliBasis j)).IsHermitian :=
      hΦ.isHermitian (isHermitian_pauliBasis j)
    have hY_tr : (Φ (pauliBasis j)).trace = 0 := by
      rw [hΦ.isTracePreservingMap (pauliBasis j), trace_pauliBasis]
    have hdec := qubitGellMannBasis.decomp (Φ (pauliBasis j))
    rw [hY_tr, mul_zero, zero_smul, zero_add] at hdec
    have hterm (i : Fin 3) : (qubitGellMannBasis.gen i * Φ (pauliBasis j)).trace •
        qubitGellMannBasis.gen i = (qubitBlochMatrix Φ i j : ℂ) • pauliBasis i := by
      have him : (pauliBasis i * Φ (pauliBasis j)).trace.im = 0 := by
        have hc : star (pauliBasis i * Φ (pauliBasis j)).trace =
            (pauliBasis i * Φ (pauliBasis j)).trace := by
          rw [← trace_conjTranspose, conjTranspose_mul, (isHermitian_pauliBasis i).eq,
            hY_herm.eq, trace_mul_comm]
        exact Complex.conj_eq_iff_im.mp hc
      have hre : (pauliBasis i * Φ (pauliBasis j)).trace =
          ((2 * qubitBlochMatrix Φ i j : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [qubitBlochMatrix_apply, him]
      rw [qubitGellMannBasis_gen, Matrix.smul_mul, trace_smul, hre, Complex.real_smul,
        ← Complex.coe_smul ((Real.sqrt 2)⁻¹ : ℝ) (pauliBasis i), smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      ring_nf
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      ring
    conv_lhs => rw [hdec]
    simp_rw [hterm]
    rw [Finset.sum_eq_single j]
    · intro i _ hij; rw [hMΦ, Matrix.diagonal_apply_ne _ hij, Complex.ofReal_zero, zero_smul]
    · simp
  have hsingle00 : Matrix.single (0 : Fin 2) 0 (1 : ℂ) = (2⁻¹ : ℂ) • (1 + pauliBasis 2) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliBasis_two_apply]; norm_num
  have hsingle11 : Matrix.single (1 : Fin 2) 1 (1 : ℂ) = (2⁻¹ : ℂ) • (1 - pauliBasis 2) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliBasis_two_apply]; norm_num
  have hΦ_diag :
      Φ (Matrix.single 0 0 1) 0 0 + Φ (Matrix.single 1 1 1) 1 1 = ((1 + r ^ 3 : ℝ) : ℂ) := by
    rw [hsingle00, hsingle11, map_smul, map_smul, map_add, map_sub, hΦ1, hΦ_pauli 2, hMΦ]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      pauliBasis_two_apply, ↓reduceIte, (by decide : ¬ (1 : Fin 2) = 0), smul_eq_mul]
    push_cast; ring
  have hΦ01 : Φ (Matrix.single 0 1 1) 0 1 = ((r * (1 + r * u) / (1 + u) : ℝ) : ℂ) := by
    rw [← adLowering_eq_single, adLowering, map_smul, map_add, map_smul, hΦ_pauli 0, hΦ_pauli 1,
      hMΦ]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.add_apply, pauliBasis_zero_apply, pauliBasis_one_apply,
      (by decide : ¬ (0 : Fin 2) = 1), ↓reduceIte, smul_eq_mul]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hΦ10 : Φ (Matrix.single 1 0 1) 1 0 = ((r * (1 + r * u) / (1 + u) : ℝ) : ℂ) := by
    rw [← adRaising_eq_single, adRaising, map_smul, map_sub, map_smul, hΦ_pauli 0, hΦ_pauli 1,
      hMΦ]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.sub_apply, pauliBasis_zero_apply, pauliBasis_one_apply,
      (by decide : ¬ (1 : Fin 2) = 0), ↓reduceIte, smul_eq_mul]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hv_nonneg := RCLike.nonneg_iff.mp (hchoi.dotProduct_mulVec_nonneg v) |>.1
  have hv_eval : star v ⬝ᵥ choiBipartiteMatrix Φ *ᵥ v = (2⁻¹ : ℂ) * (Φ (Matrix.single 0 0 1) 0 0 +
      Φ (Matrix.single 1 1 1) 1 1 - Φ (Matrix.single 0 1 1) 0 1 - Φ (Matrix.single 1 0 1) 1 0) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      choiBipartiteMatrix_apply, Fintype.card_fin, Nat.cast_ofNat, Pi.star_apply, v,
      Complex.real_smul]; norm_num; ring
  rw [hv_eval, hΦ_diag, hΦ01, hΦ10] at hv_nonneg
  have hcast : (2⁻¹ : ℂ) * (((1 + r ^ 3 : ℝ) : ℂ) - ((r * (1 + r * u) / (1 + u) : ℝ) : ℂ) -
        ((r * (1 + r * u) / (1 + u) : ℝ) : ℂ)) =
      (((1 - r) * ((1 + u) + (u - 1) * r - (1 + u) * r ^ 2) / (2 * (1 + u)) : ℝ) : ℂ) := by
    have h1u : 1 + u ≠ 0 := by linarith
    push_cast; field_simp [h1u]; ring
  rw [hcast, RCLike.re_to_complex, Complex.ofReal_re] at hv_nonneg
  have hQ_neg : (1 + u) + (u - 1) * r - (1 + u) * r ^ 2 < 0 := by
    set s : ℝ := 1 - r
    rw [show (1 + u) + (u - 1) * r - (1 + u) * r ^ 2 =
        -(1 - u) + s * (3 + u) - (1 + u) * s ^ 2 by simp only [s]; ring]; nlinarith
  linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith : 0 < 1 - r) hQ_neg)
    (by linarith : 0 < 2 * (1 + u))]

/-! ### 3. Ququart Direct-Sum Non-Unital Eternally Non-Markovian Channel -/

/-- Ququart ($2 \oplus 2$) direct-sum superoperator generator $\mathcal{L}_{01} \oplus
\mathcal{L}_{23}$ on `Fin 2 ⊕ Fin 2`. -/
def ququartDirectSumGenerator (ℒ₀₁ ℒ₂₃ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    Module.End ℂ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) where
  toFun ρ := Matrix.fromBlocks (ℒ₀₁ ρ.toBlocks₁₁) 0 0 (ℒ₂₃ ρ.toBlocks₂₂)
  map_add' ρ₁ ρ₂ := by
    rw [show (ρ₁ + ρ₂).toBlocks₁₁ = ρ₁.toBlocks₁₁ + ρ₂.toBlocks₁₁ by rfl,
      show (ρ₁ + ρ₂).toBlocks₂₂ = ρ₁.toBlocks₂₂ + ρ₂.toBlocks₂₂ by rfl, map_add, map_add,
      Matrix.fromBlocks_add, add_zero]
  map_smul' c ρ := by
    rw [RingHom.id_apply, show (c • ρ).toBlocks₁₁ = c • ρ.toBlocks₁₁ by rfl,
      show (c • ρ).toBlocks₂₂ = c • ρ.toBlocks₂₂ by rfl, map_smul, map_smul,
      Matrix.fromBlocks_smul, smul_zero]

@[simp] theorem ququartDirectSumGenerator_apply (ℒ₀₁ ℒ₂₃ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (ρ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : ququartDirectSumGenerator ℒ₀₁ ℒ₂₃ ρ =
      Matrix.fromBlocks (ℒ₀₁ ρ.toBlocks₁₁) 0 0 (ℒ₂₃ ρ.toBlocks₂₂) := by rfl

/-- `ququartDirectSumGenerator ℒ₀₁ ℒ₂₃` is unital-generating iff both block summands are. -/
theorem isUnitalGenerator_ququartDirectSumGenerator_iff
    (ℒ₀₁ ℒ₂₃ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    IsUnitalGenerator (ququartDirectSumGenerator ℒ₀₁ ℒ₂₃) ↔
      IsUnitalGenerator ℒ₀₁ ∧ IsUnitalGenerator ℒ₂₃ := by
  rw [isUnitalGenerator_iff, isUnitalGenerator_iff, isUnitalGenerator_iff,
    ququartDirectSumGenerator_apply]
  have h1₁ : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).toBlocks₁₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1₂ : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).toBlocks₂₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h1₁, h1₂]; refine ⟨fun h ↦ ⟨(congr_arg Matrix.toBlocks₁₁ h).trans rfl,
    (congr_arg Matrix.toBlocks₂₂ h).trans rfl⟩,
    fun ⟨h1, h2⟩ ↦ by ext r s; rcases r with r | r <;> rcases s with s | s <;> simp [h1, h2]⟩

/-- Standard two-element qubit amplitude-damping Kraus family with damping parameter $\lambda$. -/
def qubitADKrausSimple (lam : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.single 0 0 1 + (Real.sqrt (1 - lam) : ℂ) • Matrix.single 1 1 1
  | 1 => (Real.sqrt lam : ℂ) • Matrix.single 0 1 1

private lemma sum_conjTranspose_mul_qubitADKrausSimple {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∑ l : Fin 2, (qubitADKrausSimple lam l)ᴴ * qubitADKrausSimple lam l = 1 := by
  have hsq1 : Real.sqrt (1 - lam) * Real.sqrt (1 - lam) = 1 - lam :=
    Real.mul_self_sqrt (by linarith)
  have hsq2 : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt h0
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, qubitADKrausSimple, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.single_apply,
      Matrix.one_apply]
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), and_self,
      and_false, false_and, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Complex.star_def,
      Complex.conj_ofReal]
    exact_mod_cast (by linear_combination hsq1 + hsq2 :
      Real.sqrt (1 - lam) * Real.sqrt (1 - lam) + Real.sqrt lam * Real.sqrt lam = 1)

/-- Padded $4 \times 4$ Pauli Kraus operators $M_1 = \sqrt{2k}\,I_4$, $M_2 = \sqrt{k}\sigma_X
\oplus I_2$, and $M_3 = \sqrt{k}\sigma_Y \oplus I_2$. -/
def literalQuquartM (k : ℝ) : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => (Real.sqrt (2 * k) : ℂ) • 1
  | 1 => Matrix.fromBlocks ((Real.sqrt k : ℂ) • pauliBasis 0) 0 0 1
  | 2 => Matrix.fromBlocks ((Real.sqrt k : ℂ) • pauliBasis 1) 0 0 1

/-- Padded $4 \times 4$ amplitude-damping Kraus operators $N_l = I_2 \oplus K_l$. -/
def literalQuquartN (lam : ℝ) : Fin 2 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fun l ↦ Matrix.fromBlocks 1 0 0 (qubitADKrausSimple lam l)

/-- For all $c \ge 0$, $t \ge 0$, and $\lambda \in \mathbb{R}$, the literal product Kraus family
$\{M_j N_l\}_{(j,l)}$ is not trace-preserving. -/
theorem literalQuquartKraus_not_tracePreserving {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (lam : ℝ) :
    ¬ IsTracePreservingMap (krausChannel (fun p : Fin 3 × Fin 2 ↦
        literalQuquartM (enmPauliParam c t) p.1 * literalQuquartN lam p.2)) := by
  intro htr; set k : ℝ := enmPauliParam c t
  have hk_nonneg : 0 ≤ k := by
    simp only [k, enmPauliParam_def]
    linarith [Real.exp_le_one_iff.mpr (show -c * t ≤ 0 by nlinarith)]
  let ρ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.single (Sum.inr 0) (Sum.inr 0) 1
  have happ := congr_arg Complex.re (htr ρ)
  have hre : ((krausChannel (fun p : Fin 3 × Fin 2 ↦
      literalQuquartM k p.1 * literalQuquartN lam p.2) ρ).trace).re = 2 * k + 2 := by
    simp only [krausChannel_apply, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.sum_apply,
      Matrix.mul_apply, literalQuquartM, literalQuquartN, qubitADKrausSimple, ρ,
      Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.zero_apply, Matrix.single_apply, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, map_one, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
      (by decide : (1 : Fin 2) ≠ 0), Sum.inr.injEq, reduceCtorEq, and_self, and_false, false_and,
      mul_zero, zero_mul, mul_one, add_zero, zero_add, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, sub_zero]
    linarith [Real.mul_self_sqrt (show 0 ≤ 2 * k by linarith)]
  have hρ_re : ρ.trace.re = 1 := by simp [ρ, Matrix.trace]
  linarith

/-- Direct-sum ququart Kraus family indexed by `Fin 3 ⊕ Fin 2`. -/
def ququartDirectSumKraus (c t lam : ℝ) : Fin 3 ⊕ Fin 2 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | Sum.inl j => Matrix.fromBlocks (enmPauliKraus (enmPauliParam (2 * c) t) j) 0 0 0
  | Sum.inr l => Matrix.fromBlocks 0 0 0 (qubitADKrausSimple lam l)

/-- Repaired direct-sum ququart channel $\mathcal{E}_{\mathrm{ENM}}(c, t) \oplus
\mathcal{E}_{\mathrm{AD}}(\lambda)$ on `Fin 2 ⊕ Fin 2`. -/
def ququartDirectSumChannel (c t lam : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  krausChannel (ququartDirectSumKraus c t lam)

theorem ququartDirectSumChannel_def (c t lam : ℝ) :
    ququartDirectSumChannel c t lam = krausChannel (ququartDirectSumKraus c t lam) := by rfl

/-- Block-diagonal action of `ququartDirectSumChannel` on $2 \oplus 2$ blocks. -/
theorem ququartDirectSumChannel_apply_blocks (c t lam : ℝ)
    (ρ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    ququartDirectSumChannel c t lam ρ = Matrix.fromBlocks (enmPauliChannel c t ρ.toBlocks₁₁) 0 0
      (krausChannel (qubitADKrausSimple lam) ρ.toBlocks₂₂) := by
  ext r s; rcases r with r | r <;> rcases s with s | s <;>
    simp [ququartDirectSumChannel_def, enmPauliChannel_def, krausChannel_apply,
      Fintype.sum_sum_type, ququartDirectSumKraus, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

/-- For $c \ge 0$, $t \ge 0$, and $\lambda \in [0, 1]$, `ququartDirectSumChannel c t lam` is a
CPTP quantum channel. -/
theorem isQuantumChannel_ququartDirectSumChannel {c t lam : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsQuantumChannel (ququartDirectSumChannel c t lam) := by
  have hE_tp := (isQuantumChannel_enmPauliChannel hc ht).1.isTracePreservingMap
  have hsumE : ∑ j : Fin 3, (enmPauliKraus (enmPauliParam (2 * c) t) j)ᴴ *
      enmPauliKraus (enmPauliParam (2 * c) t) j = 1 := by
    ext a b; have htr := hE_tp (Matrix.single b a 1)
    rw [enmPauliChannel_def, krausChannel_apply, trace_sum] at htr
    have hcyc (j : Fin 3) : (enmPauliKraus (enmPauliParam (2 * c) t) j * Matrix.single b a 1 *
        (enmPauliKraus (enmPauliParam (2 * c) t) j)ᴴ).trace =
        ((enmPauliKraus (enmPauliParam (2 * c) t) j)ᴴ *
        enmPauliKraus (enmPauliParam (2 * c) t) j * Matrix.single b a 1).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    simp only [hcyc, ← trace_sum, ← Finset.sum_mul] at htr
    fin_cases a <;> fin_cases b <;> simpa [Fin.zero_eta, Fin.mk_one, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply] using htr
  have hsumA := sum_conjTranspose_mul_qubitADKrausSimple hlam0 hlam1
  refine isQuantumChannel_krausChannel ?_; rw [Fintype.sum_sum_type]
  have hL : (∑ j : Fin 3, (ququartDirectSumKraus c t lam (.inl j))ᴴ *
      ququartDirectSumKraus c t lam (.inl j)) = Matrix.fromBlocks 1 0 0 0 := by
    ext r s; rcases r with r | r <;> rcases s with s | s <;>
      simp [Matrix.sum_apply, ququartDirectSumKraus, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply]
    simpa [Matrix.sum_apply] using congr_arg (fun M ↦ M r s) hsumE
  have hR : (∑ l : Fin 2, (ququartDirectSumKraus c t lam (.inr l))ᴴ *
      ququartDirectSumKraus c t lam (.inr l)) = Matrix.fromBlocks 0 0 0 1 := by
    ext r s; rcases r with r | r <;> rcases s with s | s <;>
      simp [Matrix.sum_apply, ququartDirectSumKraus, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply]
    simpa [Matrix.sum_apply] using congr_arg (fun M ↦ M r s) hsumA
  rw [hL, hR, Matrix.fromBlocks_add]
  simp only [add_zero, zero_add, Matrix.fromBlocks_one]

/-- For every $\lambda > 0$, `ququartDirectSumChannel c t lam` is genuinely non-unital. -/
theorem not_isUnitalMap_ququartDirectSumChannel (c t : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsUnitalMap (ququartDirectSumChannel c t lam) := by
  rw [isUnitalMap_iff]; intro h
  have hent := congr_arg
    (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ ↦ (M (Sum.inr 0) (Sum.inr 0)).re) h
  rw [ququartDirectSumChannel_apply_blocks,
    show (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).toBlocks₂₂ = 1
      by ext i j; fin_cases i <;> fin_cases j <;> rfl] at hent
  exact (Real.sqrt_pos.mpr hlam).ne' (by
    simpa [krausChannel_apply, Fin.sum_univ_two, qubitADKrausSimple, Matrix.mul_apply,
      Matrix.single_apply] using hent)

/-- For every $c > 0$ and any schedule $\lambda : \mathbb{R} \to \mathbb{R}$, the ququart
direct-sum family `t ↦ ququartDirectSumChannel c t (lam t)` is eternally CP-indivisible. -/
theorem isEternallyCPIndivisible_ququartDirectSumChannel {c : ℝ} (hc : 0 < c) (lam : ℝ → ℝ) :
    IsEternallyCPIndivisible (fun t ↦ ququartDirectSumChannel c t (lam t)) := by
  rw [isEternallyCPIndivisible_iff]; intro t₁ t₂ ht₁ ht₁₂ ⟨Φ, hΦ, hcomp⟩
  let Z : Matrix (Fin 2) (Fin 2) ℂ := 0
  let Φ_inl : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ (Φ (Matrix.fromBlocks X Z Z Z)).toBlocks₁₁
      map_add' := fun X Y ↦ by
        rw [show Matrix.fromBlocks (X + Y) Z Z Z = Matrix.fromBlocks X Z Z Z +
            Matrix.fromBlocks Y Z Z Z by rw [Matrix.fromBlocks_add, add_zero], map_add]; rfl
      map_smul' := fun z X ↦ by
        rw [RingHom.id_apply, show Matrix.fromBlocks (z • X) Z Z Z = z • Matrix.fromBlocks X Z Z Z
          by rw [Matrix.fromBlocks_smul, smul_zero], map_smul]; rfl }
  have hCP_inl : IsCompletelyPositiveMap Φ_inl := by
    rw [isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef]
    have hC := (isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef Φ).mp hΦ
    let emb : Fin 2 × Fin 2 → (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) := fun p ↦ (.inl p.1, .inl p.2)
    rw [show choiBipartiteMatrix Φ_inl = (2 : ℝ) • (choiBipartiteMatrix Φ).submatrix emb emb by
      ext p q
      have hsingle : Matrix.single (Sum.inl p.1 : Fin 2 ⊕ Fin 2) (Sum.inl q.1) (1 : ℂ) =
          Matrix.fromBlocks (Matrix.single p.1 q.1 1) Z Z Z := by
        ext r s; rcases r with r | r <;> rcases s with s | s <;> simp [Z, Matrix.single_apply]
      simp only [choiBipartiteMatrix_apply, Matrix.smul_apply, Matrix.submatrix_apply, emb,
        Fintype.card_sum, Fintype.card_fin, hsingle, Φ_inl, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toBlocks₁₁, Matrix.of_apply, smul_smul]; congr 1; norm_num]
    exact (hC.submatrix emb).smul (by norm_num)
  have hcomp_inl : enmPauliChannel c t₂ = Φ_inl.comp (enmPauliChannel c t₁) := by
    ext X i j; have happ := LinearMap.congr_fun hcomp (Matrix.fromBlocks X Z Z Z)
    simp only [LinearMap.comp_apply, ququartDirectSumChannel_apply_blocks,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, Z, map_zero] at happ
    exact congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (congr_arg Matrix.toBlocks₁₁ happ)
  exact (isEternallyCPIndivisible_iff.mp (isEternallyCPIndivisible_enmPauliChannel hc))
    ht₁ ht₁₂ ⟨Φ_inl, hCP_inl, hcomp_inl⟩

private lemma krausChannel_qubitADKrausSimple_entries {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausChannel (qubitADKrausSimple lam) σ 0 0 = σ 0 0 + (lam : ℂ) * σ 1 1 ∧
      krausChannel (qubitADKrausSimple lam) σ 1 1 = ((1 - lam : ℝ) : ℂ) * σ 1 1 ∧
      krausChannel (qubitADKrausSimple lam) σ 0 1 = (Real.sqrt (1 - lam) : ℂ) * σ 0 1 ∧
      krausChannel (qubitADKrausSimple lam) σ 1 0 = (Real.sqrt (1 - lam) : ℂ) * σ 1 0 := by
  have hsq1 : (Real.sqrt (1 - lam) : ℂ) ^ 2 = 1 - (lam : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
  have hsq2 : (Real.sqrt lam : ℂ) ^ 2 = (lam : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
  have hc0 : (qubitADKrausSimple lam 0)ᴴ = qubitADKrausSimple lam 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qubitADKrausSimple]
  have hc1 : (qubitADKrausSimple lam 1)ᴴ = (Real.sqrt lam : ℂ) • Matrix.single 1 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qubitADKrausSimple]
  rw [krausChannel_apply, Fin.sum_univ_two, hc0, hc1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    simp only [qubitADKrausSimple, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), and_self, and_false,
      false_and]
    push_cast)
  · ring_nf; rw [hsq2]
  · ring_nf; rw [hsq1]; ring
  · ring
  · ring

private lemma hasDerivAt_qubitADKrausSimple {lam : ℝ → ℝ} {dlam t : ℝ}
    (hlam0 : 0 < lam t) (hlam1 : lam t < 1) (hd : HasDerivAt lam dlam t)
    (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun s ↦ krausChannel (qubitADKrausSimple (lam s)) σ)
      (((dlam / (1 - lam t) : ℝ) : ℂ) •
        gklsGenerator 0 ![adLowering] (krausChannel (qubitADKrausSimple (lam t)) σ)) t := by
  have hev : ∀ᶠ s in nhds t, 0 ≤ lam s ∧ lam s ≤ 1 := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hlam0),
      hd.continuousAt.eventually (gt_mem_nhds hlam1)] with s hs0 hs1
    exact ⟨hs0.le, hs1.le⟩
  have h1lam_pos : 0 < 1 - lam t := sub_pos.mpr hlam1
  have h1lamC_ne : (1 - (lam t : ℂ)) ≠ 0 := by exact_mod_cast h1lam_pos.ne'
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i j 1
  have hd_mat (M : Matrix (Fin 2) (Fin 2) ℂ) :
      M 0 0 • E 0 0 + M 0 1 • E 0 1 + M 1 0 • E 1 0 + M 1 1 • E 1 1 = M := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E]
  have hd_lamC : HasDerivAt (fun s ↦ (lam s : ℂ)) (dlam : ℂ) t :=
    ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hd_1lamC : HasDerivAt (fun s ↦ ((1 - lam s : ℝ) : ℂ)) (-(dlam : ℂ)) t :=
    (ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd.const_sub 1)).congr_deriv (by simp)
  have hd_sqrt : HasDerivAt (fun s ↦ (Real.sqrt (1 - lam s) : ℂ))
      (-(((dlam / (1 - lam t) : ℝ) : ℂ) / 2) * (Real.sqrt (1 - lam t) : ℂ)) t := by
    have hdR : HasDerivAt (fun s ↦ Real.sqrt (1 - lam s))
        (-(dlam / (1 - lam t)) / 2 * Real.sqrt (1 - lam t)) t := by
      refine ((hd.const_sub 1).sqrt h1lam_pos.ne').congr_deriv ?_
      have hsqrt_ne : Real.sqrt (1 - lam t) ≠ 0 := (Real.sqrt_pos.mpr h1lam_pos).ne'
      have hsq : Real.sqrt (1 - lam t) ^ 2 = 1 - lam t := Real.sq_sqrt h1lam_pos.le
      field_simp [hsqrt_ne, h1lam_pos.ne']
      rw [hsq]
    exact (ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdR).congr_deriv (by simp; ring)
  have h00 : HasDerivAt (fun s ↦ krausChannel (qubitADKrausSimple (lam s)) σ 0 0)
      ((dlam : ℂ) * σ 1 1) t :=
    ((hasDerivAt_const t (σ 0 0)).add (hd_lamC.mul_const (σ 1 1))).congr_of_eventuallyEq
      (hev.mono fun s hs ↦ (krausChannel_qubitADKrausSimple_entries hs.1 hs.2 σ).1)
      |>.congr_deriv (by simp)
  have h11 : HasDerivAt (fun s ↦ krausChannel (qubitADKrausSimple (lam s)) σ 1 1)
      (-(dlam : ℂ) * σ 1 1) t :=
    (hd_1lamC.mul_const (σ 1 1)).congr_of_eventuallyEq
      (hev.mono fun s hs ↦ (krausChannel_qubitADKrausSimple_entries hs.1 hs.2 σ).2.1)
  have h01 : HasDerivAt (fun s ↦ krausChannel (qubitADKrausSimple (lam s)) σ 0 1)
      (-(((dlam / (1 - lam t) : ℝ) : ℂ) / 2) *
        ((Real.sqrt (1 - lam t) : ℂ) * σ 0 1)) t := by
    simpa [mul_assoc] using (hd_sqrt.mul_const (σ 0 1)).congr_of_eventuallyEq
      (hev.mono fun s hs ↦ (krausChannel_qubitADKrausSimple_entries hs.1 hs.2 σ).2.2.1)
  have h10 : HasDerivAt (fun s ↦ krausChannel (qubitADKrausSimple (lam s)) σ 1 0)
      (-(((dlam / (1 - lam t) : ℝ) : ℂ) / 2) *
        ((Real.sqrt (1 - lam t) : ℂ) * σ 1 0)) t := by
    simpa [mul_assoc] using (hd_sqrt.mul_const (σ 1 0)).congr_of_eventuallyEq
      (hev.mono fun s hs ↦ (krausChannel_qubitADKrausSimple_entries hs.1 hs.2 σ).2.2.2)
  have hcomb := (((h00.smul_const (E 0 0)).add (h01.smul_const (E 0 1))).add
    (h10.smul_const (E 1 0))).add (h11.smul_const (E 1 1))
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only [Pi.add_apply]; exact (hd_mat _).symm)).congr_deriv ?_
  obtain ⟨e00, e11, e01, e10⟩ := krausChannel_qubitADKrausSimple_entries hlam0.le hlam1.le σ
  have hgkls : gklsGenerator 0 ![adLowering] (krausChannel (qubitADKrausSimple (lam t)) σ) =
      adLowering * krausChannel (qubitADKrausSimple (lam t)) σ * adRaising - (1 / 2 : ℂ) •
        (adRaising * adLowering * krausChannel (qubitADKrausSimple (lam t)) σ +
          krausChannel (qubitADKrausSimple (lam t)) σ * adRaising * adLowering) := by
    simp [gklsGenerator_apply, Matrix.mul_assoc]
  rw [hgkls, adLowering_eq_single, adRaising_eq_single]
  ext a b; fin_cases a <;> fin_cases b <;> {
    simp only [Fin.zero_eta, Fin.mk_one, E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, smul_eq_mul, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), and_self, and_false,
      false_and, e00, e11, e01, e10]
    push_cast; field_simp [h1lamC_ne]; ring }

/-- Master-equation derivative for `ququartDirectSumChannel`: on $(0, \infty)$
with $\lambda(t) \in (0, 1)$, `ququartDirectSumChannel c t (lam t)` solves the direct-sum GKLS
generator combining `pauliMasterGenerator (enmPauliRates c t)` on the lower qubit block and
amplitude damping on the upper qubit block. -/
theorem hasDerivAt_ququartDirectSumChannel {c : ℝ} (hc : 0 ≤ c) {lam : ℝ → ℝ} {dlam t : ℝ}
    (ht : 0 < t) (hlam0 : 0 < lam t) (hlam1 : lam t < 1) (hd : HasDerivAt lam dlam t)
    (ρ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    HasDerivAt (fun s ↦ ququartDirectSumChannel c s (lam s) ρ)
      (ququartDirectSumGenerator (pauliMasterGenerator (enmPauliRates c t))
        (((dlam / (1 - lam t) : ℝ) : ℂ) • gklsGenerator 0 ![adLowering])
        (ququartDirectSumChannel c t (lam t) ρ)) t := by
  let L₁ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    { toFun := fun A ↦ Matrix.fromBlocks A 0 0 0
      map_add' := fun A B ↦ by rw [Matrix.fromBlocks_add, add_zero]
      map_smul' := fun r A ↦ by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.fromBlocks_smul, smul_zero] }
  let L₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    { toFun := fun B ↦ Matrix.fromBlocks 0 0 0 B
      map_add' := fun A B ↦ by rw [Matrix.fromBlocks_add, add_zero]
      map_smul' := fun r A ↦ by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.fromBlocks_smul, smul_zero] }
  have hd1 := L₁.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_enmPauliChannel hc ht ρ.toBlocks₁₁)
  have hd2 := L₂.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_qubitADKrausSimple hlam0 hlam1 hd ρ.toBlocks₂₂)
  refine ((hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
    ?_
  · rw [ququartDirectSumChannel_apply_blocks]
    dsimp only [Pi.add_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap', L₁, L₂,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.fromBlocks_add, add_zero, zero_add]
  · rw [ququartDirectSumGenerator_apply, ququartDirectSumChannel_apply_blocks]
    dsimp only [Pi.add_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap', L₁, L₂,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_add,
      add_zero, zero_add, LinearMap.smul_apply]

end Papers.arxiv_2203_10625
