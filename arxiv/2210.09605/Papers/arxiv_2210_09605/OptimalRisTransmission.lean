module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder
public import Papers.arxiv_2210_09605.TwoStageProtocol

/-!
# Optimal Single-User RIS Transmission Phase Design and Perturbation Expansion

This module formalizes the optimal single-user RIS transmission phase design and phase-error
perturbation bounds from Chelsea L. Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase
Design for RIS Channel Estimation* (`arXiv:2210.09605v1`), reusing `ProbabilityTheory.unitPhase`
from `PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder`. All declarations
and proofs hold under standard Lean axioms.

## Main declarations

* `alignmentNu` and `optimalRisPhaseDiag`: coherent BS-UE alignment phase $\nu$ (built on
  canonical `ProbabilityTheory.unitPhase`) and optimal RIS transmission phase matrix
  $\boldsymbol{\Phi}^* = \nu\,\mathrm{diag}(\mathbf{a}^{\mathrm{R}})
  \mathrm{diag}(\exp(j \angle \mathbf{h}^{\mathrm{RU}\dagger}))$, together with unitarity
  $\boldsymbol{\Phi}^* (\boldsymbol{\Phi}^*)^\dagger = \mathbf{I}_N$ and coherent LoS
  beam-alignment identity `losChannelBR_mul_optimalRisPhaseDiag_mulVec`.
* `phaseErrorDiag` and `perturbedRisPhaseDiag`: phase-error perturbation matrix
  $\mathrm{diag}(\exp(j \mathbf{e}))$ and phase-perturbed RIS transmission matrix
  $\bar{\boldsymbol{\Phi}} = \boldsymbol{\Phi}^* \mathrm{diag}(\exp(j \mathbf{e}))$.
* `losChannelBR_mul_perturbedRisPhaseDiag_mulVec`, `norm_sq_totalChannel_perturbed_expand`,
  `norm_sq_totalChannel_perturbed_le`, and `norm_sq_totalChannel_diag_le_optimalRisPhaseDiag`:
  reflected LoS channel vector under additive RIS phase errors, exact quadratic expansion of
  $\|\mathbf{h}^{\mathrm{TOT}}\|_2^2$ in terms of phase errors $\mathbf{e} \in \mathbb{R}^N$,
  pointwise coherent upper bound, and global optimality of $\boldsymbol{\Phi}^*$ over all
  unit-modulus diagonal RIS phase configurations.

## Source correspondence

* Section VI, Eq. (37), and Section VII, Eq. (40): `alignmentNu`,
  `optimalRisPhaseDiag`, `phaseErrorDiag`, `perturbedRisPhaseDiag`,
  `losChannelBR_mul_optimalRisPhaseDiag_mulVec`, `losChannelBR_mul_perturbedRisPhaseDiag_mulVec`,
  `norm_sq_totalChannel_perturbed_expand`, `norm_sq_totalChannel_perturbed_le`,
  `norm_sq_totalChannel_diag_le_optimalRisPhaseDiag`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open scoped BigOperators Matrix ComplexConjugate

/-! ### Section VI & VII: Optimal Single-User RIS Transmission Phase Design -/

private theorem norm_unitPhase' (z : ℂ) : ‖ProbabilityTheory.unitPhase z‖ = 1 := by
  have hsq : ‖ProbabilityTheory.unitPhase z‖ ^ 2 = 1 := by
    have hc := congrArg Complex.re (ProbabilityTheory.star_unitPhase_mul z)
    rwa [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hc
  nlinarith [norm_nonneg (ProbabilityTheory.unitPhase z)]

/-- Coherent BS-UE alignment phase factor
$\nu = \frac{\mathbf{a}^{\mathrm{B}\dagger} \mathbf{h}^{\mathrm{BU}}}
{|\mathbf{a}^{\mathrm{B}\dagger} \mathbf{h}^{\mathrm{BU}}|}$. -/
noncomputable def alignmentNu {M : ℕ} (aB hBU : Fin M → ℂ) : ℂ :=
  ProbabilityTheory.unitPhase (∑ m : Fin M, star (aB m) * hBU m)

/-- Definitional unfolding of `alignmentNu`. -/
theorem alignmentNu_def {M : ℕ} (aB hBU : Fin M → ℂ) :
    alignmentNu aB hBU = ProbabilityTheory.unitPhase (∑ m : Fin M, star (aB m) * hBU m) := by rfl

/-- The alignment phase factor $\nu$ has unit modulus. -/
@[simp] theorem norm_alignmentNu {M : ℕ} (aB hBU : Fin M → ℂ) :
    ‖alignmentNu aB hBU‖ = 1 := norm_unitPhase' _

/-- Conjugate alignment identity $\nu^* (\mathbf{a}^{\mathrm{B}\dagger} \mathbf{h}^{\mathrm{BU}}) =
|\mathbf{a}^{\mathrm{B}\dagger} \mathbf{h}^{\mathrm{BU}}|$. -/
theorem star_alignmentNu_mul_inner {M : ℕ} (aB hBU : Fin M → ℂ) :
    star (alignmentNu aB hBU) * (∑ m : Fin M, star (aB m) * hBU m) =
      (↑‖∑ m : Fin M, star (aB m) * hBU m‖ : ℂ) :=
  ProbabilityTheory.star_unitPhase_mul_self _

/-- Optimal single-user diagonal RIS transmission phase matrix
$\boldsymbol{\Phi}^* = \nu\,\mathrm{diag}(\mathbf{a}^{\mathrm{R}})
\mathrm{diag}(\exp(j \angle \mathbf{h}^{\mathrm{RU}\dagger})) \in \mathbb{C}^{N \times N}$,
applicable both to true CSI $(\mathbf{h}^{\mathrm{BU}}, \mathbf{h}^{\mathrm{RU}})$ and to estimated
CSI $(\hat{\mathbf{h}}^{\mathrm{BU}}, \hat{\mathbf{h}}^{\mathrm{RU}})$. -/
noncomputable def optimalRisPhaseDiag {M N : ℕ} (aB hBU : Fin M → ℂ)
    (aR hRU : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun r ↦
    alignmentNu aB hBU * aR r * star (ProbabilityTheory.unitPhase (hRU r))

/-- Definitional unfolding of `optimalRisPhaseDiag`. -/
theorem optimalRisPhaseDiag_def {M N : ℕ} (aB hBU : Fin M → ℂ) (aR hRU : Fin N → ℂ) :
    optimalRisPhaseDiag aB hBU aR hRU =
      Matrix.diagonal fun r ↦
        alignmentNu aB hBU * aR r * star (ProbabilityTheory.unitPhase (hRU r)) := by rfl

@[simp] theorem optimalRisPhaseDiag_apply {M N : ℕ} (aB hBU : Fin M → ℂ) (aR hRU : Fin N → ℂ)
    (i j : Fin N) :
    optimalRisPhaseDiag aB hBU aR hRU i j =
      if i = j then
        alignmentNu aB hBU * aR i * star (ProbabilityTheory.unitPhase (hRU i))
      else 0 :=
  Matrix.diagonal_apply _ i j

/-- When the RIS steering vector $\mathbf{a}^{\mathrm{R}}$ has unit-modulus entries, the diagonal
of `optimalRisPhaseDiag` is a unit-modulus vector. -/
theorem isUnitModulusVec_optimalRisPhaseDiag_diag {M N : ℕ} (aB hBU : Fin M → ℂ)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hRU : Fin N → ℂ) :
    IsUnitModulusVec (fun r ↦ optimalRisPhaseDiag aB hBU aR hRU r r) := by
  rw [isUnitModulusVec_iff]
  intro r
  simp [optimalRisPhaseDiag_apply, norm_eq_one_of_isUnitModulusVec haR r, norm_unitPhase']

/-- Unitarity $\boldsymbol{\Phi}^* (\boldsymbol{\Phi}^*)^\dagger = \mathbf{I}_N$ of the optimal RIS
transmission phase matrix whenever $\mathbf{a}^{\mathrm{R}}$ has unit-modulus entries. -/
theorem optimalRisPhaseDiag_mul_conjTranspose {M N : ℕ} (aB hBU : Fin M → ℂ)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hRU : Fin N → ℂ) :
    optimalRisPhaseDiag aB hBU aR hRU *
      (optimalRisPhaseDiag aB hBU aR hRU).conjTranspose = 1 := by
  have hunit := isUnitModulusVec_optimalRisPhaseDiag_diag aB hBU haR hRU
  rw [optimalRisPhaseDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext r
  have hr : alignmentNu aB hBU * aR r * star (ProbabilityTheory.unitPhase (hRU r)) =
      optimalRisPhaseDiag aB hBU aR hRU r r := by simp [optimalRisPhaseDiag_apply]
  rw [Pi.star_apply, hr]
  exact mul_star_self_of_isUnitModulusVec hunit r

/-- Coherent beam-alignment identity: under the optimal RIS phase matrix $\boldsymbol{\Phi}^*$ and
a unit-modulus RIS steering vector $\mathbf{a}^{\mathrm{R}}$, the reflected LoS signal aligns
coherently along $\nu \mathbf{a}^{\mathrm{B}}$ with amplitude $\sqrt{\bar{\beta}^{\mathrm{BR}}}
\sum_{n=1}^N \|h^{\mathrm{RU}}_n\|$. -/
theorem losChannelBR_mul_optimalRisPhaseDiag_mulVec {M N : ℕ} (betaBR : ℝ)
    (aB hBU : Fin M → ℂ) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hRU : Fin N → ℂ)
    (m : Fin M) :
    (losChannelBR betaBR aB aR * optimalRisPhaseDiag aB hBU aR hRU).mulVec hRU m =
      ↑(Real.sqrt betaBR) * alignmentNu aB hBU * aB m * ∑ n : Fin N, (↑‖hRU n‖ : ℂ) := by
  have hdiag : (optimalRisPhaseDiag aB hBU aR hRU).mulVec hRU =
      fun r ↦ (alignmentNu aB hBU * aR r * star (ProbabilityTheory.unitPhase (hRU r))) * hRU r := by
    ext r; rw [optimalRisPhaseDiag_def, Matrix.mulVec_diagonal]
  rw [← Matrix.mulVec_mulVec, hdiag]
  simp only [Matrix.mulVec, dotProduct, losChannelBR_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc
    ↑(Real.sqrt betaBR) * aB m * star (aR n) *
        (alignmentNu aB hBU * aR n * star (ProbabilityTheory.unitPhase (hRU n)) * hRU n)
      = ↑(Real.sqrt betaBR) * alignmentNu aB hBU * aB m *
          (star (aR n) * aR n) * (star (ProbabilityTheory.unitPhase (hRU n)) * hRU n) := by ring
    _ = ↑(Real.sqrt betaBR) * alignmentNu aB hBU * aB m * (↑‖hRU n‖ : ℂ) := by
          rw [star_mul_self_of_isUnitModulusVec haR n, mul_one,
            ProbabilityTheory.star_unitPhase_mul_self]
          rfl

/-- Diagonal RIS phase-perturbation matrix $\mathrm{diag}(\exp(j \mathbf{e})) \in
\mathbb{C}^{N \times N}$ for phase-error vector $\mathbf{e} \in \mathbb{R}^N$. -/
noncomputable def phaseErrorDiag {N : ℕ} (e : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun r ↦ Complex.exp (Complex.I * ↑(e r))

/-- Definitional unfolding of `phaseErrorDiag`. -/
theorem phaseErrorDiag_def {N : ℕ} (e : Fin N → ℝ) :
    phaseErrorDiag e = Matrix.diagonal fun r ↦ Complex.exp (Complex.I * ↑(e r)) := by rfl

@[simp] theorem phaseErrorDiag_apply {N : ℕ} (e : Fin N → ℝ) (i j : Fin N) :
    phaseErrorDiag e i j = if i = j then Complex.exp (Complex.I * ↑(e i)) else 0 :=
  Matrix.diagonal_apply _ i j

@[simp] theorem phaseErrorDiag_zero {N : ℕ} :
    phaseErrorDiag (0 : Fin N → ℝ) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [phaseErrorDiag_apply]
  · simp [phaseErrorDiag_apply, hij]

/-- Phase-perturbed RIS transmission matrix $\bar{\boldsymbol{\Phi}} =
\boldsymbol{\Phi}^* \mathrm{diag}(\exp(j \mathbf{e}))$ modeling optimal phases corrupted by
additive phase errors $\mathbf{e} \in \mathbb{R}^N$. -/
noncomputable def perturbedRisPhaseDiag {M N : ℕ} (aB hBU : Fin M → ℂ) (aR hRU : Fin N → ℂ)
    (e : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  optimalRisPhaseDiag aB hBU aR hRU * phaseErrorDiag e

/-- Definitional unfolding of `perturbedRisPhaseDiag`. -/
theorem perturbedRisPhaseDiag_def {M N : ℕ} (aB hBU : Fin M → ℂ) (aR hRU : Fin N → ℂ)
    (e : Fin N → ℝ) :
    perturbedRisPhaseDiag aB hBU aR hRU e =
      optimalRisPhaseDiag aB hBU aR hRU * phaseErrorDiag e := by rfl

@[simp] theorem perturbedRisPhaseDiag_apply {M N : ℕ} (aB hBU : Fin M → ℂ) (aR hRU : Fin N → ℂ)
    (e : Fin N → ℝ) (i j : Fin N) :
    perturbedRisPhaseDiag aB hBU aR hRU e i j =
      if i = j then
        alignmentNu aB hBU * aR i * star (ProbabilityTheory.unitPhase (hRU i)) *
          Complex.exp (Complex.I * ↑(e i))
      else 0 := by
  rw [perturbedRisPhaseDiag_def, optimalRisPhaseDiag_def, phaseErrorDiag_def,
    Matrix.diagonal_mul_diagonal]
  exact Matrix.diagonal_apply _ i j

@[simp] theorem perturbedRisPhaseDiag_zero {M N : ℕ} (aB hBU : Fin M → ℂ) (aR hRU : Fin N → ℂ) :
    perturbedRisPhaseDiag aB hBU aR hRU 0 = optimalRisPhaseDiag aB hBU aR hRU := by
  rw [perturbedRisPhaseDiag_def, phaseErrorDiag_zero, Matrix.mul_one]

/-- Reflected LoS channel vector under additive RIS phase errors $\mathbf{e}$:
$(\bar{\mathbf{H}}^{\mathrm{BR}} \bar{\boldsymbol{\Phi}} \mathbf{h}^{\mathrm{RU}})_m =
\sqrt{\bar{\beta}^{\mathrm{BR}}} \nu a^{\mathrm{B}}_m \sum_{n=1}^N \|h^{\mathrm{RU}}_n\|
\exp(j e_n)$. -/
theorem losChannelBR_mul_perturbedRisPhaseDiag_mulVec {M N : ℕ} (betaBR : ℝ)
    (aB hBU : Fin M → ℂ) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hRU : Fin N → ℂ)
    (e : Fin N → ℝ) (m : Fin M) :
    (losChannelBR betaBR aB aR * perturbedRisPhaseDiag aB hBU aR hRU e).mulVec hRU m =
      ↑(Real.sqrt betaBR) * alignmentNu aB hBU * aB m *
        ∑ n : Fin N, (↑‖hRU n‖ : ℂ) * Complex.exp (Complex.I * ↑(e n)) := by
  have hdiag1 : (phaseErrorDiag e).mulVec hRU =
      fun r ↦ Complex.exp (Complex.I * ↑(e r)) * hRU r := by
    ext r; rw [phaseErrorDiag_def, Matrix.mulVec_diagonal]
  have hdiag2 : (optimalRisPhaseDiag aB hBU aR hRU).mulVec
      (fun r ↦ Complex.exp (Complex.I * ↑(e r)) * hRU r) =
      fun r ↦ (alignmentNu aB hBU * aR r * star (ProbabilityTheory.unitPhase (hRU r))) *
        (Complex.exp (Complex.I * ↑(e r)) * hRU r) := by
    ext r; rw [optimalRisPhaseDiag_def, Matrix.mulVec_diagonal]
  rw [perturbedRisPhaseDiag_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag1, hdiag2]
  simp only [Matrix.mulVec, dotProduct, losChannelBR_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc
    ↑(Real.sqrt betaBR) * aB m * star (aR n) *
        (alignmentNu aB hBU * aR n * star (ProbabilityTheory.unitPhase (hRU n)) *
          (Complex.exp (Complex.I * ↑(e n)) * hRU n))
      = ↑(Real.sqrt betaBR) * alignmentNu aB hBU * aB m *
          (star (aR n) * aR n) * (star (ProbabilityTheory.unitPhase (hRU n)) * hRU n) *
          Complex.exp (Complex.I * ↑(e n)) := by ring
    _ = ↑(Real.sqrt betaBR) * alignmentNu aB hBU * aB m *
          ((↑‖hRU n‖ : ℂ) * Complex.exp (Complex.I * ↑(e n))) := by
          rw [star_mul_self_of_isUnitModulusVec haR n, mul_one,
            ProbabilityTheory.star_unitPhase_mul_self, mul_assoc]
          rfl

private theorem norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private theorem norm_exp_neg_I_mul_ofReal' (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (-x)

private theorem sum_norm_sq_eq_diag_add_offdiag {N : ℕ} (hRU : Fin N → ℂ) :
    (∑ n : Fin N, ‖hRU n‖) ^ 2 =
      (∑ n : Fin N, ‖hRU n‖ ^ 2) +
        ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖ := by
  rw [sq, Finset.sum_mul]
  have hterm : ∀ n : Fin N,
      ‖hRU n‖ * (∑ n' : Fin N, ‖hRU n'‖) =
        ‖hRU n‖ ^ 2 + ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖ := fun n ↦ by
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), sq]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Exact quadratic expansion of $\|\mathbf{h}^{\mathrm{TOT}}\|_2^2$ under pure LoS RIS-BS
propagation and perturbed RIS phases $\bar{\boldsymbol{\Phi}} =
\boldsymbol{\Phi}^* \mathrm{diag}(\exp(j \mathbf{e}))$. -/
theorem norm_sq_totalChannel_perturbed_expand {M N : ℕ} {betaBR : ℝ}
    (hbeta : 0 ≤ betaBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hBU : Fin M → ℂ) (hRU : Fin N → ℂ)
    (e : Fin N → ℝ) :
    (∑ m : Fin M,
        ‖totalChannel (losChannelBR betaBR aB aR)
          (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2) =
      (∑ m : Fin M, ‖hBU m‖ ^ 2) +
        Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ *
          (∑ n : Fin N, ‖hRU n‖ * (Complex.exp (Complex.I * ↑(e n))).re) +
        Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ *
          (∑ n : Fin N, ‖hRU n‖ * (Complex.exp (-Complex.I * ↑(e n))).re) +
        betaBR * (M : ℝ) *
          ((∑ n : Fin N, ‖hRU n‖ ^ 2) +
            ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
              ‖hRU n‖ * ‖hRU n'‖ * (Complex.exp (Complex.I * ↑(e n - e n'))).re) := by
  let S : ℂ := ∑ n : Fin N, (↑‖hRU n‖ : ℂ) * Complex.exp (Complex.I * ↑(e n))
  let c : ℂ := ↑(Real.sqrt betaBR) * alignmentNu aB hBU * S
  have htot : ∀ m : Fin M,
      totalChannel (losChannelBR betaBR aB aR)
        (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m = c * aB m + hBU m := by
    intro m
    rw [totalChannel_def, Pi.add_apply,
      losChannelBR_mul_perturbedRisPhaseDiag_mulVec betaBR aB hBU haR hRU e m]
    dsimp [c, S]; ring
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum_step :
      (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2) =
        (∑ m : Fin M, ‖hBU m‖ ^ 2) +
          (star c * ∑ m : Fin M, star (aB m) * hBU m).re +
          (c * ∑ m : Fin M, aB m * star (hBU m)).re + (M : ℝ) * (star c * c).re := by
    have hterm : ∀ m : Fin M,
        ‖totalChannel (losChannelBR betaBR aB aR)
          (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2 =
        ‖hBU m‖ ^ 2 + (star c * (star (aB m) * hBU m)).re +
          (c * (aB m * star (hBU m))).re + (star c * c).re := by
      intro m
      rw [htot m, hnorm_sq (c * aB m + hBU m), hnorm_sq (hBU m)]
      have hexp : star (c * aB m + hBU m) * (c * aB m + hBU m) =
          star (hBU m) * hBU m + star c * (star (aB m) * hBU m) +
            c * (aB m * star (hBU m)) + star c * c := by
        simp only [star_add, star_mul']
        calc
          (star c * star (aB m) + star (hBU m)) * (c * aB m + hBU m)
            = star (hBU m) * hBU m + star c * (star (aB m) * hBU m) +
                c * (aB m * star (hBU m)) + (star c * c) * (star (aB m) * aB m) := by ring
          _ = star (hBU m) * hBU m + star c * (star (aB m) * hBU m) +
                c * (aB m * star (hBU m)) + star c * c := by
              rw [star_mul_self_of_isUnitModulusVec haB m, mul_one]
      rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [← Complex.re_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstar_inner :
      (∑ m : Fin M, aB m * star (hBU m)) = star (∑ m : Fin M, star (aB m) * hBU m) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by simp [star_mul', mul_comm]
  have hstar_S : star S =
      ∑ n : Fin N, (↑‖hRU n‖ : ℂ) * Complex.exp (-Complex.I * ↑(e n)) := by
    rw [Complex.star_def]
    dsimp [S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
  have hstar_c : star c = ↑(Real.sqrt betaBR) * star (alignmentNu aB hBU) * star S := by
    rw [Complex.star_def]
    dsimp [c]
    rw [map_mul, map_mul, Complex.conj_ofReal]
  have hcross1 : (star c * ∑ m : Fin M, star (aB m) * hBU m).re =
      Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ *
        ∑ n : Fin N, ‖hRU n‖ * (Complex.exp (-Complex.I * ↑(e n))).re := by
    have hc : star c * (∑ m : Fin M, star (aB m) * hBU m) =
        (↑(Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖) : ℂ) * star S := by
      rw [hstar_c]
      calc
        ↑(Real.sqrt betaBR) * star (alignmentNu aB hBU) * star S *
            (∑ m : Fin M, star (aB m) * hBU m)
          = ↑(Real.sqrt betaBR) *
              (star (alignmentNu aB hBU) * (∑ m : Fin M, star (aB m) * hBU m)) *
                star S := by ring
        _ = (↑(Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖) : ℂ) * star S := by
              rw [star_alignmentNu_mul_inner, Complex.ofReal_mul]
    rw [hc, Complex.re_ofReal_mul, hstar_S, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ Complex.re_ofReal_mul _ _
  have hcross2 : (c * ∑ m : Fin M, aB m * star (hBU m)).re =
      Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ *
        ∑ n : Fin N, ‖hRU n‖ * (Complex.exp (Complex.I * ↑(e n))).re := by
    have hnu_inner : alignmentNu aB hBU * star (∑ m : Fin M, star (aB m) * hBU m) =
        (↑‖∑ m : Fin M, star (aB m) * hBU m‖ : ℂ) := by
      have h := congr_arg star (star_alignmentNu_mul_inner aB hBU)
      simpa [star_mul', mul_comm, Complex.star_def, Complex.conj_ofReal] using h
    have hc : c * ∑ m : Fin M, aB m * star (hBU m) =
        (↑(Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖) : ℂ) * S := by
      rw [hstar_inner]; dsimp [c]
      calc
        ↑(Real.sqrt betaBR) * alignmentNu aB hBU * S * star (∑ m : Fin M, star (aB m) * hBU m)
          = ↑(Real.sqrt betaBR) *
              (alignmentNu aB hBU * star (∑ m : Fin M, star (aB m) * hBU m)) * S := by ring
        _ = (↑(Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖) : ℂ) * S := by
              rw [hnu_inner, Complex.ofReal_mul]
    rw [hc, Complex.re_ofReal_mul]; dsimp [S]; rw [Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ Complex.re_ofReal_mul _ _
  have hdiag : (star c * c).re =
      betaBR * ((∑ n : Fin N, ‖hRU n‖ ^ 2) +
        ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
          ‖hRU n‖ * ‖hRU n'‖ * (Complex.exp (Complex.I * ↑(e n - e n'))).re) := by
    have hsqrt2 : (↑(Real.sqrt betaBR) : ℂ) * ↑(Real.sqrt betaBR) = ↑betaBR := by
      exact_mod_cast Real.mul_self_sqrt hbeta
    have hcc : star c * c = (↑betaBR : ℂ) * (S * star S) := by
      rw [hstar_c]; dsimp [c]
      calc
        ↑(Real.sqrt betaBR) * star (alignmentNu aB hBU) * star S *
            (↑(Real.sqrt betaBR) * alignmentNu aB hBU * S)
          = (↑(Real.sqrt betaBR) * ↑(Real.sqrt betaBR)) *
              (star (alignmentNu aB hBU) * alignmentNu aB hBU) * (S * star S) := by ring
        _ = (↑betaBR : ℂ) * (S * star S) := by
              rw [hsqrt2, star_mul_self_of_norm_eq_one (norm_alignmentNu aB hBU), mul_one]
    have hSS : S * star S =
        ∑ n : Fin N, ∑ n' : Fin N,
          (↑(‖hRU n‖ * ‖hRU n'‖) : ℂ) * Complex.exp (Complex.I * ↑(e n - e n')) := by
      rw [hstar_S]; dsimp [S]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      have hexp : Complex.exp (Complex.I * ↑(e n)) * Complex.exp (-Complex.I * ↑(e n')) =
          Complex.exp (Complex.I * ↑(e n - e n')) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        (↑‖hRU n‖ : ℂ) * Complex.exp (Complex.I * ↑(e n)) *
            ((↑‖hRU n'‖ : ℂ) * Complex.exp (-Complex.I * ↑(e n')))
          = ((↑‖hRU n‖ : ℂ) * ↑‖hRU n'‖) *
              (Complex.exp (Complex.I * ↑(e n)) * Complex.exp (-Complex.I * ↑(e n'))) := by ring
        _ = (↑(‖hRU n‖ * ‖hRU n'‖) : ℂ) * Complex.exp (Complex.I * ↑(e n - e n')) := by
              rw [hexp, Complex.ofReal_mul]
    rw [hcc, Complex.re_ofReal_mul, hSS, Complex.re_sum]
    congr 1
    have hsplit : ∀ n : Fin N,
        (∑ n' : Fin N,
          ((↑(‖hRU n‖ * ‖hRU n'‖) : ℂ) * Complex.exp (Complex.I * ↑(e n - e n'))).re) =
        ‖hRU n‖ ^ 2 + ∑ n' ∈ Finset.univ.erase n,
          ‖hRU n‖ * ‖hRU n'‖ * (Complex.exp (Complex.I * ↑(e n - e n'))).re := by
      intro n
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
      congr 1
      · simp [sq]
      · exact Finset.sum_congr rfl fun n' _ ↦ Complex.re_ofReal_mul _ _
    simp_rw [Complex.re_sum, hsplit, Finset.sum_add_distrib]
  rw [hsum_step, hcross1, hcross2, hdiag]; ring

/-- Pointwise coherent upper bound on $\|\mathbf{h}^{\mathrm{TOT}}\|_2^2$ under additive RIS phase
errors $\mathbf{e} \in \mathbb{R}^N$. -/
theorem norm_sq_totalChannel_perturbed_le {M N : ℕ} {betaBR : ℝ} (hbeta : 0 ≤ betaBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (hBU : Fin M → ℂ) (hRU : Fin N → ℂ) (e : Fin N → ℝ) :
    (∑ m : Fin M,
        ‖totalChannel (losChannelBR betaBR aB aR)
          (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2) ≤
      (∑ m : Fin M, ‖hBU m‖ ^ 2) +
        2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * (∑ n : Fin N, ‖hRU n‖) +
        betaBR * (M : ℝ) * (∑ n : Fin N, ‖hRU n‖) ^ 2 := by
  rw [norm_sq_totalChannel_perturbed_expand hbeta haB haR hBU hRU e,
    sum_norm_sq_eq_diag_add_offdiag hRU]
  have hsum1 : (∑ n : Fin N, ‖hRU n‖ * (Complex.exp (Complex.I * ↑(e n))).re) ≤
      ∑ n : Fin N, ‖hRU n‖ :=
    Finset.sum_le_sum fun n _ ↦
      (mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans_eq (norm_exp_I_mul_ofReal (e n)))
        (norm_nonneg (hRU n))).trans_eq (mul_one _)
  have hsum2 : (∑ n : Fin N, ‖hRU n‖ * (Complex.exp (-Complex.I * ↑(e n))).re) ≤
      ∑ n : Fin N, ‖hRU n‖ :=
    Finset.sum_le_sum fun n _ ↦
      (mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans_eq (norm_exp_neg_I_mul_ofReal' (e n)))
        (norm_nonneg (hRU n))).trans_eq (mul_one _)
  have hsum3 : (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
      ‖hRU n‖ * ‖hRU n'‖ * (Complex.exp (Complex.I * ↑(e n - e n'))).re) ≤
      ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖ :=
    Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun n' _ ↦
      (mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans_eq (norm_exp_I_mul_ofReal (e n - e n')))
        (mul_nonneg (norm_nonneg (hRU n)) (norm_nonneg (hRU n')))).trans_eq (mul_one _)
  have hc1 := mul_nonneg (Real.sqrt_nonneg betaBR)
    (norm_nonneg (∑ m : Fin M, star (aB m) * hBU m))
  have hc2 := mul_nonneg hbeta (Nat.cast_nonneg M)
  have h1 := mul_le_mul_of_nonneg_left hsum1 hc1
  have h2 := mul_le_mul_of_nonneg_left hsum2 hc1
  have h3 := mul_le_mul_of_nonneg_left hsum3 hc2
  linarith

/-- Global optimality of `optimalRisPhaseDiag`: under pure LoS RIS-BS propagation with
unit-modulus steering vectors $\mathbf{a}^{\mathrm{B}}$ and $\mathbf{a}^{\mathrm{R}}$, the
optimal RIS phase matrix $\boldsymbol{\Phi}^*$ maximizes $\|\mathbf{h}^{\mathrm{TOT}}\|_2^2$
over all unit-modulus diagonal RIS phase configurations $\mathrm{diag}(\boldsymbol{\phi})$. -/
theorem norm_sq_totalChannel_diag_le_optimalRisPhaseDiag {M N : ℕ} {betaBR : ℝ}
    (hbeta : 0 ≤ betaBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hBU : Fin M → ℂ) (hRU : Fin N → ℂ)
    {phi : Fin N → ℂ} (hphi : IsUnitModulusVec phi) :
    (∑ m : Fin M,
        ‖totalChannel (losChannelBR betaBR aB aR) (Matrix.diagonal phi) hRU hBU m‖ ^ 2) ≤
      ∑ m : Fin M,
        ‖totalChannel (losChannelBR betaBR aB aR)
          (optimalRisPhaseDiag aB hBU aR hRU) hRU hBU m‖ ^ 2 := by
  have hopt :
      (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (optimalRisPhaseDiag aB hBU aR hRU) hRU hBU m‖ ^ 2) =
        (∑ m : Fin M, ‖hBU m‖ ^ 2) +
          2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * (∑ n : Fin N, ‖hRU n‖) +
          betaBR * (M : ℝ) * (∑ n : Fin N, ‖hRU n‖) ^ 2 := by
    rw [← perturbedRisPhaseDiag_zero aB hBU aR hRU,
      norm_sq_totalChannel_perturbed_expand hbeta haB haR hBU hRU 0,
      sum_norm_sq_eq_diag_add_offdiag hRU]
    simp only [Pi.zero_apply, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.one_re, mul_one]
    ring
  rw [hopt]
  let S : ℂ := ∑ n : Fin N, star (aR n) * phi n * hRU n
  let c : ℂ := ↑(Real.sqrt betaBR) * S
  have htot : ∀ m : Fin M,
      totalChannel (losChannelBR betaBR aB aR) (Matrix.diagonal phi) hRU hBU m =
        c * aB m + hBU m := by
    intro m
    rw [totalChannel_def, Pi.add_apply, ← Matrix.mulVec_mulVec]
    have hdiag : (Matrix.diagonal phi).mulVec hRU = fun n ↦ phi n * hRU n := by
      ext n; exact Matrix.mulVec_diagonal phi hRU n
    rw [hdiag]
    congr 1
    simp only [Matrix.mulVec, dotProduct, losChannelBR_apply]
    dsimp only [c, S]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum_step :
      (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR) (Matrix.diagonal phi) hRU hBU m‖ ^ 2) =
        (∑ m : Fin M, ‖hBU m‖ ^ 2) +
          (star c * ∑ m : Fin M, star (aB m) * hBU m).re +
          (c * ∑ m : Fin M, aB m * star (hBU m)).re + (M : ℝ) * (star c * c).re := by
    have hterm : ∀ m : Fin M,
        ‖totalChannel (losChannelBR betaBR aB aR) (Matrix.diagonal phi) hRU hBU m‖ ^ 2 =
        ‖hBU m‖ ^ 2 + (star c * (star (aB m) * hBU m)).re +
          (c * (aB m * star (hBU m))).re + (star c * c).re := by
      intro m
      rw [htot m, hnorm_sq (c * aB m + hBU m), hnorm_sq (hBU m)]
      have hexp : star (c * aB m + hBU m) * (c * aB m + hBU m) =
          star (hBU m) * hBU m + star c * (star (aB m) * hBU m) +
            c * (aB m * star (hBU m)) + star c * c := by
        simp only [star_add, star_mul']
        calc
          (star c * star (aB m) + star (hBU m)) * (c * aB m + hBU m)
            = star (hBU m) * hBU m + star c * (star (aB m) * hBU m) +
                c * (aB m * star (hBU m)) + (star c * c) * (star (aB m) * aB m) := by ring
          _ = star (hBU m) * hBU m + star c * (star (aB m) * hBU m) +
                c * (aB m * star (hBU m)) + star c * c := by
              rw [star_mul_self_of_isUnitModulusVec haB m, mul_one]
      rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [← Complex.re_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_le : ‖S‖ ≤ ∑ n : Fin N, ‖hRU n‖ := by
    calc
      ‖S‖ ≤ ∑ n : Fin N, ‖star (aR n) * phi n * hRU n‖ := norm_sum_le _ _
      _ = ∑ n : Fin N, ‖hRU n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star, norm_eq_one_of_isUnitModulusVec haR n,
            norm_eq_one_of_isUnitModulusVec hphi n, one_mul, one_mul]
  have hc_norm : ‖c‖ = Real.sqrt betaBR * ‖S‖ := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg betaBR)]
  have hc_le : ‖c‖ ≤ Real.sqrt betaBR * ∑ n : Fin N, ‖hRU n‖ := by
    rw [hc_norm]
    exact mul_le_mul_of_nonneg_left hS_le (Real.sqrt_nonneg betaBR)
  have hstar_inner :
      (∑ m : Fin M, aB m * star (hBU m)) = star (∑ m : Fin M, star (aB m) * hBU m) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by simp [star_mul', mul_comm]
  have hcross1 :
      (star c * ∑ m : Fin M, star (aB m) * hBU m).re ≤
        Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * (∑ n : Fin N, ‖hRU n‖) := by
    calc
      (star c * ∑ m : Fin M, star (aB m) * hBU m).re ≤
          ‖star c * ∑ m : Fin M, star (aB m) * hBU m‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖∑ m : Fin M, star (aB m) * hBU m‖ := by rw [norm_mul, norm_star]
      _ ≤ (Real.sqrt betaBR * ∑ n : Fin N, ‖hRU n‖) * ‖∑ m : Fin M, star (aB m) * hBU m‖ :=
          mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
      _ = Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * (∑ n : Fin N, ‖hRU n‖) := by
          ring
  have hcross2 :
      (c * ∑ m : Fin M, aB m * star (hBU m)).re ≤
        Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * (∑ n : Fin N, ‖hRU n‖) := by
    calc
      (c * ∑ m : Fin M, aB m * star (hBU m)).re ≤
          ‖c * ∑ m : Fin M, aB m * star (hBU m)‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖∑ m : Fin M, star (aB m) * hBU m‖ := by
          rw [norm_mul, hstar_inner, norm_star]
      _ ≤ (Real.sqrt betaBR * ∑ n : Fin N, ‖hRU n‖) * ‖∑ m : Fin M, star (aB m) * hBU m‖ :=
          mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
      _ = Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * (∑ n : Fin N, ‖hRU n‖) := by
          ring
  have hdiag : (M : ℝ) * (star c * c).re ≤ betaBR * (M : ℝ) * (∑ n : Fin N, ‖hRU n‖) ^ 2 := by
    have hcc : (star c * c).re = betaBR * ‖S‖ ^ 2 := by
      rw [← hnorm_sq c, hc_norm, mul_pow, Real.sq_sqrt hbeta]
    rw [hcc]
    have hS_sq : ‖S‖ ^ 2 ≤ (∑ n : Fin N, ‖hRU n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg S) hS_le 2
    have h1 := mul_le_mul_of_nonneg_left hS_sq (mul_nonneg (Nat.cast_nonneg M) hbeta)
    linarith
  rw [hsum_step]
  linarith

end Papers.arxiv_2210_09605
