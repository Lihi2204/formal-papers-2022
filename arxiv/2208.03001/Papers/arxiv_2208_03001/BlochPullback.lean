module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v1), https://arxiv.org/abs/2208.03001v1, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2208_03001.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Bloch-Sphere Pullback Metric and Degeneracy (Section 4)

Formalization of the Bloch-sphere pullback of the Fubini-Study metric (`mainclean.tex`, Section 4,
eqs. `map`, `pullback`, and lines 378–381) of Joseph Samuel, *Born-Oppenheimer and the Geometry of
Ray Space: an application to cold atoms* (`arXiv:2208.03001v1`):

1. `matrixPartialDeriv_blochDensityMatrix` and `pullback_bloch_metric_eq`:
   `(1 / 2) Re Tr((∂ᵢ ρ(n̂))(∂ⱼ ρ(n̂))) = (1 / 4) ⟨∂ᵢ n̂, ∂ⱼ n̂⟩`.
2. `pullback_metric_posSemidef`, `contraction_posSemidef_nonneg`,
   `contraction_one_blochPullbackMetric_eq_geomScalarPotentialBloch`, and
   `geomScalarPotentialBloch_nonneg`.
3. `degenBlochVec`, `degenSpinor`, and `pullback_degeneracy_example`: concrete smooth map on `ℝ³`
   with positive semidefinite yet degenerate pullback metric (`γ₁₁ = 1/4`, `γ₀₀ = γ₂₂ = 0`) and
   vanishing Berry curvature.

## Main declarations

* `Papers.arxiv_2208_03001.matrixPartialDeriv_blochDensityMatrix`
* `Papers.arxiv_2208_03001.pullback_bloch_metric_eq`
* `Papers.arxiv_2208_03001.blochPullbackMetric`
* `Papers.arxiv_2208_03001.pullback_metric_posSemidef`
* `Papers.arxiv_2208_03001.contraction_posSemidef_nonneg`
* `Papers.arxiv_2208_03001.contraction_one_blochPullbackMetric_eq_geomScalarPotentialBloch`
* `Papers.arxiv_2208_03001.geomScalarPotentialBloch_nonneg`
* `Papers.arxiv_2208_03001.degenBlochVec`, `degenSpinor`, `pullback_degeneracy_example`

## Source correspondence

Corresponds to Section 4 (`mainclean.tex`, lines 362–381, eqs. `map`, `pullback`) of
`arXiv:2208.03001v1`.

## Formalization Notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2208_03001

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Private Algebraic, Pauli, and Calculus Helpers -/

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma pauli_zero_zero (v : Fin 3 → ℝ) : TauCeti.pauli v 0 0 = (v 2 : ℂ) := by
  simp [TauCeti.pauli_apply]

private lemma pauli_zero_one (v : Fin 3 → ℝ) :
    TauCeti.pauli v 0 1 = (v 0 : ℂ) - (v 1 : ℂ) * I := by simp [TauCeti.pauli_apply]

private lemma pauli_one_zero (v : Fin 3 → ℝ) :
    TauCeti.pauli v 1 0 = (v 0 : ℂ) + (v 1 : ℂ) * I := by simp [TauCeti.pauli_apply]

private lemma pauli_one_one (v : Fin 3 → ℝ) : TauCeti.pauli v 1 1 = -(v 2 : ℂ) := by
  simp [TauCeti.pauli_apply]

private lemma differentiableAt_coord_complex {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (a : Fin m) : DifferentiableAt ℝ (fun x ↦ f x a) R :=
  ((EuclideanSpace.proj a : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).restrictScalars
    ℝ).differentiableAt.comp R hf

private lemma partialDeriv_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (c : F) (R : EuclideanSpace ℝ (Fin d)) : partialDeriv i (fun _ ↦ c) R = 0 := by
  rw [partialDeriv_def, (hasFDerivAt_const c R).fderiv, zero_apply]

private lemma partialDeriv_add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) (i : Fin d) :
    partialDeriv i (fun x ↦ f x + g x) R = partialDeriv i f R + partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def,
    (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, add_apply]

private lemma partialDeriv_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin d) → F} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (hg : DifferentiableAt ℝ g R) (i : Fin d) :
    partialDeriv i (fun x ↦ f x - g x) R = partialDeriv i f R - partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def,
    (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

private lemma partialDeriv_smul_const {d : ℕ} {𝕜 F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Monoid 𝕜] [DistribMulAction 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [ContinuousConstSMul 𝕜 F] (c : 𝕜) {f : EuclideanSpace ℝ (Fin d) → F}
    {R : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f R) (i : Fin d) :
    partialDeriv i (fun x ↦ c • f x) R = c • partialDeriv i f R := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (c • f) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(hf.hasFDerivAt.const_smul c).fderiv, smul_apply]

private lemma partialDeriv_comp_clm {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : EuclideanSpace ℝ (Fin d) → E} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) :
    partialDeriv i (fun x ↦ L (f x)) R = L (partialDeriv i f R) := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (L ∘ f) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(L.hasFDerivAt.comp R hf.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

private lemma partialDeriv_coord_complex {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) (k : Fin m) :
    partialDeriv i (fun x ↦ f x k) R = partialDeriv i f R k := by
  simpa using partialDeriv_comp_clm
    ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).restrictScalars ℝ) hf i

private lemma partialDeriv_coord_real_vec {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) (k : Fin m) :
    partialDeriv i (fun x ↦ f x k) R = partialDeriv i f R k := by
  simpa using partialDeriv_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) k) hf i

private lemma partialDeriv_ofReal_coord {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {R : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f R) (i : Fin d) (k : Fin m) :
    partialDeriv i (fun x ↦ (f x k : ℂ)) R = (partialDeriv i f R k : ℂ) := by
  simpa using partialDeriv_comp_clm (Complex.ofRealCLM.comp (EuclideanSpace.proj k)) hf i

private lemma partialDeriv_coord_real {d : ℕ} (i k : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) R = if k = i then 1 else 0 := by
  rw [partialDeriv_def]
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k)) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv]; simp [EuclideanSpace.basisFun_apply]

private lemma partialDeriv_comp_real {d : ℕ} {g : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} {g' : ℝ} (hg : HasDerivAt g g' (h R))
    (hh : DifferentiableAt ℝ h R) (i : Fin d) :
    partialDeriv i (fun x ↦ g (h x)) R = g' * partialDeriv i h R := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (g ∘ h) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(hg.comp_hasFDerivAt R hh.hasFDerivAt).fderiv]; simp [smul_eq_mul]

private lemma partialDeriv_comp_complex {d : ℕ} {g : ℂ → ℂ} {h : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} {g' : ℂ} (hg : HasDerivAt g g' (h R))
    (hh : DifferentiableAt ℝ h R) (i : Fin d) :
    partialDeriv i (fun x ↦ g (h x)) R = g' * partialDeriv i h R := by
  rw [partialDeriv_def, partialDeriv_def]
  change fderiv ℝ (g ∘ h) R (EuclideanSpace.basisFun (Fin d) ℝ i) = _
  rw [(hg.comp_hasFDerivAt R hh.hasFDerivAt).fderiv]; simp [smul_eq_mul]

private lemma partialDeriv_mul_complex {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {R : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f R)
    (hg : DifferentiableAt ℝ g R) (i : Fin d) :
    partialDeriv i (fun x ↦ f x * g x) R =
      partialDeriv i f R * g R + f R * partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def,
    (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-! ### Bloch-Sphere Pullback, Contraction, and Degeneracy (§4, eqs. `map`, `pullback`) -/

section BlochPullbackAndDegeneracy

/-- Spatial derivative of the Bloch density matrix `ρ(n̂(x)) = (I + n̂(x) · σ) / 2` equals
`(1 / 2) ∂ᵢ n̂(R) · σ`. -/
theorem matrixPartialDeriv_blochDensityMatrix {d : ℕ}
    {nvec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} (hn : DifferentiableAt ℝ nvec R) (i : Fin d) :
    matrixPartialDeriv i (fun x ↦ blochDensityMatrix (nvec x)) R =
      (1 / 2 : ℂ) • TauCeti.pauli (partialDeriv (F := EuclideanSpace ℝ (Fin 3)) i nvec R) := by
  have hcomp (k : Fin 3) : DifferentiableAt ℝ (fun x ↦ (nvec x k : ℂ)) R :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj k)).differentiableAt.comp R hn
  have hc (k : Fin 3) := partialDeriv_ofReal_coord hn i k
  ext a b
  rw [matrixPartialDeriv_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have heq : (fun x ↦ blochDensityMatrix (nvec x) 0 0) =
        fun x ↦ (1 / 2 : ℂ) • ((1 : ℂ) + (nvec x 2 : ℂ)) := by
      ext x; simp [blochDensityMatrix_apply, pauli_zero_zero]
    rw [heq, partialDeriv_smul_const _ ((differentiableAt_const _).fun_add (hcomp 2)) i,
      partialDeriv_add (differentiableAt_const _) (hcomp 2) i, partialDeriv_const, zero_add,
      hc 2, pauli_zero_zero, smul_eq_mul]
  · have heq : (fun x ↦ blochDensityMatrix (nvec x) 0 1) =
        fun x ↦ (1 / 2 : ℂ) • ((nvec x 0 : ℂ) - I • (nvec x 1 : ℂ)) := by
      ext x; simp [blochDensityMatrix_apply, pauli_zero_one, mul_comm I]
    rw [heq, partialDeriv_smul_const _ ((hcomp 0).fun_sub ((hcomp 1).fun_const_smul I)) i,
      partialDeriv_sub (hcomp 0) ((hcomp 1).fun_const_smul I) i,
      partialDeriv_smul_const I (hcomp 1) i, hc 0, hc 1, pauli_zero_one, smul_eq_mul, smul_eq_mul,
      mul_comm I]
  · have heq : (fun x ↦ blochDensityMatrix (nvec x) 1 0) =
        fun x ↦ (1 / 2 : ℂ) • ((nvec x 0 : ℂ) + I • (nvec x 1 : ℂ)) := by
      ext x; simp [blochDensityMatrix_apply, pauli_one_zero, mul_comm I]
    rw [heq, partialDeriv_smul_const _ ((hcomp 0).fun_add ((hcomp 1).fun_const_smul I)) i,
      partialDeriv_add (hcomp 0) ((hcomp 1).fun_const_smul I) i,
      partialDeriv_smul_const I (hcomp 1) i, hc 0, hc 1, pauli_one_zero, smul_eq_mul, smul_eq_mul,
      mul_comm I]
  · have heq : (fun x ↦ blochDensityMatrix (nvec x) 1 1) =
        fun x ↦ (1 / 2 : ℂ) • ((1 : ℂ) - (nvec x 2 : ℂ)) := by
      ext x; simp [blochDensityMatrix_apply, pauli_one_one, sub_eq_add_neg]
    rw [heq, partialDeriv_smul_const _ ((differentiableAt_const _).fun_sub (hcomp 2)) i,
      partialDeriv_sub (differentiableAt_const _) (hcomp 2) i, partialDeriv_const, zero_sub,
      hc 2, pauli_one_one, smul_eq_mul]

/-- Pullback of the density-matrix metric to real space (`mainclean.tex`, eq. `pullback`):
`(1 / 2) Re Tr((∂ᵢ ρ)(∂ⱼ ρ)) = (1 / 4) ⟨∂ᵢ n̂(R), ∂ⱼ n̂(R)⟩`. -/
theorem pullback_bloch_metric_eq {d : ℕ}
    {nvec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} (hn : DifferentiableAt ℝ nvec R) (i j : Fin d) :
    densityMetric (matrixPartialDeriv i (fun x ↦ blochDensityMatrix (nvec x)) R)
      (matrixPartialDeriv j (fun x ↦ blochDensityMatrix (nvec x)) R) =
      (1 / 4 : ℝ) * ⟪partialDeriv i nvec R, partialDeriv j nvec R⟫_ℝ := by
  rw [densityMetric_def, matrixPartialDeriv_blochDensityMatrix hn i,
    matrixPartialDeriv_blochDensityMatrix hn j, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul]
  change ((1 / 2 : ℂ) * ((1 / 2 * (1 / 2)) *
      (TauCeti.pauli (partialDeriv i nvec R).ofLp *
        TauCeti.pauli (partialDeriv j nvec R).ofLp).trace)).re = _
  rw [TauCeti.trace_pauli_mul_pauli]
  have hdot : (partialDeriv i nvec R).ofLp ⬝ᵥ (partialDeriv j nvec R).ofLp =
      ⟪partialDeriv i nvec R, partialDeriv j nvec R⟫_ℝ := by
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  rw [hdot]
  have hcalc : (1 / 2 : ℂ) * ((1 / 2 * (1 / 2)) *
      (2 * ((⟪partialDeriv i nvec R, partialDeriv j nvec R⟫_ℝ : ℝ) : ℂ))) =
      (((1 / 4 : ℝ) * ⟪partialDeriv i nvec R, partialDeriv j nvec R⟫_ℝ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcalc, Complex.ofReal_re]

/-- The pullback metric matrix `γᵢⱼ(R) = densityMetric (∂ᵢ ρ(n̂(R))) (∂ⱼ ρ(n̂(R)))` on `ℝ^d`. -/
noncomputable def blochPullbackMetric {d : ℕ}
    (nvec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    densityMetric (matrixPartialDeriv i (fun x ↦ blochDensityMatrix (nvec x)) R)
      (matrixPartialDeriv j (fun x ↦ blochDensityMatrix (nvec x)) R)

/-- Definitional expansion of `blochPullbackMetric`. -/
theorem blochPullbackMetric_def {d : ℕ}
    (nvec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) :
    blochPullbackMetric nvec R = Matrix.of fun i j ↦
      densityMetric (matrixPartialDeriv i (fun x ↦ blochDensityMatrix (nvec x)) R)
        (matrixPartialDeriv j (fun x ↦ blochDensityMatrix (nvec x)) R) := by rfl

/-- Entrywise evaluation of `blochPullbackMetric`. -/
@[simp]
theorem blochPullbackMetric_apply {d : ℕ}
    (nvec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    blochPullbackMetric nvec R i j =
      densityMetric (matrixPartialDeriv i (fun x ↦ blochDensityMatrix (nvec x)) R)
        (matrixPartialDeriv j (fun x ↦ blochDensityMatrix (nvec x)) R) := by rfl

/-- Symmetry and positive semidefiniteness of the Bloch pullback metric `γᵢⱼ`. -/
theorem pullback_metric_posSemidef {d : ℕ}
    {nvec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} (hn : DifferentiableAt ℝ nvec R) :
    (blochPullbackMetric nvec R).IsHermitian ∧ (blochPullbackMetric nvec R).PosSemidef := by
  have hpsd : (blochPullbackMetric nvec R).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [pullback_bloch_metric_eq hn, real_inner_comm], fun c ↦ ?_⟩
    have hquad : star c ⬝ᵥ (blochPullbackMetric nvec R *ᵥ c) =
        (1 / 4 : ℝ) * ‖∑ i : Fin d, c i • partialDeriv i nvec R‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, blochPullbackMetric_apply,
        pullback_bloch_metric_eq hn, Finset.mul_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
    rw [hquad]; positivity
  exact ⟨hpsd.isHermitian, hpsd⟩

/-- Contraction of any positive semidefinite inverse metric `g⁻¹` with any positive
semidefinite matrix `γ` is nonnegative: `0 ≤ ∑ i, ∑ j, gInv i j * γ i j`. -/
theorem contraction_posSemidef_nonneg {d : ℕ} {gInv γ : Matrix (Fin d) (Fin d) ℝ}
    (hg : gInv.PosSemidef) (hγ : γ.PosSemidef) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, gInv i j * γ i j := by
  have hhad : (gInv ⊙ γ).PosSemidef := hg.hadamard hγ
  simpa [dotProduct, mulVec, Matrix.hadamard_apply] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hhad).2 (fun _ ↦ 1)

/-- Contraction of `blochPullbackMetric (fun x ↦ unitVec (B x)) R` with the Euclidean inverse
metric `g⁻¹ = 1` recovers `geomScalarPotentialBloch coeff B R` (`mainclean.tex`, line 378). -/
theorem contraction_one_blochPullbackMetric_eq_geomScalarPotentialBloch {d : ℕ}
    (coeff : ℝ) {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {R : EuclideanSpace ℝ (Fin d)} (hB : DifferentiableAt ℝ (fun x ↦ unitVec (B x)) R) :
    coeff * ∑ i : Fin d, ∑ j : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          blochPullbackMetric (fun x ↦ unitVec (B x)) R i j =
      geomScalarPotentialBloch coeff B R := by
  rw [geomScalarPotentialBloch_def]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        blochPullbackMetric (fun x ↦ unitVec (B x)) R i j =
      (1 / 4 : ℝ) * ∑ i : Fin d, ‖partialDeriv i (fun x ↦ unitVec (B x)) R‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, blochPullbackMetric_apply, pullback_bloch_metric_eq hB,
      real_inner_self_eq_norm_sq]
  rw [hsum]; ring

/-- The geometric scalar potential `geomScalarPotentialBloch` is nonnegative when
`0 ≤ coeff`. -/
theorem geomScalarPotentialBloch_nonneg {d : ℕ} {coeff : ℝ} (hcoeff : 0 ≤ coeff)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {R : EuclideanSpace ℝ (Fin d)}
    (hB : DifferentiableAt ℝ (fun x ↦ unitVec (B x)) R) :
    0 ≤ geomScalarPotentialBloch coeff B R := by
  rw [← contraction_one_blochPullbackMetric_eq_geomScalarPotentialBloch coeff hB]
  exact mul_nonneg hcoeff
    (contraction_posSemidef_nonneg Matrix.PosSemidef.one (pullback_metric_posSemidef hB).2)

/-- Explicit Bloch vector map `n̂(R) = (cos(R₁), sin(R₁), 0)` on `ℝ³` illustrating a
degenerate pullback metric and vanishing Berry curvature. -/
noncomputable def degenBlochVec (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (R 1), Real.sin (R 1), 0]

/-- Definitional expansion of `degenBlochVec`. -/
theorem degenBlochVec_def (R : EuclideanSpace ℝ (Fin 3)) :
    degenBlochVec R = !₂[Real.cos (R 1), Real.sin (R 1), 0] := by rfl

@[simp] theorem degenBlochVec_apply_zero (R : EuclideanSpace ℝ (Fin 3)) :
    degenBlochVec R 0 = Real.cos (R 1) := by rfl

@[simp] theorem degenBlochVec_apply_one (R : EuclideanSpace ℝ (Fin 3)) :
    degenBlochVec R 1 = Real.sin (R 1) := by rfl

@[simp] theorem degenBlochVec_apply_two (R : EuclideanSpace ℝ (Fin 3)) :
    degenBlochVec R 2 = 0 := by rfl

/-- Unit spinor lift `e(R) = (1 / √2) (1, exp(i R₁))ᵀ` whose Bloch vector is `degenBlochVec R`. -/
noncomputable def degenSpinor (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !₂[1, Complex.exp (I * (R 1 : ℂ))]

/-- Definitional expansion of `degenSpinor`. -/
theorem degenSpinor_def (R : EuclideanSpace ℝ (Fin 3)) :
    degenSpinor R = ((1 / Real.sqrt 2 : ℝ) : ℂ) • !₂[1, Complex.exp (I * (R 1 : ℂ))] := by rfl

@[simp] theorem degenSpinor_apply_zero (R : EuclideanSpace ℝ (Fin 3)) :
    degenSpinor R 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [degenSpinor_def]

@[simp] theorem degenSpinor_apply_one (R : EuclideanSpace ℝ (Fin 3)) :
    degenSpinor R 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (I * (R 1 : ℂ)) := by
  simp [degenSpinor_def]

/-- Pullback degeneracy example (`mainclean.tex`, §4, lines 379–380): for
`n̂(R) = (cos(R₁), sin(R₁), 0)`, `n̂` is unit and smooth, its pullback metric `γ` is positive
semidefinite and nonzero (`γ₁₁ = 1/4`) yet degenerate (`γ₀₀ = γ₂₂ = 0`), and the Berry
curvature 2-form of the unit spinor lift `degenSpinor` vanishes identically. -/
theorem pullback_degeneracy_example (R : EuclideanSpace ℝ (Fin 3)) :
    ‖degenBlochVec R‖ = 1 ∧ ‖degenSpinor R‖ = 1 ∧ blochVec (degenSpinor R) = degenBlochVec R ∧
    (blochPullbackMetric degenBlochVec R).PosSemidef ∧
    blochPullbackMetric degenBlochVec R 1 1 = 1 / 4 ∧
    blochPullbackMetric degenBlochVec R 0 0 = 0 ∧
    blochPullbackMetric degenBlochVec R 2 2 = 0 ∧
    (∀ i j : Fin 3,
      blochPullbackMetric degenBlochVec R i j = if i = 1 ∧ j = 1 then 1 / 4 else 0) ∧
    (∀ i j : Fin 3, berryCurvatureFromConn (berryConnection degenSpinor) i j R = 0) := by
  have hn_norm : ‖degenBlochVec R‖ = 1 := by
    have hsq : ‖degenBlochVec R‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (degenBlochVec R)]
  have hexp_norm (y : ℝ) : ‖Complex.exp (I * (y : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y
  have hs2 : ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)) = 1 / 2 := by
    rw [one_div, ← mul_inv, ← sq, Real.sq_sqrt (by norm_num), one_div]
  have he_norm : ‖degenSpinor R‖ = 1 := by
    have hsq : ‖degenSpinor R‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [degenSpinor_apply_zero, degenSpinor_apply_one, norm_mul, hexp_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith [hs2]
    nlinarith [norm_nonneg (degenSpinor R)]
  have hbloch : blochVec (degenSpinor R) = degenBlochVec R := by
    ext k; fin_cases k
    · change blochVec (degenSpinor R) 0 = degenBlochVec R 0
      rw [blochVec_apply_zero, degenSpinor_apply_zero, degenSpinor_apply_one,
        degenBlochVec_apply_zero, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, hs2, Complex.re_ofReal_mul, mul_comm I, Complex.exp_ofReal_mul_I_re]
      ring
    · change blochVec (degenSpinor R) 1 = degenBlochVec R 1
      rw [blochVec_apply_one, degenSpinor_apply_zero, degenSpinor_apply_one,
        degenBlochVec_apply_one, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, hs2, Complex.im_ofReal_mul, mul_comm I, Complex.exp_ofReal_mul_I_im]
      ring
    · simp [hexp_norm]
  have hR1_d (x : EuclideanSpace ℝ (Fin 3)) :
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hn_diff : DifferentiableAt ℝ degenBlochVec R := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiableAt.comp R
      (differentiableAt_pi.mpr fun k ↦ ?_)
    fin_cases k
    · change DifferentiableAt ℝ (fun y ↦ Real.cos (y 1)) R
      exact (hR1_d R).cos
    · change DifferentiableAt ℝ (fun y ↦ Real.sin (y 1)) R
      exact (hR1_d R).sin
    · change DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) R
      exact differentiableAt_const 0
  have hpd_n (i : Fin 3) : partialDeriv i degenBlochVec R =
      if i = 1 then !₂[-Real.sin (R 1), Real.cos (R 1), 0] else 0 := by
    ext k; rw [← partialDeriv_coord_real_vec hn_diff i k]
    fin_cases k <;> fin_cases i <;>
      simp [partialDeriv_comp_real (Real.hasDerivAt_cos (R 1)) (hR1_d R),
        partialDeriv_comp_real (Real.hasDerivAt_sin (R 1)) (hR1_d R),
        partialDeriv_coord_real, partialDeriv_const]
  have hmat (i j : Fin 3) :
      blochPullbackMetric degenBlochVec R i j = if i = 1 ∧ j = 1 then 1 / 4 else 0 := by
    rw [blochPullbackMetric_apply, pullback_bloch_metric_eq hn_diff i j, hpd_n i, hpd_n j]
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;>
      simp only [hi, hj, and_self, and_false, false_and, ↓reduceIte, inner_zero_left,
        inner_zero_right, mul_zero]
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [Real.sin_sq_add_cos_sq]
  have hberry (i j : Fin 3) :
      berryCurvatureFromConn (berryConnection degenSpinor) i j R = 0 := by
    have hconn (k : Fin 3) :
        berryConnection degenSpinor k = fun _ ↦ if k = 1 then (I / 2 : ℂ) else 0 := by
      ext x
      have hx1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1 : ℂ)) x :=
        Complex.ofRealCLM.differentiableAt.comp x (hR1_d x)
      have hexp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (I * (y 1 : ℂ))) x :=
        ((Complex.hasDerivAt_exp (I * (x 1 : ℂ))).comp_hasFDerivAt x
          ((differentiableAt_const I).fun_mul hx1).hasFDerivAt).differentiableAt
      have he_d : DifferentiableAt ℝ degenSpinor x := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.differentiableAt.comp x
          (differentiableAt_pi.mpr fun a ↦ ?_)
        fin_cases a
        · change DifferentiableAt ℝ (fun y ↦ degenSpinor y 0) x
          simp only [degenSpinor_apply_zero]; exact differentiableAt_const _
        · change DifferentiableAt ℝ (fun y ↦ degenSpinor y 1) x
          simp only [degenSpinor_apply_one]; exact (differentiableAt_const _).fun_mul hexp
      have hpd : partialDeriv k degenSpinor x =
          if k = 1 then !₂[0, ((1 / Real.sqrt 2 : ℝ) : ℂ) * (I * Complex.exp (I * (x 1 : ℂ)))]
          else 0 := by
        ext a; rw [← partialDeriv_coord_complex he_d k a]
        fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · fin_cases k <;> simp [degenSpinor_apply_zero, partialDeriv_const]
        · have hf1 : (fun y ↦ degenSpinor y 1) =
              fun y ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • Complex.exp (I * (y 1 : ℂ)) := by
            ext y; simp [degenSpinor_apply_one]
          rw [hf1, partialDeriv_smul_const _ hexp k,
            partialDeriv_comp_complex (Complex.hasDerivAt_exp (I * (x 1 : ℂ)))
              ((differentiableAt_const I).fun_mul hx1) k,
            partialDeriv_mul_complex (differentiableAt_const I) hx1 k,
            partialDeriv_const, zero_mul, zero_add,
            show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1 : ℂ)) =
              fun y ↦ Complex.ofRealCLM (y 1) from rfl,
            partialDeriv_comp_clm Complex.ofRealCLM (hR1_d x) k, partialDeriv_coord_real]
          fin_cases k <;> simp [mul_comm]
      rw [berryConnection_def, hpd]
      by_cases hk : k = 1
      · simp only [hk, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two, degenSpinor_apply_zero,
          degenSpinor_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply]
        have hst : star (Complex.exp (I * (x 1 : ℂ))) * Complex.exp (I * (x 1 : ℂ)) = 1 := by
          rw [star_mul_self_complex, hexp_norm]; norm_num
        have hs2c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, hs2]; norm_num
        calc 0 * (starRingEnd ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) +
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (I * Complex.exp (I * (x 1 : ℂ))) *
                (starRingEnd ℂ) (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (I * (x 1 : ℂ)))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                (star (Complex.exp (I * (x 1 : ℂ))) * Complex.exp (I * (x 1 : ℂ))) * I := by
              rw [← Complex.star_def, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
          _ = (I / 2 : ℂ) := by rw [hs2c, hst]; ring
      · simp [hk]
    rw [berryCurvatureFromConn_def, hconn j, hconn i]
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;>
      simp [hi, hj, partialDeriv_def, (hasFDerivAt_const _ R).fderiv]
  refine ⟨hn_norm, he_norm, hbloch, (pullback_metric_posSemidef hn_diff).2, ?_, ?_, ?_,
    hmat, hberry⟩
  · simpa [← blochPullbackMetric_apply] using hmat 1 1
  · simpa [← blochPullbackMetric_apply] using hmat 0 0
  · simpa [← blochPullbackMetric_apply] using hmat 2 2

end BlochPullbackAndDegeneracy

end Papers.arxiv_2208_03001
