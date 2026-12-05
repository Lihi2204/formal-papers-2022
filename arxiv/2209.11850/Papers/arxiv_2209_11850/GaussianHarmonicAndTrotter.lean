module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11850.GaussianDirichletForm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Lie–Trotter Product Formula and Harmonic Oscillator Conjugation for Gaussian Spins

Formalization of the Section 3 outline (`arXiv:2209.11850v1`,
`main.tex`, lines 518–521) of Ira Herbst,
*Griffiths inequalities for non-interacting rotors*, under standard Lean axioms.

## Source correspondence & errata

- `main.tex` (`arXiv:2209.11850v1`, lines 518–521):
  - Lie–Trotter formula $(e^{t\Delta/m} e^{-t\nabla Q \cdot \nabla/m})^m \to e^{tA}$:
    `trotterStep`, `trotterStep_iterate_mem_gaussianCone`, `trotterCovDiff`,
    `trotterStep_iterate_eq_gaussianIntegral`, `tendsto_trotterCovDiff_div`,
    `tendsto_trotterStep_iterate_pointwise`, `tendsto_trotterStep_iterate_L2`.
  - Unitary conjugation $e^{-Q/2} A e^{Q/2}$: `ouPotential`,
    `exp_half_Q_ouGenerator_eq_neg_harmonicOscillator`.
- **Source erratum (`main.tex:520`, missing $1/2$ on $n\,\mathrm{tr}\,F$)**: The source writes
  $H = -\Delta + |Fx|^2 / 4 - n\,\mathrm{tr}\,F$ for $Q(x) = \frac{1}{2}\sum_{i,j} F_{ij}
  \langle x_i, x_j \rangle$. Since $\Delta(e^{Q/2}) = (\|\widetilde{F}x\|^2/4 +
  (n/2)\,\mathrm{tr}\,F)e^{Q/2}$, the exact coefficient is $(n/2)\,\mathrm{tr}\,F$
  (`harmonic_oscillator_trace_coeff_source_counterexample`: $1 \ne 1/2$ at $n=N=1$, $F=1$,
  $\psi=1$, $x=0$).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology NormedSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_11850

/-! ### 1. Lie–Trotter Step, Cone Invariance, and Trotter Covariance -/

section LieTrotter

/-- Single Lie–Trotter step $(e^{s\Delta} e^{-s\nabla Q \cdot \nabla} f)(x)$ on
`GaussianSpinConfig n N` (Herbst, Section 3, line 520). -/
@[expose] def trotterStep (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s : ℝ)
    (f : GaussianSpinConfig n N → ℝ) (x : GaussianSpinConfig n N) : ℝ :=
  euclideanHeatOp n N s (ferromagneticDriftOp n N F s f) x

/-- Definitional unfolding of `trotterStep`. -/
theorem trotterStep_def (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s : ℝ)
    (f : GaussianSpinConfig n N → ℝ) :
    trotterStep n N F s f = euclideanHeatOp n N s (ferromagneticDriftOp n N F s f) := rfl

@[simp]
theorem trotterStep_apply (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s : ℝ)
    (f : GaussianSpinConfig n N → ℝ) (x : GaussianSpinConfig n N) :
    trotterStep n N F s f x = euclideanHeatOp n N s (ferromagneticDriftOp n N F s f) x := rfl

/-- Cone invariance under a single Lie–Trotter step `trotterStep`. -/
theorem trotterStep_mem_gaussianCone {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {s : ℝ} (hs : 0 ≤ s)
    {f : GaussianSpinConfig n N → ℝ} (hf : f ∈ GaussianCone n N) :
    trotterStep n N F s f ∈ GaussianCone n N :=
  trotterStep_def n N F s f ▸
    euclideanHeatOp_mem_gaussianCone hs (ferromagneticDriftOp_mem_gaussianCone hF hs hf)

/-- Cone invariance under iterates `(trotterStep n N F s)^[m]`. -/
theorem trotterStep_iterate_mem_gaussianCone {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {s : ℝ} (hs : 0 ≤ s) {m : ℕ}
    {f : GaussianSpinConfig n N → ℝ} (hf : f ∈ GaussianCone n N) :
    (trotterStep n N F s)^[m] f ∈ GaussianCone n N := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact trotterStep_mem_gaussianCone hF hs ih

/-- Accumulated Gaussian noise covariance matrix for `m` Lie–Trotter steps of size `s`. -/
@[expose] def trotterCovDiff (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) (m : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  ∑ k ∈ Finset.range m,
    (2 * s) • NormedSpace.exp ((-2 * ((k + 1 : ℕ) : ℝ) * s) • gaussianCouplingKronecker n N F)

/-- Definitional unfolding of `trotterCovDiff`. -/
theorem trotterCovDiff_def (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) (m : ℕ) :
    trotterCovDiff n N F s m = ∑ k ∈ Finset.range m, (2 * s) •
      NormedSpace.exp ((-2 * ((k + 1 : ℕ) : ℝ) * s) • gaussianCouplingKronecker n N F) := rfl

private lemma isHermitian_gaussianCouplingKronecker {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.IsHermitian) : (gaussianCouplingKronecker n N F).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext ⟨i, a⟩ ⟨j, b⟩
  have hFT : F j i = F i j := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congrFun (congrFun hF.eq i) j
  simp only [Matrix.transpose_apply, gaussianCouplingKronecker_def, Matrix.kroneckerMap_apply,
    Matrix.one_apply, hFT]
  split_ifs <;> simp_all

private lemma exp_smul_posSemidef_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ) : (NormedSpace.exp (c • M)).PosSemidef := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let E := NormedSpace.exp ((c / 2) • M)
  have hsq : NormedSpace.exp (c • M) = Eᴴ * E := by
    rw [(hM.smul (star_trivial (c / 2))).exp.eq, ← NormedSpace.exp_add_of_commute
      (((Commute.refl M).smul_left (c / 2)).smul_right (c / 2)), ← add_smul, add_halves]
  rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self E

/-- Positive semidefiniteness of `trotterCovDiff n N F s m` for Hermitian `F` and `s ≥ 0`. -/
theorem trotterCovDiff_posSemidef {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.IsHermitian) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    (trotterCovDiff n N F s m).PosSemidef := by
  rw [trotterCovDiff_def]
  refine Finset.sum_induction _ (fun A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun k _ ↦ ?_
  exact (exp_smul_posSemidef_of_isHermitian
    (isHermitian_gaussianCouplingKronecker hF) (-2 * ((k + 1 : ℕ) : ℝ) * s)).smul (by linarith)

/-- Kronecker product factorization of `trotterCovDiff`. -/
theorem trotterCovDiff_eq_kronecker (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) (m : ℕ) :
    trotterCovDiff n N F s m =
      (∑ k ∈ Finset.range m,
        (2 * s) • NormedSpace.exp ((-2 * ((k + 1 : ℕ) : ℝ) * s) • F)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [trotterCovDiff_def]
  have hterm (k : ℕ) : (2 * s) • NormedSpace.exp
      ((-2 * ((k + 1 : ℕ) : ℝ) * s) • gaussianCouplingKronecker n N F) =
      ((2 * s) • NormedSpace.exp ((-2 * ((k + 1 : ℕ) : ℝ) * s) • F)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h := ouDriftMatrix_eq_kronecker n N F (2 * ((k + 1 : ℕ) : ℝ) * s)
    simp only [ouDriftMatrix_def] at h
    rw [show (-2 : ℝ) * ((k + 1 : ℕ) : ℝ) * s = -(2 * ((k + 1 : ℕ) : ℝ) * s) by ring, h]
    ext ⟨i, a⟩ ⟨j, b⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]
  simp_rw [hterm]; ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]

end LieTrotter

/-! ### 2. Closed Form for Iterated Lie–Trotter Operators -/

section TrotterClosedForm

private lemma ouDriftMatrix_add' (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    ouDriftMatrix n N F (s + t) = ouDriftMatrix n N F s * ouDriftMatrix n N F t := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
    .restrictScalars ℚ ℝ _
  rw [ouDriftMatrix_def, ouDriftMatrix_def, ouDriftMatrix_def,
    show -(s + t) = -s + -t by ring, add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl (gaussianCouplingKronecker n N F)).smul_left (-s)).smul_right (-t))

private lemma inner_toEuclideanCLM_symm' {n N : ℕ}
    {S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hS : S.IsHermitian)
    (u v : GaussianSpinConfig n N) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S u, v⟫ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hST (p q) : S q p = S p q := congrFun (congrFun (by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial] : Sᵀ = S) p) q
  have hSa (z p) : (Matrix.toEuclideanCLM (𝕜 := ℝ) S z).ofLp p = ∑ q, S p q * z.ofLp q := by
    rw [Matrix.toEuclideanCLM_apply]; rfl
  simp_rw [hSa, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hST p q]; ring

private lemma toEuclideanCLM_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B x) := by
  ext p; simp only [Matrix.toEuclideanCLM_apply]
  change ((A * B).mulVec x.ofLp) p = (A.mulVec (B.mulVec x.ofLp)) p; rw [Matrix.mulVec_mulVec]

private lemma norm_sq_cfc_sqrt_apply {n N : ℕ}
    {S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hS : S.PosSemidef)
    (ξ : GaussianSpinConfig n N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ‖ ^ 2 =
      ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) S ξ⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanCLM_symm'
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian,
    ← toEuclideanCLM_mul, CFC.sqrt_mul_sqrt_self _ hS.nonneg]

private lemma norm_cfc_sqrt_apply_le' {n N : ℕ}
    {S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hS : S.PosSemidef)
    (y : GaussianSpinConfig n N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y‖ ≤ Real.sqrt ‖S‖ * ‖y‖ := by
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ = ‖S‖ := (Matrix.l2_opNorm_def S).symm
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y‖ ^ 2 ≤
      (Real.sqrt ‖S‖ * ‖y‖) ^ 2 := by
    rw [norm_sq_cfc_sqrt_apply hS y, mul_pow, Real.sq_sqrt (norm_nonneg _), ← hnorm]
    exact (real_inner_le_norm _ _).trans (by
      have := (Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm y
      nlinarith [norm_nonneg y, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) S)])
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

private lemma norm_one_add_le {n N : ℕ} (a : GaussianSpinConfig n N)
    {B : GaussianSpinConfig n N →L[ℝ] GaussianSpinConfig n N} {K : ℝ} (hK : 0 ≤ K)
    (y : GaussianSpinConfig n N) (hBy : ‖B y‖ ≤ K * ‖y‖) :
    1 + ‖a + B y‖ ≤ (1 + ‖a‖ + K) * (1 + ‖y‖) := by
  have := norm_add_le a (B y); nlinarith [norm_nonneg a, norm_nonneg y]

private lemma integrable_one_add_norm_pow_stdGaussian (n N d : ℕ) :
    Integrable (fun y : GaussianSpinConfig n N ↦ (1 + ‖y‖) ^ d)
      (stdGaussian (GaussianSpinConfig n N)) :=
  integrable_poly_stdGaussian _ (by fun_prop) (C := 1) (d := d) fun _ ↦ by
    rw [one_mul, abs_of_nonneg (by positivity)]

private lemma map_prod_stdGaussian_trotter {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.IsHermitian) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    ((stdGaussian (GaussianSpinConfig n N)).prod (stdGaussian (GaussianSpinConfig n N))).map
      (fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦
        Real.sqrt (2 * s) •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F ((m + 1 : ℕ) * s)) q.1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F s m)) q.2) =
      (stdGaussian (GaussianSpinConfig n N)).map (fun y : GaussianSpinConfig n N ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F s (m + 1))) y) := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F ((m + 1 : ℕ) * s))
  let Bm := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F s m))
  let Bm1 := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F s (m + 1)))
  have hA_herm : (ouDriftMatrix n N F ((m + 1 : ℕ) * s)).IsHermitian := by
    rw [ouDriftMatrix_def]
    exact ((isHermitian_gaussianCouplingKronecker hF).smul (star_trivial _)).exp
  have hBm_psd := trotterCovDiff_posSemidef (n := n) hF hs m
  have hBm1_psd := trotterCovDiff_posSemidef (n := n) hF hs (m + 1)
  apply Measure.ext_of_charFun; ext ξ
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hsplit (q : GaussianSpinConfig n N × GaussianSpinConfig n N) :
      Complex.exp ((⟪Real.sqrt (2 * s) • A q.1 + Bm q.2, ξ⟫ : ℝ) * Complex.I) =
        Complex.exp ((⟪q.1, Real.sqrt (2 * s) • A ξ⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪q.2, Bm ξ⟫ : ℝ) * Complex.I) := by
    rw [inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_toEuclideanCLM_symm' hA_herm q.1 ξ, inner_toEuclideanCLM_symm'
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian q.2 ξ,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  dsimp only [A, Bm] at hsplit
  simp_rw [hsplit, inner_toEuclideanCLM_symm'
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian _ ξ]
  rw [integral_prod_mul
      (f := fun x ↦ Complex.exp ((⟪x, Real.sqrt (2 * s) • A ξ⟫ : ℝ) * Complex.I))
      (g := fun y ↦ Complex.exp ((⟪y, Bm ξ⟫ : ℝ) * Complex.I))]
  change charFun (stdGaussian (GaussianSpinConfig n N)) (Real.sqrt (2 * s) • A ξ) *
      charFun (stdGaussian (GaussianSpinConfig n N)) (Bm ξ) =
    charFun (stdGaussian (GaussianSpinConfig n N)) (Bm1 ξ)
  rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]; congr 1
  have hA_sq : ouDriftMatrix n N F ((m + 1 : ℕ) * s) * ouDriftMatrix n N F ((m + 1 : ℕ) * s) =
      NormedSpace.exp ((-2 * ((m + 1 : ℕ) : ℝ) * s) • gaussianCouplingKronecker n N F) := by
    rw [← ouDriftMatrix_add', ouDriftMatrix_def]; congr 2; ring
  have hq : ‖Real.sqrt (2 * s) • A ξ‖ ^ 2 + ‖Bm ξ‖ ^ 2 = ‖Bm1 ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith), ← real_inner_self_eq_norm_sq,
      inner_toEuclideanCLM_symm' hA_herm, ← toEuclideanCLM_mul, hA_sq,
      ← inner_smul_right, ← smul_apply, ← map_smul, norm_sq_cfc_sqrt_apply hBm_psd ξ,
      norm_sq_cfc_sqrt_apply hBm1_psd ξ, ← inner_add_right, ← add_apply, ← map_add,
      trotterCovDiff_def, trotterCovDiff_def, Finset.sum_range_succ, add_comm]
  have hqC : ((‖Real.sqrt (2 * s) • A ξ‖ ^ 2 : ℝ) : ℂ) + ((‖Bm ξ‖ ^ 2 : ℝ) : ℂ) =
      ((‖Bm1 ξ‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hq
  push_cast at hqC ⊢; linear_combination -hqC / 2

/-- **Closed form for iterated Lie–Trotter steps** (Herbst, Section 3, line 520):
for positive-definite `F`, `s ≥ 0`, and continuous polynomially bounded `f`,
`(trotterStep n N F s)^[m] f x` equals the Mehler-type Gaussian integral with drift
`ouDriftMatrix n N F (m * s)` and covariance `trotterCovDiff n N F s m`. -/
theorem trotterStep_iterate_eq_gaussianIntegral {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {f : GaussianSpinConfig n N → ℝ}
    (hf_cont : Continuous f) (hf_bd : ∃ (C : ℝ) (d : ℕ), ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ d)
    (x : GaussianSpinConfig n N) :
    (trotterStep n N F s)^[m] f x =
      ∫ y : GaussianSpinConfig n N,
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (m * s)) x +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F s m)) y)
        ∂stdGaussian (GaussianSpinConfig n N) := by
  obtain ⟨C, d, hbd⟩ := hf_bd
  have hC : 0 ≤ C := (abs_nonneg _).trans (by simpa using hbd 0)
  induction m generalizing x with
  | zero => simp [trotterCovDiff_def, ouDriftMatrix_def]
  | succ m ih =>
    rw [Function.iterate_succ_apply', trotterStep_apply, euclideanHeatOp_def]
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (((m + 1 : ℕ) : ℝ) * s))
    let B₁ := Real.sqrt (2 * s) • A
    let B₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F s m))
    let γ := stdGaussian (GaussianSpinConfig n N)
    have hsub (y₁ : GaussianSpinConfig n N) :
        ferromagneticDriftOp n N F s ((trotterStep n N F s)^[m] f)
          (x + Real.sqrt (2 * s) • y₁) =
        ∫ y₂ : GaussianSpinConfig n N, f (A x + (B₁ y₁ + B₂ y₂)) ∂γ := by
      rw [ferromagneticDriftOp_def, ih]
      refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_)
      have hA_mul (z : GaussianSpinConfig n N) :
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F ((m : ℝ) * s))
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F s) z) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (((m + 1 : ℕ) : ℝ) * s)) z := by
        rw [← toEuclideanCLM_mul, ← ouDriftMatrix_add',
          show (m : ℝ) * s + s = ((m + 1 : ℕ) : ℝ) * s by push_cast; ring]
      dsimp only [A, B₁, B₂]; congr 1
      simp only [smul_apply, map_add, map_smul, hA_mul x, hA_mul y₁, add_assoc]
    simp_rw [hsub]
    have hint_prod : Integrable (fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦
        f (A x + (B₁ q.1 + B₂ q.2))) (γ.prod γ) := by
      have h1 := integrable_one_add_norm_pow_stdGaussian n N d
      refine ((h1.const_mul (C * (1 + ‖A x‖ + ‖B₁‖ + ‖B₂‖) ^ d)).mul_prod h1).mono'
        (hf_cont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      have htri : 1 + ‖A x + (B₁ q.1 + B₂ q.2)‖ ≤
          (1 + ‖A x‖ + ‖B₁‖ + ‖B₂‖) * (1 + ‖q.1‖) * (1 + ‖q.2‖) := by
        have h12 := norm_add_le (A x) (B₁ q.1 + B₂ q.2); have h2 := norm_add_le (B₁ q.1) (B₂ q.2)
        have hb1 := B₁.le_opNorm q.1; have hb2 := B₂.le_opNorm q.2
        have hn1 : 0 ≤ (1 + ‖A x‖ + ‖B₂‖ * ‖q.2‖) * ‖q.1‖ := by positivity
        have hn2 : 0 ≤ (1 + ‖A x‖ + ‖B₁‖) * ‖q.2‖ := by positivity
        nlinarith [norm_nonneg B₁, norm_nonneg B₂, norm_nonneg q.1, norm_nonneg q.2]
      exact (hbd _).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) htri d) hC).trans_eq (by rw [mul_pow, mul_pow]; ring))
    rw [← integral_prod _ hint_prod, ← integral_map
      (φ := fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦ B₁ q.1 + B₂ q.2)
      (f := fun z ↦ f (A x + z)) (by fun_prop) (hf_cont.comp (by fun_prop)).aestronglyMeasurable]
    dsimp only [B₁, B₂, A]; simp only [smul_apply]
    rw [map_prod_stdGaussian_trotter hF.isHermitian hs m, integral_map (f := fun z ↦
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (((m + 1 : ℕ) : ℝ) * s)) x + z))
      (by fun_prop : Measurable _).aemeasurable (hf_cont.comp (by fun_prop)).aestronglyMeasurable]

/-- Specialization of `trotterStep_iterate_eq_gaussianIntegral` to `f ∈ GaussianCone n N`. -/
theorem trotterStep_iterate_eq_gaussianIntegral_of_mem_gaussianCone {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.PosDef) {s : ℝ} (hs : 0 ≤ s) (m : ℕ)
    {f : GaussianSpinConfig n N → ℝ} (hf : f ∈ GaussianCone n N)
    (x : GaussianSpinConfig n N) :
    (trotterStep n N F s)^[m] f x =
      ∫ y : GaussianSpinConfig n N,
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (m * s)) x +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F s m)) y)
        ∂stdGaussian (GaussianSpinConfig n N) := by
  obtain ⟨C, d, _, hbd⟩ := (hasPolyGrowthDeriv3_of_mem_gaussianCone hf).2.1
  exact trotterStep_iterate_eq_gaussianIntegral hF hs m (continuous_of_mem_gaussianCone hf)
    ⟨C, d, hbd⟩ x

end TrotterClosedForm

/-! ### 3. Convergence of Lie–Trotter Iterates to the Ornstein–Uhlenbeck Semigroup -/

section TrotterConvergence

/-- Convergence of the Lie–Trotter covariance accumulator `trotterCovDiff n N F (t / m) m`
to the Mehler covariance difference `ouCovDiff n N F t` as `m → ∞`. -/
theorem tendsto_trotterCovDiff_div {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ ↦ trotterCovDiff n N F (t / (m : ℝ)) m) atTop (𝓝 (ouCovDiff n N F t)) := by
  have hK_cont : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦
      M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := continuous_pi fun p ↦ continuous_pi fun q ↦ by
    change Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M p.1 q.1 * (1 : Matrix _ _ ℝ) p.2 q.2
    fun_prop
  simp_rw [trotterCovDiff_eq_kronecker]
  rw [ouCovDiff_eq_kronecker, inv_sub_exp_mul_inv_mul_exp_eq_integral hF ht]
  refine (hK_cont.tendsto _).comp ?_
  let φ : ℝ → Matrix (Fin N) (Fin N) ℝ := fun u ↦ NormedSpace.exp ((-u) • F)
  have hφ_deriv (v : ℝ) : HasDerivAt φ (-(NormedSpace.exp ((-v) • F) * F)) v := by
    simpa [φ, neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-F) v
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun v ↦ (hφ_deriv v).continuousAt
  let L : ℝ := Real.exp (2 * t * ‖F‖) * ‖F‖; have hL : 0 ≤ L := by positivity
  have hφ_lip {u b : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) (hb : b ≤ 2 * t) :
      ‖φ b - φ u‖ ≤ L * (b - u) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ (hφ_deriv v).neg)
      ((hφ_cont.mul continuous_const).neg.neg.intervalIntegrable u b)
    simp only [neg_neg, Pi.neg_apply] at hftc
    rw [norm_sub_rev, show φ u - φ b = ∫ v in u..b, NormedSpace.exp ((-v) • F) * F by
      rw [hftc]; abel, ← abs_of_nonneg (sub_nonneg.mpr hub)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_
    rw [Set.uIoc_of_le hub] at hv
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le F (-v)).trans (Real.exp_le_exp.mpr (by
        rw [norm_neg, Real.norm_of_nonneg (hu.trans hv.1.le), mul_comm ‖F‖ v]
        exact mul_le_mul_of_nonneg_right (hv.2.trans hb) (norm_nonneg F)))) (norm_nonneg F))
  simp_rw [show ∀ m k : ℕ, (-2 * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ))) =
    -(2 * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ))) by intro m k; ring]
  rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * t),
    tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := L * (2 * t) ^ 2))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let h : ℝ := (2 * t) / (m : ℝ); have hh : 0 ≤ h := div_nonneg (by linarith) hm_pos.le
  have hsplit : (∫ u in (0 : ℝ)..(2 * t), φ u) =
      ∑ k ∈ Finset.range m, ∫ u in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), φ u := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := φ)
      (a := fun k : ℕ ↦ (k : ℝ) * h) (n := m) fun _ _ ↦ hφ_cont.intervalIntegrable _ _
    simpa [show (m : ℝ) * h = 2 * t by dsimp only [h]; field_simp] using hadj.symm
  have hsum_eq : (∑ k ∈ Finset.range m, (2 * (t / (m : ℝ))) •
      φ (2 * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ)))) - (∫ u in (0 : ℝ)..(2 * t), φ u) =
      ∑ k ∈ Finset.range m, ∫ u in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h),
        (φ (((k + 1 : ℕ) : ℝ) * h) - φ u) := by
    rw [hsplit, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (t / (m : ℝ)) = ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h by
        push_cast; dsimp only [h]; ring,
      show 2 * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ)) = ((k + 1 : ℕ) : ℝ) * h by
        dsimp only [h]; ring, ← intervalIntegral.integral_const,
      intervalIntegral.integral_sub intervalIntegrable_const (hφ_cont.intervalIntegrable _ _)]
  rw [hsum_eq]
  have hterm_bd (k : ℕ) (hk : k ∈ Finset.range m) :
      ‖∫ u in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h),
        (φ (((k + 1 : ℕ) : ℝ) * h) - φ u)‖ ≤ L * h ^ 2 := by
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hb2t : ((k + 1 : ℕ) : ℝ) * h ≤ 2 * t := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      exact (mul_le_mul_of_nonneg_right hk1 hh).trans_eq (by dsimp only [h]; field_simp)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * h)
      fun u hu ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle),
        show ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h by push_cast; ring, sq, mul_assoc])
    rw [Set.uIoc_of_le hle] at hu
    refine (hφ_lip ((mul_nonneg (Nat.cast_nonneg k) hh).trans hu.1.le) hu.2 hb2t).trans
      (mul_le_mul_of_nonneg_left ?_ hL)
    have hku : (k : ℝ) * h ≤ u := hu.1.le; push_cast at hku ⊢; linarith
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans_eq (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [h]; rw [div_pow, mul_pow]; field_simp))

private lemma norm_trotterCovDiff_div_le {n N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ‖trotterCovDiff n N F (t / (m : ℝ)) m‖ ≤
      2 * t * Real.exp (2 * t * ‖gaussianCouplingKronecker n N F‖) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [trotterCovDiff_def]
    simp only [Nat.cast_zero, div_zero, Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [trotterCovDiff_def]
    have hterm (k : ℕ) (hk : k ∈ Finset.range m) : ‖(2 * (t / (m : ℝ))) • NormedSpace.exp
        ((-2 * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ))) • gaussianCouplingKronecker n N F)‖ ≤
        (2 * (t / (m : ℝ))) * Real.exp (2 * t * ‖gaussianCouplingKronecker n N F‖) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      have h2t_nn : 0 ≤ 2 * (t / (m : ℝ)) := by positivity
      rw [norm_smul, Real.norm_of_nonneg h2t_nn]
      refine mul_le_mul_of_nonneg_left ((TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le _
        _).trans (Real.exp_le_exp.mpr ?_)) h2t_nn
      rw [Real.norm_eq_abs, show (-2 : ℝ) * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ)) =
          -(2 * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ))) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      calc ‖gaussianCouplingKronecker n N F‖ * (2 * ((k + 1 : ℕ) : ℝ) * (t / (m : ℝ)))
          ≤ ‖gaussianCouplingKronecker n N F‖ * (2 * (m : ℝ) * (t / (m : ℝ))) := by gcongr
        _ = 2 * t * ‖gaussianCouplingKronecker n N F‖ := by field_simp
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp))

/-- **Pointwise Lie–Trotter convergence** (Herbst, Section 3, line 520): for ferromagnetic `F`,
`t ≥ 0`, and continuous polynomially bounded `f`,
`(trotterStep n N F (t / m))^[m] f x → ouMehlerOp n N F t f x` for every `x`. -/
theorem tendsto_trotterStep_iterate_pointwise {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t) {f : GaussianSpinConfig n N → ℝ}
    (hf_cont : Continuous f) (hf_bd : ∃ (C : ℝ) (d : ℕ), ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ d)
    (x : GaussianSpinConfig n N) :
    Tendsto (fun m : ℕ ↦ (trotterStep n N F (t / (m : ℝ)))^[m] f x)
      atTop (𝓝 (ouMehlerOp n N F t f x)) := by
  obtain ⟨C, d, hbd⟩ := hf_bd
  have hC : 0 ≤ C := (abs_nonneg _).trans (by simpa using hbd 0)
  let At := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
  let K_C : ℝ := 2 * t * Real.exp (2 * t * ‖gaussianCouplingKronecker n N F‖)
  let bound : GaussianSpinConfig n N → ℝ :=
    fun y ↦ C * (1 + ‖At x‖ + Real.sqrt K_C) ^ d * (1 + ‖y‖) ^ d
  have hC_lim : Tendsto (fun m : ℕ ↦ CFC.sqrt (trotterCovDiff n N F (t / (m : ℝ)) m))
      atTop (𝓝 (CFC.sqrt (ouCovDiff n N F t))) :=
    (CFC.continuousOn_sqrt _ (ouCovDiff_posSemidef hF.1 ht).nonneg).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_trotterCovDiff_div hF.1 ht)
        (Eventually.of_forall fun m ↦ (trotterCovDiff_posSemidef hF.1.isHermitian
          (div_nonneg ht (Nat.cast_nonneg m)) m).nonneg))
  have heq_ev : ∀ᶠ m : ℕ in atTop, (trotterStep n N F (t / (m : ℝ)))^[m] f x =
      ∫ y : GaussianSpinConfig n N, f (At x +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (trotterCovDiff n N F (t / (m : ℝ)) m)) y)
        ∂stdGaussian (GaussianSpinConfig n N) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [trotterStep_iterate_eq_gaussianIntegral hF.1 (div_nonneg ht (Nat.cast_nonneg m))
      m hf_cont ⟨C, d, hbd⟩ x, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (by omega))]
  have heval_cont (y : GaussianSpinConfig n N) : Continuous fun M :
      Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M y := by
    rw [show (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) M y) = WithLp.toLp 2 ∘ fun M p ↦ ∑ q, M p q * y.ofLp q by
      ext M p; rw [Matrix.toEuclideanCLM_apply]; rfl]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ)).comp (by fun_prop)
  rw [ouMehlerOp_def]
  refine (tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun _ ↦ (hf_cont.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun m ↦ ae_of_all _ fun y ↦ ?_)
    ((integrable_one_add_norm_pow_stdGaussian n N d).const_mul _)
    (ae_of_all _ fun y ↦ (hf_cont.continuousAt.tendsto).comp (tendsto_const_nhds.add
      (((heval_cont y).continuousAt.tendsto).comp hC_lim)))).congr'
    (heq_ev.mono fun _ h ↦ h.symm)
  rw [Real.norm_eq_abs]
  have hBy : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (CFC.sqrt (trotterCovDiff n N F (t / (m : ℝ)) m)) y‖ ≤ Real.sqrt K_C * ‖y‖ :=
    (norm_cfc_sqrt_apply_le' (trotterCovDiff_posSemidef (n := n) hF.1.isHermitian
      (div_nonneg ht (Nat.cast_nonneg m)) m) y).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (norm_trotterCovDiff_div_le F ht m))
        (norm_nonneg y))
  exact (hbd _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (norm_one_add_le (At x) (Real.sqrt_nonneg K_C) y hBy) d) hC).trans_eq
    (by dsimp only [bound]; rw [mul_pow]; ring))

/-- Pointwise Lie–Trotter convergence for `f ∈ GaussianCone n N`. -/
theorem tendsto_trotterStep_iterate_pointwise_of_mem_gaussianCone {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t)
    {f : GaussianSpinConfig n N → ℝ} (hf : f ∈ GaussianCone n N) (x : GaussianSpinConfig n N) :
    Tendsto (fun m : ℕ ↦ (trotterStep n N F (t / (m : ℝ)))^[m] f x)
      atTop (𝓝 (ouMehlerOp n N F t f x)) := by
  obtain ⟨C, d, _, hbd⟩ := (hasPolyGrowthDeriv3_of_mem_gaussianCone hf).2.1
  exact tendsto_trotterStep_iterate_pointwise hF ht (continuous_of_mem_gaussianCone hf)
    ⟨C, d, hbd⟩ x

/-- **$L^2(\mu)$ Lie–Trotter product convergence** (Herbst, Section 3, line 520): for
ferromagnetic `F`, `t ≥ 0`, and `f ∈ GaussianCone n N`, the Trotter iterates converge in
$L^2(\mu)$ to `ouSemigroupL2 n N hF t.toNNReal f`. -/
theorem tendsto_trotterStep_iterate_L2 {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t)
    {f : GaussianSpinConfig n N → ℝ} (hf : f ∈ GaussianCone n N) :
    Tendsto (fun m : ℕ ↦
        ‖(memLp_two_of_mem_gaussianCone F
            (trotterStep_iterate_mem_gaussianCone hF (div_nonneg ht (Nat.cast_nonneg m)) hf)).toLp
            ((trotterStep n N F (t / (m : ℝ)))^[m] f) -
          ouSemigroupL2 n N hF t.toNNReal ((memLp_two_of_mem_gaussianCone F hf).toLp f)‖)
      atTop (𝓝 0) := by
  let μ := gaussianSpinMeasure n N F; let hf_mem := memLp_two_of_mem_gaussianCone F hf
  let fLp := hf_mem.toLp f; let u := ouMehlerOp n N F t f
  obtain ⟨C, d, hC, hbd⟩ := (hasPolyGrowthDeriv3_of_mem_gaussianCone hf).2.1
  let At := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
  let K_C : ℝ := max (2 * t * Real.exp (2 * t * ‖gaussianCouplingKronecker n N F‖))
    ‖ouCovDiff n N F t‖
  let I_y : ℝ := ∫ y : GaussianSpinConfig n N, (1 + ‖y‖) ^ d ∂stdGaussian (GaussianSpinConfig n N)
  let M_unif : ℝ := C * (1 + ‖At‖ + Real.sqrt K_C) ^ d * I_y
  have hM_unif : 0 ≤ M_unif := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hmehler_int_bd (B : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
      (hB : B.PosSemidef) (hB_le : ‖B‖ ≤ K_C) (x : GaussianSpinConfig n N) :
      |∫ y : GaussianSpinConfig n N, f (At x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B) y)
          ∂stdGaussian (GaussianSpinConfig n N)| ≤ M_unif * (1 + ‖x‖) ^ d := by
    let C₁ : ℝ := C * (1 + ‖At‖ + Real.sqrt K_C) ^ d * (1 + ‖x‖) ^ d
    have hpt_bd (y : GaussianSpinConfig n N) :
        |f (At x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B) y)| ≤ C₁ * (1 + ‖y‖) ^ d := by
      have hBy := (norm_cfc_sqrt_apply_le' hB y).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hB_le) (norm_nonneg y))
      have hnorm : 1 + ‖At x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B) y‖ ≤
          (1 + ‖At‖ + Real.sqrt K_C) * (1 + ‖x‖) * (1 + ‖y‖) :=
        (norm_one_add_le (At x) (Real.sqrt_nonneg K_C) y hBy).trans (mul_le_mul_of_nonneg_right
          (by have := At.le_opNorm x
              nlinarith [norm_nonneg At, norm_nonneg x, Real.sqrt_nonneg K_C]) (by positivity))
      exact (hbd _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm d)
        hC).trans_eq (by dsimp only [C₁]; rw [mul_pow, mul_pow]; ring))
    refine abs_integral_le_integral_abs.trans ((integral_mono (integrable_poly_stdGaussian _
      ((continuous_of_mem_gaussianCone hf).comp (by fun_prop)).measurable hpt_bd).abs
      ((integrable_one_add_norm_pow_stdGaussian n N d).const_mul _) hpt_bd).trans_eq ?_)
    rw [integral_const_mul]; dsimp only [M_unif, C₁, I_y]; ring
  have hu_bd (x) : |u x| ≤ M_unif * (1 + ‖x‖) ^ d := by
    rw [show u x = ouMehlerOp n N F t f x from rfl, ouMehlerOp_def]
    exact hmehler_int_bd (ouCovDiff n N F t) (ouCovDiff_posSemidef hF.1 ht) (le_max_right _ _) x
  have hsq_tend : Tendsto (fun m : ℕ ↦
      ∫ x, ((trotterStep n N F (t / (m : ℝ)))^[m] f x - u x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hdom_ev : ∀ᶠ m : ℕ in atTop, ∀ᵐ x ∂μ,
        ‖((trotterStep n N F (t / (m : ℝ)))^[m] f x - u x) ^ 2‖ ≤
          (2 * M_unif) ^ 2 * (1 + ‖x‖) ^ (2 * d) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      refine ae_of_all _ fun x ↦ ?_
      have hfm : |(trotterStep n N F (t / (m : ℝ)))^[m] f x| ≤ M_unif * (1 + ‖x‖) ^ d := by
        rw [trotterStep_iterate_eq_gaussianIntegral_of_mem_gaussianCone hF.1
          (div_nonneg ht (Nat.cast_nonneg m)) m hf x,
          mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (by omega))]
        exact hmehler_int_bd _ (trotterCovDiff_posSemidef hF.1.isHermitian
          (div_nonneg ht (Nat.cast_nonneg m)) m)
          ((norm_trotterCovDiff_div_le F ht m).trans (le_max_left _ _)) x
      have hdiff : |(trotterStep n N F (t / (m : ℝ)))^[m] f x - u x| ≤
          2 * M_unif * (1 + ‖x‖) ^ d :=
        (abs_sub _ _).trans ((add_le_add hfm (hu_bd x)).trans_eq (by ring))
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq
        (by rw [mul_pow, ← pow_mul, mul_comm d 2])
    simpa [u] using tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (2 * M_unif) ^ 2 * (1 + ‖x‖) ^ (2 * d))
      (Eventually.of_forall fun m ↦ (((continuous_of_mem_gaussianCone
        (trotterStep_iterate_mem_gaussianCone hF (div_nonneg ht (Nat.cast_nonneg m)) hf)).sub
        (continuous_of_mem_gaussianCone (ouMehlerOp_mem_gaussianCone hF ht hf))).pow
        2).aestronglyMeasurable) hdom_ev
      (integrable_poly_gaussianSpinMeasure hF _ (by fun_prop) (C := (2 * M_unif) ^ 2)
        (d := 2 * d) fun _ ↦ by rw [abs_of_nonneg (by positivity)])
      (ae_of_all _ fun x ↦ ((tendsto_trotterStep_iterate_pointwise_of_mem_gaussianCone hF ht
        hf x).sub (tendsto_const_nhds (x := u x))).pow 2)
  have hnorm_eq (m : ℕ) :
      ‖(memLp_two_of_mem_gaussianCone F
          (trotterStep_iterate_mem_gaussianCone hF (div_nonneg ht (Nat.cast_nonneg m)) hf)).toLp
          ((trotterStep n N F (t / (m : ℝ)))^[m] f) -
        ouSemigroupL2 n N hF t.toNNReal fLp‖ =
      Real.sqrt (∫ x, ((trotterStep n N F (t / (m : ℝ)))^[m] f x - u x) ^ 2 ∂μ) := by
    let hgm := memLp_two_of_mem_gaussianCone F
      (trotterStep_iterate_mem_gaussianCone hF (div_nonneg ht (Nat.cast_nonneg m)) (m := m) hf)
    let gm := hgm.toLp ((trotterStep n N F (t / (m : ℝ)))^[m] f)
    rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub gm (ouSemigroupL2 n N hF t.toNNReal fLp), hgm.coeFn_toLp,
      ouSemigroupL2Op_coeFn n N hF t.toNNReal fLp,
      ouMehlerOp_ae_congr hF (t := (t.toNNReal : ℝ)) t.toNNReal.2 (MemLp.coeFn_toLp hf_mem)]
      with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hx2, ouSemigroupL2_apply, hx3, hx4, Real.coe_toNNReal t ht]
    simp only [u, RCLike.inner_apply, conj_trivial, sq]
  rw [funext hnorm_eq]
  have hsqrt := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hsq_tend
  rwa [Real.sqrt_zero] at hsqrt

end TrotterConvergence

/-! ### 4. Harmonic Oscillator Unitary Conjugation and Trace Coefficient Counterexample -/

section HarmonicOscillator

private def coordCLM' {n N : ℕ} (q : Fin N × Fin n) : GaussianSpinConfig n N →L[ℝ] ℝ :=
  (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin N × Fin n ↦ ℝ) q).toContinuousLinearMap

/-- Quadratic Gaussian potential $Q(x) = \frac{1}{2} \langle x, \widetilde{F} x \rangle =
\frac{1}{2} \sum_{i,j=1}^N F_{ij} \langle x_i, x_j \rangle$ (Herbst, Section 3, line 518). -/
@[expose] def ouPotential (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ)
    (x : GaussianSpinConfig n N) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F) x⟫

/-- Definitional unfolding of `ouPotential`. -/
theorem ouPotential_def (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) :
    ouPotential n N F = fun x ↦
      (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F) x⟫ := rfl

@[simp]
theorem ouPotential_apply (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (x : GaussianSpinConfig n N) :
    ouPotential n N F x =
      (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F) x⟫ := rfl

/-- Expansion of `ouPotential n N F x` as a double sum of spin inner products. -/
theorem ouPotential_eq_sum_inner (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ)
    (x : GaussianSpinConfig n N) :
    ouPotential n N F x =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, F i j * ⟪spinAt i x, spinAt j x⟫ := by
  rw [ouPotential_apply, ← inner_gaussianCouplingKronecker_eq_sum]; rfl

/-- **Harmonic oscillator unitary conjugation** (Herbst, Section 3, line 520): for symmetric `F`
(`hF : F.IsHermitian`) and $C^2$ function `ψ`,
$$e^{-Q(x)/2} A(e^{Q/2} \psi)(x) = \Delta \psi(x) -
  \left(\frac{\|\widetilde{F} x\|^2}{4} - \frac{n}{2} \mathrm{tr}\, F\right) \psi(x).$$ -/
theorem exp_half_Q_ouGenerator_eq_neg_harmonicOscillator {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.IsHermitian)
    {ψ : GaussianSpinConfig n N → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : GaussianSpinConfig n N) :
    Real.exp (-(ouPotential n N F x / 2)) *
        ouGeneratorApply n N F (fun y ↦ Real.exp (ouPotential n N F y / 2) * ψ y) x =
      (∑ p : Fin N × Fin n,
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1)) x
            (EuclideanSpace.single p 1)) -
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F) x‖ ^ 2 / 4 -
          ((n : ℝ) / 2) * Matrix.trace F) * ψ x := by
  let FtCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F)
  have hFt_herm := isHermitian_gaussianCouplingKronecker (n := n) hF
  let u : GaussianSpinConfig n N → ℝ := fun y ↦ Real.exp (ouPotential n N F y / 2)
  have hQ_fderiv (y : GaussianSpinConfig n N) :
      HasFDerivAt (ouPotential n N F) (innerSL ℝ (FtCLM y)) y := by
    refine (((hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (FtCLM.hasFDerivAt (x := y))).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
      innerSL_apply_apply]
    dsimp only [FtCLM]; rw [← inner_toEuclideanCLM_symm' hFt_herm y v, real_inner_comm v]; ring
  have hu_fderiv (y : GaussianSpinConfig n N) :
      HasFDerivAt u (((1 / 2 : ℝ) * u y) • innerSL ℝ (FtCLM y)) y :=
    ((by simpa [div_eq_mul_inv, mul_comm] using (hQ_fderiv y).const_mul (1 / 2 : ℝ) :
      HasFDerivAt (fun z ↦ ouPotential n N F z / 2)
        ((1 / 2 : ℝ) • innerSL ℝ (FtCLM y)) y).exp).congr_fderiv
      (by ext v; simp only [u, smul_apply, smul_eq_mul]; ring)
  have hψ_diff1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hψ_diff2 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have hg_fderiv (y : GaussianSpinConfig n N) : fderiv ℝ (fun z ↦ u z * ψ z) y =
      (u y * (1 / 2 : ℝ) * ψ y) • innerSL ℝ (FtCLM y) + u y • fderiv ℝ ψ y := by
    rw [((hu_fderiv y).fun_mul (hψ_diff1 y).hasFDerivAt).fderiv]
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hg_drift : fderiv ℝ (fun z ↦ u z * ψ z) x (FtCLM x) =
      u x * (‖FtCLM x‖ ^ 2 / 2 * ψ x + fderiv ℝ ψ x (FtCLM x)) := by
    rw [hg_fderiv x]; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]; ring
  have hinner_single (z : GaussianSpinConfig n N) (p) : ⟪z, EuclideanSpace.single p (1 : ℝ)⟫ =
      z.ofLp p := by simp [EuclideanSpace.inner_single_right]
  have hg_second (p : Fin N × Fin n) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z * ψ z) y (EuclideanSpace.single p 1)) x
          (EuclideanSpace.single p 1) =
        u x * (((FtCLM x).ofLp p) ^ 2 / 4 * ψ x + ((1 / 2 : ℝ) * F p.1 p.1) * ψ x +
          (FtCLM x).ofLp p * fderiv ℝ ψ x (EuclideanSpace.single p 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1)) x
            (EuclideanSpace.single p 1)) := by
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ u z * ψ z) y (EuclideanSpace.single p 1)) =
        fun y ↦ (1 / 2 : ℝ) * (u y * ((coordCLM' p ∘L FtCLM) y * ψ y)) +
          u y * fderiv ℝ ψ y (EuclideanSpace.single p 1) := by
      ext y; rw [hg_fderiv y]
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hinner_single]
      change _ = (1 / 2 : ℝ) * (u y * ((FtCLM y).ofLp p * ψ y)) + _; ring
    have hd1 := (((hu_fderiv x).fun_mul ((coordCLM' p ∘L FtCLM).hasFDerivAt.fun_mul
      (hψ_diff1 x).hasFDerivAt))).const_mul (1 / 2 : ℝ)
    have hd_ψp : HasFDerivAt (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1))
        (fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1)) x) x :=
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p 1)).hasFDerivAt
        (x := fderiv ℝ ψ x)).comp x (hψ_diff2 x).hasFDerivAt).differentiableAt.hasFDerivAt
    have hFpp : coordCLM' p (FtCLM (EuclideanSpace.single p 1)) = F p.1 p.1 := by
      change ∑ q : Fin N × Fin n, gaussianCouplingKronecker n N F p q *
        (EuclideanSpace.single p (1 : ℝ)).ofLp q = F p.1 p.1
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Ne.symm hqp])
        (fun hp ↦ (hp (Finset.mem_univ p)).elim)]
      simp [gaussianCouplingKronecker_def, Matrix.kroneckerMap_apply]
    rw [heq, (hd1.fun_add ((hu_fderiv x).fun_mul hd_ψp)).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, hinner_single, show coordCLM' p (FtCLM x) = (FtCLM x).ofLp p from rfl,
      hFpp]
    ring
  have hlap_split : (∑ p : Fin N × Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z * ψ z) y (EuclideanSpace.single p 1)) x
        (EuclideanSpace.single p 1)) =
      u x * (‖FtCLM x‖ ^ 2 / 4 * ψ x + ((n : ℝ) / 2) * Matrix.trace F * ψ x +
        fderiv ℝ ψ x (FtCLM x) +
        ∑ p : Fin N × Fin n, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1)) x
          (EuclideanSpace.single p 1)) := by
    simp_rw [hg_second, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ p, ((FtCLM x).ofLp p) ^ 2 / 4 * ψ x) = ‖FtCLM x‖ ^ 2 / 4 * ψ x := by
      rw [← Finset.sum_mul, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have h2 : (∑ p : Fin N × Fin n, (1 / 2 : ℝ) * F p.1 p.1 * ψ x) =
        ((n : ℝ) / 2) * Matrix.trace F * ψ x := by
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rw [← Finset.mul_sum, Matrix.trace]; simp only [Matrix.diag_apply]; ring
    have h3 : (∑ p, (FtCLM x).ofLp p * fderiv ℝ ψ x (EuclideanSpace.single p 1)) =
        fderiv ℝ ψ x (FtCLM x) := by
      simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]; congr 1
      ext q; simp [Pi.single_apply]
    rw [h1, h2, h3]
  rw [ouGeneratorApply_def, hlap_split, hg_drift, ← mul_sub, ← mul_assoc,
    show Real.exp (-(ouPotential n N F x / 2)) * u x = 1 from by
      dsimp only [u]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero], one_mul]
  dsimp only [FtCLM]; ring

/-- **Source erratum counterexample (`main.tex:520`, `arXiv:2209.11850v1`)**:
the source outline omits the factor `1 / 2` on `n * Matrix.trace F` in the harmonic oscillator
Hamiltonian $H = -\Delta + |Fx|^2/4 - n\,\mathrm{tr}\,F$. For `n = 1`, `N = 1`, `F = 1`,
`ψ = fun _ ↦ 1`, and `x = 0`, the left-hand side $e^{-Q(0)/2} A(e^{Q/2}\psi)(0)$ equals `1 / 2`,
whereas the source's expression gives `1`. -/
theorem harmonic_oscillator_trace_coeff_source_counterexample :
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ψ : GaussianSpinConfig 1 1 → ℝ := fun _ ↦ 1
    let x : GaussianSpinConfig 1 1 := 0
    IsFerromagneticCoupling F ∧ ψ ∈ GaussianCone 1 1 ∧ ContDiff ℝ ⊤ ψ ∧
      (Real.exp (-(ouPotential 1 1 F x / 2)) *
        ouGeneratorApply 1 1 F (fun y ↦ Real.exp (ouPotential 1 1 F y / 2) * ψ y) x = 1 / 2) ∧
      ((∑ p : Fin 1 × Fin 1, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1)) x
            (EuclideanSpace.single p 1)) -
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker 1 1 F) x‖ ^ 2 / 4 -
          (1 : ℝ) * Matrix.trace F) * ψ x = 1) ∧
      Real.exp (-(ouPotential 1 1 F x / 2)) *
        ouGeneratorApply 1 1 F (fun y ↦ Real.exp (ouPotential 1 1 F y / 2) * ψ y) x ≠
      (∑ p : Fin 1 × Fin 1, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1)) x
            (EuclideanSpace.single p 1)) -
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker 1 1 F) x‖ ^ 2 / 4 -
          (1 : ℝ) * Matrix.trace F) * ψ x := by
  intro F ψ x
  have hlhs : Real.exp (-(ouPotential 1 1 F x / 2)) *
      ouGeneratorApply 1 1 F (fun y ↦ Real.exp (ouPotential 1 1 F y / 2) * ψ y) x = 1 / 2 := by
    rw [exp_half_Q_ouGenerator_eq_neg_harmonicOscillator Matrix.isHermitian_one
      ((contDiff_const : ContDiff ℝ ⊤ ψ).of_le le_top) x]; simp [x]
  have hrhs : (∑ p : Fin 1 × Fin 1, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single p 1)) x
        (EuclideanSpace.single p 1)) -
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker 1 1 F) x‖ ^ 2 / 4 -
        (1 : ℝ) * Matrix.trace F) * ψ x = 1 := by simp [x, ψ, F]
  exact ⟨⟨Matrix.PosDef.one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩,
    one_mem_gaussianCone 1 1, contDiff_const, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end HarmonicOscillator

end Papers.arxiv_2209_11850
end
