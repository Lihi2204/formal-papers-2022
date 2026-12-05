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

public import Papers.arxiv_2209_11850.GaussianConeInvariance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Self-Adjointness and Large-Time Ergodicity of the Ornstein–Uhlenbeck Semigroup

Building on `Papers.«arxiv-2209.11850».GaussianConeInvariance`, we prove the two global $L^2(\mu)$
spectral properties of the ferromagnetic Ornstein–Uhlenbeck semigroup $e^{tA}$ needed in Section 3
(`Proposition 3.1`) of Ira Herbst, *Griffiths inequalities for non-interacting rotors*
(`arXiv:2209.11850v1`, lines 518–524):

1. **Self-adjointness in $L^2(\mu)$** (`inner_ouSemigroupL2_symm`): using characteristic functions
   (`Measure.ext_of_charFun`), the joint Gaussian law $(X, e^{-t\widetilde{F}} X + C_t^{1/2} Y)$
   under $\mu \otimes \mu_{\mathrm{std}}$ is symmetric under swapping coordinates, so
   $\langle f, e^{tA} g \rangle_{L^2(\mu)} = \langle e^{tA} f, g \rangle_{L^2(\mu)}$.
2. **Large-time ergodicity ($t \to \infty$)** (`tendsto_ouMehlerOp_atTop`,
   `tendsto_inner_ouSemigroupL2_atTop`): since $F > 0$ implies $e^{-tF} \to 0$ exponentially,
   $C_t \to \Sigma$ and $\langle f, e^{tA} g \rangle_{L^2(\mu)} \to
   (\int f\, d\mu)(\int g\, d\mu)$ as $t \to \infty$.

## Main declarations

- `integral_mul_ouMehlerOp_symm`, `inner_ouSemigroupL2_symm`: symmetry of `ouMehlerOp` and
  self-adjointness of `ouSemigroupL2` in $L^2(\mu)$.
- `tendsto_ouMehlerOp_atTop`, `tendsto_inner_ouSemigroupL2_atTop`: ergodicity of $e^{tA}$ as
  $t \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 3, lines 518–524):
  - Self-adjointness of $e^{tA}$ in $L^2(\mu)$ and $t \to \infty$ convergence to equilibrium:
    `integral_mul_ouMehlerOp_symm`, `inner_ouSemigroupL2_symm`, `tendsto_ouMehlerOp_atTop`,
    `tendsto_inner_ouSemigroupL2_atTop`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology NormedSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder Matrix

namespace Papers.arxiv_2209_11850

section L2SelfAdjointAndErgodic

open scoped Matrix.Norms.L2Operator

private lemma isHermitian_exp_of_isHermitian_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : (NormedSpace.exp M).IsHermitian := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let trLM : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }
  have hL : Continuous trLM := by
    change Continuous fun A : Matrix ι ι ℝ ↦ Matrix.transpose A
    fun_prop
  have hser := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map trLM.toAddMonoidHom hL
  have hser2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  change trLM.toAddMonoidHom (NormedSpace.exp M) = NormedSpace.exp M
  rw [← hser.tsum_eq, ← hser2.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Function.comp_apply]
  change Matrix.transpose ((k.factorial : ℝ)⁻¹ • M ^ k) = (k.factorial : ℝ)⁻¹ • M ^ k
  rw [Matrix.transpose_smul, Matrix.transpose_pow]
  have hMT : Matrix.transpose M = M := by simpa [Matrix.IsHermitian] using hM
  rw [hMT]

private lemma ouDriftMatrix_isHermitian_gt {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) (t : ℝ) : (ouDriftMatrix n N F t).IsHermitian := by
  rw [ouDriftMatrix_def]
  exact isHermitian_exp_of_isHermitian_gt
    ((gaussianCouplingKronecker_posDef hF).isHermitian.smul (star_trivial (-t)))

private lemma commute_gaussianSpinCov_ouDriftMatrix_gt {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.PosDef) (t : ℝ) :
    Commute (gaussianSpinCov n N F) (ouDriftMatrix n N F t) := by
  have hS : (gaussianSpinCov n N F).PosDef := by
    rw [gaussianSpinCov_eq_kronecker]
    exact hF.inv.kronecker Matrix.PosDef.one
  have hcommF : Commute (gaussianSpinCov n N F) (gaussianCouplingKronecker n N F) := by
    rw [Commute, SemiconjBy, ← gaussianSpinCov_inv_eq hF,
      Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit,
      Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit]
  rw [ouDriftMatrix_def]
  exact (hcommF.smul_right (-t)).exp_right

private lemma inner_toEuclideanCLM_symm_gt {n N : ℕ}
    {S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hS : S.IsHermitian)
    (u v : GaussianSpinConfig n N) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S u, v⟫ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hST : ∀ p q, S q p = S p q := by
    have hT : Matrix.transpose S = S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS.eq
    exact fun p q ↦ congrFun (congrFun hT p) q
  have hSu : ∀ p, (Matrix.toEuclideanCLM (𝕜 := ℝ) S u).ofLp p = ∑ q, S p q * u.ofLp q :=
    fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
  have hSv : ∀ p, (Matrix.toEuclideanCLM (𝕜 := ℝ) S v).ofLp p = ∑ q, S p q * v.ofLp q :=
    fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
  simp_rw [hSu, hSv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hST p q]
  ring

private lemma quadForm_symmetric_matrix_eq_gt {n N : ℕ}
    {S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hS : S.PosSemidef)
    (ξ : GaussianSpinConfig n N) :
    ∑ i : Fin N × Fin n, ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ).ofLp i) ^ 2 =
      ξ.ofLp ⬝ᵥ Matrix.mulVec S ξ.ofLp := by
  have hB_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hB_T : Matrix.transpose (CFC.sqrt S) = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hB_ofLp : (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ).ofLp =
      Matrix.mulVec (CFC.sqrt S) ξ.ofLp := by
    rw [Matrix.toEuclideanCLM_apply]; rfl
  rw [hB_ofLp]
  conv_rhs => rw [← hB_sq, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hpq := congrFun (congrFun hB_T q) p
  dsimp only [Matrix.transpose_apply] at hpq
  rw [hpq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma quadForm_ou_symm_eq {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t)
    (ξ₁ ξ₂ : GaussianSpinConfig n N) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
    let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t))
    ((ξ₁ + A ξ₂).ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ (ξ₁ + A ξ₂).ofLp)) +
      ∑ i : Fin N × Fin n, ((B ξ₂).ofLp i) ^ 2 =
    ((ξ₂ + A ξ₁).ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ (ξ₂ + A ξ₁).ofLp)) +
      ∑ i : Fin N × Fin n, ((B ξ₁).ofLp i) ^ 2 := by
  intro A B
  have hB_sq : ∀ ξ : GaussianSpinConfig n N,
      ∑ i : Fin N × Fin n, ((B ξ).ofLp i) ^ 2 =
        ξ.ofLp ⬝ᵥ ((ouCovDiff n N F t) *ᵥ ξ.ofLp) :=
    quadForm_symmetric_matrix_eq_gt (ouCovDiff_posSemidef hF.1 ht)
  have hA_ofLp : ∀ ξ : GaussianSpinConfig n N, (A ξ).ofLp = (ouDriftMatrix n N F t) *ᵥ ξ.ofLp :=
    fun ξ ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
  have hA_T : Matrix.transpose (ouDriftMatrix n N F t) = ouDriftMatrix n N F t := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (ouDriftMatrix_isHermitian_gt hF.1 t).eq
  have hS_T : Matrix.transpose (gaussianSpinCov n N F) = gaussianSpinCov n N F := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (gaussianSpinCov_posDef hF).isHermitian.eq
  have hcomm : gaussianSpinCov n N F * ouDriftMatrix n N F t =
      ouDriftMatrix n N F t * gaussianSpinCov n N F :=
    (commute_gaussianSpinCov_ouDriftMatrix_gt hF.1 t).eq
  have hexp : ∀ u v : GaussianSpinConfig n N,
      ((u + A v).ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ (u + A v).ofLp)) +
        ∑ i : Fin N × Fin n, ((B v).ofLp i) ^ 2 =
      u.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ u.ofLp) +
        2 * (u.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ v.ofLp)) +
        v.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ v.ofLp) := by
    intro u v
    rw [hB_sq v, WithLp.ofLp_add, hA_ofLp v, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add]
    have hcross1 : u.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp)) =
        u.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ v.ofLp) := by
      rw [Matrix.mulVec_mulVec]
    have hcross2 : ((ouDriftMatrix n N F t) *ᵥ v.ofLp) ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ u.ofLp) =
        u.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ v.ofLp) := by
      calc ((ouDriftMatrix n N F t) *ᵥ v.ofLp) ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ u.ofLp)
          = ((gaussianSpinCov n N F) *ᵥ u.ofLp) ⬝ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp) :=
              dotProduct_comm _ _
        _ = ((gaussianSpinCov n N F)ᵀ *ᵥ u.ofLp) ⬝ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp) := by
              rw [hS_T]
        _ = (u.ofLp ᵥ* gaussianSpinCov n N F) ⬝ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp) := by
              rw [Matrix.mulVec_transpose]
        _ = u.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp)) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = u.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ v.ofLp) := by
              rw [Matrix.mulVec_mulVec]
    have hquadA : ((ouDriftMatrix n N F t) *ᵥ v.ofLp) ⬝ᵥ
        ((gaussianSpinCov n N F) *ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp)) =
        v.ofLp ⬝ᵥ ((ouDriftMatrix n N F t * gaussianSpinCov n N F *
          ouDriftMatrix n N F t) *ᵥ v.ofLp) := by
      calc ((ouDriftMatrix n N F t) *ᵥ v.ofLp) ⬝ᵥ
            ((gaussianSpinCov n N F) *ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp))
          = ((ouDriftMatrix n N F t)ᵀ *ᵥ v.ofLp) ⬝ᵥ
              ((gaussianSpinCov n N F) *ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp)) := by
              rw [hA_T]
        _ = (v.ofLp ᵥ* ouDriftMatrix n N F t) ⬝ᵥ
              ((gaussianSpinCov n N F) *ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp)) := by
              rw [Matrix.mulVec_transpose]
        _ = v.ofLp ⬝ᵥ ((ouDriftMatrix n N F t) *ᵥ
              ((gaussianSpinCov n N F) *ᵥ ((ouDriftMatrix n N F t) *ᵥ v.ofLp))) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = v.ofLp ⬝ᵥ ((ouDriftMatrix n N F t * gaussianSpinCov n N F *
              ouDriftMatrix n N F t) *ᵥ v.ofLp) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hsumC : v.ofLp ⬝ᵥ ((ouDriftMatrix n N F t * gaussianSpinCov n N F *
          ouDriftMatrix n N F t) *ᵥ v.ofLp) +
        v.ofLp ⬝ᵥ ((ouCovDiff n N F t) *ᵥ v.ofLp) =
        v.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ v.ofLp) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, ouCovDiff_def, add_sub_cancel]
    rw [hcross1, hcross2, hquadA]
    linarith [hsumC]
  rw [hexp ξ₁ ξ₂, hexp ξ₂ ξ₁]
  have hsym_cross : ξ₁.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ ξ₂.ofLp) =
      ξ₂.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ ξ₁.ofLp) := by
    calc ξ₁.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ ξ₂.ofLp)
        = (ξ₁.ofLp ᵥ* (gaussianSpinCov n N F * ouDriftMatrix n N F t)) ⬝ᵥ ξ₂.ofLp :=
            Matrix.dotProduct_mulVec _ _ _
      _ = ((gaussianSpinCov n N F * ouDriftMatrix n N F t)ᵀ *ᵥ ξ₁.ofLp) ⬝ᵥ ξ₂.ofLp := by
            rw [Matrix.mulVec_transpose]
      _ = ((ouDriftMatrix n N F t * gaussianSpinCov n N F) *ᵥ ξ₁.ofLp) ⬝ᵥ ξ₂.ofLp := by
            rw [Matrix.transpose_mul, hA_T, hS_T]
      _ = ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ ξ₁.ofLp) ⬝ᵥ ξ₂.ofLp := by
            rw [hcomm]
      _ = ξ₂.ofLp ⬝ᵥ ((gaussianSpinCov n N F * ouDriftMatrix n N F t) *ᵥ ξ₁.ofLp) :=
            dotProduct_comm _ _
  rw [hsym_cross]
  ring

private lemma map_prod_gaussianSpinMeasure_stdGaussian_ou_symm {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t) :
    let Φ : GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N :=
      fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) q.1 +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2
    ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map
        (fun q ↦ (q.1, Φ q)) =
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map
        (fun q ↦ (Φ q, q.1)) := by
  intro Φ
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t))
  have hB_herm : (CFC.sqrt (ouCovDiff n N F t)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouCovDiff n N F t))).isHermitian
  let E2 := EuclideanSpace ℝ ((Fin N × Fin n) ⊕ (Fin N × Fin n))
  let toE2 : GaussianSpinConfig n N × GaussianSpinConfig n N → E2 :=
    fun q ↦ WithLp.toLp 2 (Sum.elim q.1.ofLp q.2.ofLp)
  let ofE2 : E2 → GaussianSpinConfig n N × GaussianSpinConfig n N :=
    fun z ↦ (WithLp.toLp 2 (fun p ↦ z.ofLp (Sum.inl p)),
      WithLp.toLp 2 (fun p ↦ z.ofLp (Sum.inr p)))
  have htoE2_cont : Continuous toE2 := by
    refine (PiLp.continuous_toLp 2 (fun _ : (Fin N × Fin n) ⊕ (Fin N × Fin n) ↦ ℝ)).comp ?_
    refine continuous_pi fun s ↦ ?_
    rcases s with p | p <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hofE2_cont : Continuous ofE2 := by
    have h1 : Continuous (fun z : E2 ↦ fun p : Fin N × Fin n ↦ z.ofLp (Sum.inl p)) :=
      continuous_pi fun p ↦ (continuous_apply (Sum.inl p)).comp
        (PiLp.continuous_ofLp 2 (fun _ : (Fin N × Fin n) ⊕ (Fin N × Fin n) ↦ ℝ))
    have h2 : Continuous (fun z : E2 ↦ fun p : Fin N × Fin n ↦ z.ofLp (Sum.inr p)) :=
      continuous_pi fun p ↦ (continuous_apply (Sum.inr p)).comp
        (PiLp.continuous_ofLp 2 (fun _ : (Fin N × Fin n) ⊕ (Fin N × Fin n) ↦ ℝ))
    exact Continuous.prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ)).comp h1)
      ((PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ)).comp h2)
  have hleft_inv : ∀ q, ofE2 (toE2 q) = q := fun q ↦ by ext <;> rfl
  have hinner_E2 : ∀ (x₁ x₂ : GaussianSpinConfig n N) (ξ : E2),
      ⟪toE2 (x₁, x₂), ξ⟫ = ⟪x₁, (ofE2 ξ).1⟫ + ⟪x₂, (ofE2 ξ).2⟫ := fun x₁ x₂ ξ ↦ by
    dsimp only [toE2, ofE2]
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
    rfl
  have hcf : ∀ (ξ₁ ξ₂ : GaussianSpinConfig n N),
      (∫ q : GaussianSpinConfig n N × GaussianSpinConfig n N,
        Complex.exp ((⟪q.1, ξ₁⟫ + ⟪Φ q, ξ₂⟫ : ℝ) * Complex.I)
        ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N)))) =
      Complex.exp (-((((ξ₁ + A ξ₂).ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ (ξ₁ + A ξ₂).ofLp) +
        ∑ i : Fin N × Fin n, ((B ξ₂).ofLp i) ^ 2 : ℝ) : ℂ) / 2)) := by
    intro ξ₁ ξ₂
    have hsplit : ∀ q : GaussianSpinConfig n N × GaussianSpinConfig n N,
        Complex.exp ((⟪q.1, ξ₁⟫ + ⟪Φ q, ξ₂⟫ : ℝ) * Complex.I) =
          Complex.exp ((⟪q.1, ξ₁ + A ξ₂⟫ : ℝ) * Complex.I) *
            Complex.exp ((⟪q.2, B ξ₂⟫ : ℝ) * Complex.I) := by
      intro q
      change Complex.exp (((⟪q.1, ξ₁⟫ + ⟪A q.1 + B q.2, ξ₂⟫ : ℝ)) * Complex.I) = _
      rw [inner_add_left,
        inner_toEuclideanCLM_symm_gt (ouDriftMatrix_isHermitian_gt hF.1 t) q.1 ξ₂,
        inner_toEuclideanCLM_symm_gt hB_herm q.2 ξ₂,
        inner_add_right,
        show ⟪q.1, ξ₁⟫ + (⟪q.1, A ξ₂⟫ + ⟪q.2, B ξ₂⟫) =
          (⟪q.1, ξ₁⟫ + ⟪q.1, A ξ₂⟫) + ⟪q.2, B ξ₂⟫ by ring,
        Complex.ofReal_add, add_mul, Complex.exp_add]
    simp_rw [hsplit]
    rw [integral_prod_mul (f := fun x : GaussianSpinConfig n N ↦
          Complex.exp ((⟪x, ξ₁ + A ξ₂⟫ : ℝ) * Complex.I))
        (g := fun y : GaussianSpinConfig n N ↦
          Complex.exp ((⟪y, B ξ₂⟫ : ℝ) * Complex.I))]
    change charFun (gaussianSpinMeasure n N F) (ξ₁ + A ξ₂) *
        charFun (stdGaussian (GaussianSpinConfig n N)) (B ξ₂) = _
    rw [gaussianSpinMeasure_def,
      charFun_multivariateGaussian (gaussianSpinCov_posDef hF).posSemidef (ξ₁ + A ξ₂),
      charFun_stdGaussian (B ξ₂), ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hB_normR : ‖B ξ₂‖ ^ 2 = ∑ i : Fin N × Fin n, ((B ξ₂).ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hB_normC : (‖B ξ₂‖ : ℂ) ^ 2 =
        ((∑ i : Fin N × Fin n, ((B ξ₂).ofLp i) ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hB_normR
    rw [hB_normC]
    push_cast
    ring
  have hswap : ∀ (f₁ f₂ : GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N)
      (u₁ u₂ : GaussianSpinConfig n N),
      (∫ q : GaussianSpinConfig n N × GaussianSpinConfig n N,
        Complex.exp ((⟪f₁ q, u₁⟫ + ⟪f₂ q, u₂⟫ : ℝ) * Complex.I)
        ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N)))) =
      ∫ q : GaussianSpinConfig n N × GaussianSpinConfig n N,
        Complex.exp ((⟪f₂ q, u₂⟫ + ⟪f₁ q, u₁⟫ : ℝ) * Complex.I)
        ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) := by
    intro f₁ f₂ u₁ u₂
    exact integral_congr_ae (ae_of_all _ fun q ↦ by ring_nf)
  have hmapE2 :
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map
        (fun q ↦ toE2 (q.1, Φ q)) =
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map
        (fun q ↦ toE2 (Φ q, q.1)) := by
    apply Measure.ext_of_charFun
    ext ξ
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
      charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [hinner_E2]
    rw [hcf (ofE2 ξ).1 (ofE2 ξ).2,
      hswap Φ (fun q ↦ q.1) (ofE2 ξ).1 (ofE2 ξ).2,
      hcf (ofE2 ξ).2 (ofE2 ξ).1]
    congr 3
    exact_mod_cast quadForm_ou_symm_eq hF ht (ofE2 ξ).1 (ofE2 ξ).2
  have hpush := congrArg (fun m : Measure E2 ↦ m.map ofE2) hmapE2
  rw [Measure.map_map hofE2_cont.measurable (by fun_prop),
    Measure.map_map hofE2_cont.measurable (by fun_prop)] at hpush
  have hcomp1 : (ofE2 ∘ fun q ↦ toE2 (q.1, Φ q)) = fun q ↦ (q.1, Φ q) :=
    funext fun q ↦ hleft_inv (q.1, Φ q)
  have hcomp2 : (ofE2 ∘ fun q ↦ toE2 (Φ q, q.1)) = fun q ↦ (Φ q, q.1) :=
    funext fun q ↦ hleft_inv (Φ q, q.1)
  rwa [hcomp1, hcomp2] at hpush

/-- Symmetry of `ouMehlerOp n N F t` against `gaussianSpinMeasure n N F` for bounded continuous
functions (Herbst, Section 3, line 518). -/
theorem integral_mul_ouMehlerOp_symm {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t)
    {f g : GaussianSpinConfig n N → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    {Cf Cg : ℝ} (hf_bd : ∀ x, |f x| ≤ Cf) (hg_bd : ∀ x, |g x| ≤ Cg) :
    ∫ x, f x * ouMehlerOp n N F t g x ∂gaussianSpinMeasure n N F =
      ∫ x, ouMehlerOp n N F t f x * g x ∂gaussianSpinMeasure n N F := by
  let μ := gaussianSpinMeasure n N F
  let ν := stdGaussian (GaussianSpinConfig n N)
  let Φ : GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N :=
    fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) q.1 +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2
  have hprod_int : Integrable (fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦
      f q.1 * g (Φ q)) (μ.prod ν) := by
    refine (integrable_const (max Cf 0 * max Cg 0)).mono' (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hf_bd q.1).trans (le_max_left _ _)) ((hg_bd _).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hprod_int2 : Integrable (fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦
      f (Φ q) * g q.1) (μ.prod ν) := by
    refine (integrable_const (max Cf 0 * max Cg 0)).mono' (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hf_bd _).trans (le_max_left _ _)) ((hg_bd q.1).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have h1 : ∫ x, f x * ouMehlerOp n N F t g x ∂μ =
      ∫ q, f q.1 * g (Φ q) ∂(μ.prod ν) := by
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ouMehlerOp_def, ← integral_const_mul]
  have h2 : ∫ x, ouMehlerOp n N F t f x * g x ∂μ =
      ∫ q, f (Φ q) * g q.1 ∂(μ.prod ν) := by
    rw [integral_prod _ hprod_int2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ouMehlerOp_def, ← integral_mul_const]
  have hmap_eq := congrArg (fun m ↦ ∫ p : GaussianSpinConfig n N × GaussianSpinConfig n N,
      f p.1 * g p.2 ∂m) (map_prod_gaussianSpinMeasure_stdGaussian_ou_symm hF ht)
  dsimp only at hmap_eq
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    at hmap_eq
  rw [h1, h2]
  exact hmap_eq

/-- **Self-adjointness of `ouSemigroupL2` in $L^2(\mu)$** (Herbst, Section 3, line 518):
$\langle f, e^{tA} g \rangle_{L^2(\mu)} = \langle e^{tA} f, g \rangle_{L^2(\mu)}$ for all
$f, g \in L^2(\mu)$ and $t \ge 0$. -/
theorem inner_ouSemigroupL2_symm (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (t : ℝ≥0)
    (f g : Lp ℝ 2 (gaussianSpinMeasure n N F)) :
    ⟪f, ouSemigroupL2 n N hF t g⟫ = ⟪ouSemigroupL2 n N hF t f, g⟫ := by
  let μ := gaussianSpinMeasure n N F
  have hbc : ∀ (u v : GaussianSpinConfig n N → ℝ) (hu_cont : Continuous u) (hv_cont : Continuous v)
      {Cu Cv : ℝ} (hu_bd : ∀ x, |u x| ≤ Cu) (hv_bd : ∀ x, |v x| ≤ Cv)
      (hu_mem : MemLp u 2 μ) (hv_mem : MemLp v 2 μ),
      ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (hv_mem.toLp v)⟫ =
        ⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), hv_mem.toLp v⟫ := by
    intro u v hu_cont hv_cont _ _ hu_bd hv_bd hu_mem hv_mem
    rw [ouSemigroupL2_apply, ouSemigroupL2_apply, L2.inner_def, L2.inner_def]
    have hlhs : (∫ x, ⟪(hu_mem.toLp u : GaussianSpinConfig n N → ℝ) x,
        (ouSemigroupL2Op n N hF t (hv_mem.toLp v) : GaussianSpinConfig n N → ℝ) x⟫ ∂μ) =
        ∫ x, u x * ouMehlerOp n N F (t : ℝ) v x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hu_mem, ouSemigroupL2Op_coeFn n N hF t (hv_mem.toLp v),
        ouMehlerOp_ae_congr hF (t := (t : ℝ)) t.2 (MemLp.coeFn_toLp hv_mem)] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, RCLike.inner_apply, conj_trivial, mul_comm]
    have hrhs : (∫ x, ⟪(ouSemigroupL2Op n N hF t (hu_mem.toLp u) : GaussianSpinConfig n N → ℝ) x,
        (hv_mem.toLp v : GaussianSpinConfig n N → ℝ) x⟫ ∂μ) =
        ∫ x, ouMehlerOp n N F (t : ℝ) u x * v x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ouSemigroupL2Op_coeFn n N hF t (hu_mem.toLp u),
        ouMehlerOp_ae_congr hF (t := (t : ℝ)) t.2 (MemLp.coeFn_toLp hu_mem),
        MemLp.coeFn_toLp hv_mem] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hlhs, hrhs]
    exact integral_mul_ouMehlerOp_symm hF t.2 hu_cont hv_cont hu_bd hv_bd
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  let M : ℝ := ‖f‖ + ‖g‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε' / (4 * M)
  have hδ : 0 < δ := div_pos hε' (by positivity)
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀
    (by have := min_le_right ε 1; dsimp only [ε', M]; linarith [norm_nonneg f, norm_nonneg g])
    (by positivity)
  obtain ⟨u, hu_supp, hu_dist, hu_cont, hu_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨v, hv_supp, hv_dist, hv_cont, hv_mem⟩ :=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨Cu, hCu⟩ := hu_supp.exists_bound_of_continuous hu_cont
  obtain ⟨Cv, hCv⟩ := hv_supp.exists_bound_of_continuous hv_cont
  have hfu : ‖f - hu_mem.toLp u‖ ≤ δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub f _).trans
      ((ae_eq_refl _).sub (MemLp.coeFn_toLp hu_mem)))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu_dist).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hgv : ‖g - hv_mem.toLp v‖ ≤ δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub g _).trans
      ((ae_eq_refl _).sub (MemLp.coeFn_toLp hv_mem)))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv_dist).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hu_norm : ‖hu_mem.toLp u‖ ≤ M := by
    calc ‖hu_mem.toLp u‖ = ‖f - (f - hu_mem.toLp u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f‖ + ‖f - hu_mem.toLp u‖ := norm_sub_le _ _
      _ ≤ M := by dsimp only [M]; linarith [norm_nonneg g]
  have hT : ∀ w, ‖ouSemigroupL2 n N hF t w‖ ≤ ‖w‖ := fun w ↦ by
    rw [ouSemigroupL2_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ouSemigroupL2Op_norm_le_one n N hF t))
  have hdiff : ⟪f, ouSemigroupL2 n N hF t g⟫ - ⟪ouSemigroupL2 n N hF t f, g⟫ =
      (⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t g⟫ +
       ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (g - hv_mem.toLp v)⟫) -
      (⟪ouSemigroupL2 n N hF t (f - hu_mem.toLp u), g⟫ +
       ⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), g - hv_mem.toLp v⟫) := by
    have h1 : ⟪f, ouSemigroupL2 n N hF t g⟫ =
        ⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t g⟫ +
        ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (g - hv_mem.toLp v)⟫ +
        ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (hv_mem.toLp v)⟫ := by
      rw [map_sub, inner_sub_right, add_assoc, sub_add_cancel, ← inner_add_left,
        sub_add_cancel]
    have h2 : ⟪ouSemigroupL2 n N hF t f, g⟫ =
        ⟪ouSemigroupL2 n N hF t (f - hu_mem.toLp u), g⟫ +
        ⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), g - hv_mem.toLp v⟫ +
        ⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), hv_mem.toLp v⟫ := by
      rw [inner_sub_right, add_assoc, sub_add_cancel, map_sub, ← inner_add_left,
        sub_add_cancel]
    rw [h1, h2, hbc u v hu_cont hv_cont (fun x ↦ by simpa using hCu x)
      (fun x ↦ by simpa using hCv x) hu_mem hv_mem]
    ring
  rw [hdiff]
  have e1 : |⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t g⟫| ≤ δ * M := by
    calc |⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t g⟫|
        ≤ ‖f - hu_mem.toLp u‖ * ‖ouSemigroupL2 n N hF t g‖ := abs_real_inner_le_norm _ _
      _ ≤ δ * M := mul_le_mul hfu ((hT g).trans (by dsimp only [M]; linarith [norm_nonneg f]))
          (norm_nonneg _) hδ.le
  have e2 : |⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (g - hv_mem.toLp v)⟫| ≤ M * δ := by
    calc |⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (g - hv_mem.toLp v)⟫|
        ≤ ‖hu_mem.toLp u‖ * ‖ouSemigroupL2 n N hF t (g - hv_mem.toLp v)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ M * δ := mul_le_mul hu_norm ((hT _).trans hgv) (norm_nonneg _) hM.le
  have e3 : |⟪ouSemigroupL2 n N hF t (f - hu_mem.toLp u), g⟫| ≤ δ * M := by
    calc |⟪ouSemigroupL2 n N hF t (f - hu_mem.toLp u), g⟫|
        ≤ ‖ouSemigroupL2 n N hF t (f - hu_mem.toLp u)‖ * ‖g‖ := abs_real_inner_le_norm _ _
      _ ≤ δ * M := mul_le_mul ((hT _).trans hfu)
          (by dsimp only [M]; linarith [norm_nonneg f]) (norm_nonneg _) hδ.le
  have e4 : |⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), g - hv_mem.toLp v⟫| ≤ M * δ := by
    calc |⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), g - hv_mem.toLp v⟫|
        ≤ ‖ouSemigroupL2 n N hF t (hu_mem.toLp u)‖ * ‖g - hv_mem.toLp v‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ M * δ := mul_le_mul ((hT _).trans hu_norm) hgv (norm_nonneg _) hM.le
  calc |(⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t g⟫ +
          ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (g - hv_mem.toLp v)⟫) -
        (⟪ouSemigroupL2 n N hF t (f - hu_mem.toLp u), g⟫ +
          ⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), g - hv_mem.toLp v⟫)|
      ≤ (|⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t g⟫| +
          |⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (g - hv_mem.toLp v)⟫|) +
        (|⟪ouSemigroupL2 n N hF t (f - hu_mem.toLp u), g⟫| +
          |⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), g - hv_mem.toLp v⟫|) := by
          calc _ ≤ |⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t g⟫ +
                    ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t (g - hv_mem.toLp v)⟫| +
                  |⟪ouSemigroupL2 n N hF t (f - hu_mem.toLp u), g⟫ +
                    ⟪ouSemigroupL2 n N hF t (hu_mem.toLp u), g - hv_mem.toLp v⟫| := abs_sub _ _
            _ ≤ _ := add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ (δ * M + M * δ) + (δ * M + M * δ) :=
          add_le_add (add_le_add e1 e2) (add_le_add e3 e4)
    _ = 4 * M * δ := by ring
    _ = ε' := by dsimp only [δ]; field_simp
    _ ≤ ε := min_le_left ε 1

private lemma map_stdGaussian_cfc_sqrt_gaussianSpinCov {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) :
    (stdGaussian (GaussianSpinConfig n N)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))) =
      gaussianSpinMeasure n N F := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))
  have hS : (gaussianSpinCov n N F).PosDef := gaussianSpinCov_posDef hF
  have hB_herm : (CFC.sqrt (gaussianSpinCov n N F)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (gaussianSpinCov n N F))).isHermitian
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), gaussianSpinMeasure_def,
    charFun_multivariateGaussian hS.posSemidef ξ]
  have hinner : ∀ y : GaussianSpinConfig n N,
      Complex.exp ((⟪B y, ξ⟫ : ℝ) * Complex.I) = Complex.exp ((⟪y, B ξ⟫ : ℝ) * Complex.I) := by
    intro y
    rw [inner_toEuclideanCLM_symm_gt hB_herm y ξ]
  dsimp only [B] at hinner
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian (B ξ)]
  congr 1
  have h0 : ⟪ξ, (0 : GaussianSpinConfig n N)⟫ = 0 := inner_zero_right ξ
  rw [h0]
  have hB_normR : ‖B ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ ξ.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact quadForm_symmetric_matrix_eq_gt hS.posSemidef ξ
  have hB_normC : (‖B ξ‖ : ℂ) ^ 2 =
      ((ξ.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ ξ.ofLp) : ℝ) : ℂ) := by
    exact_mod_cast hB_normR
  rw [hB_normC]
  push_cast
  ring

private lemma tendsto_ouDriftMatrix_atTop {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) : Tendsto (ouDriftMatrix n N F) atTop (𝓝 0) := by
  obtain ⟨C, μ, hC, hμ, hbound⟩ := exists_norm_exp_neg_smul_le hF
  have h_entry_le_op : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N), |M i j| ≤ ‖M‖ := by
    intro M i j
    have h1 : |M i j| =
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)).ofLp i‖ := by
      rw [Matrix.toEuclideanCLM_apply, Real.norm_eq_abs]
      change |M i j| = |∑ k, M i k * (EuclideanSpace.single j (1 : ℝ)).ofLp k|
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    calc |M i j|
        = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)).ofLp i‖ := h1
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)‖ :=
          PiLp.norm_apply_le _ _
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
            ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖M‖ := by simp [Matrix.l2_opNorm_def]; rfl
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  simp only [Matrix.zero_apply]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun t : ℝ ↦ C * Real.exp (-μ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmul)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [ouDriftMatrix_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Real.norm_eq_abs]
  split_ifs with hpq
  · rw [mul_one]
    exact (h_entry_le_op _ p.1 q.1).trans (hbound t ht)
  · simp only [mul_zero, abs_zero]
    exact mul_nonneg hC (Real.exp_nonneg _)

/-- Large-time pointwise convergence of `ouMehlerOp n N F t g x` to $\int g\, d\mu$ for
bounded continuous $g$ (Herbst, Section 3, line 518). -/
theorem tendsto_ouMehlerOp_atTop {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {g : GaussianSpinConfig n N → ℝ}
    (hg_cont : Continuous g) {C : ℝ} (hg_bd : ∀ z, |g z| ≤ C)
    (x : GaussianSpinConfig n N) :
    Tendsto (fun t : ℝ ↦ ouMehlerOp n N F t g x) atTop
      (𝓝 (∫ z, g z ∂gaussianSpinMeasure n N F)) := by
  let B0 := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))
  have hlim_eq : ∫ z, g z ∂gaussianSpinMeasure n N F =
      ∫ y, g (B0 y) ∂stdGaussian (GaussianSpinConfig n N) := by
    rw [← map_stdGaussian_cfc_sqrt_gaussianSpinCov hF, integral_map (by fun_prop) (by fun_prop)]
  rw [hlim_eq]
  have hA_lim : Tendsto (ouDriftMatrix n N F) atTop (𝓝 0) := tendsto_ouDriftMatrix_atTop hF.1
  have hC_lim : Tendsto (ouCovDiff n N F) atTop (𝓝 (gaussianSpinCov n N F)) := by
    have heq : ouCovDiff n N F = fun t ↦
        gaussianSpinCov n N F -
          ouDriftMatrix n N F t * gaussianSpinCov n N F * ouDriftMatrix n N F t :=
      funext fun t ↦ ouCovDiff_def n N F t
    rw [heq]
    simpa using (tendsto_const_nhds (x := gaussianSpinCov n N F)).sub
      ((hA_lim.mul tendsto_const_nhds).mul hA_lim)
  have hB_lim : Tendsto (fun t : ℝ ↦ CFC.sqrt (ouCovDiff n N F t)) atTop
      (𝓝 (CFC.sqrt (gaussianSpinCov n N F))) := by
    have hcont : ContinuousWithinAt CFC.sqrt
        {A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ | 0 ≤ A} (gaussianSpinCov n N F) :=
      CFC.continuousOn_sqrt _ (gaussianSpinCov_posDef hF).posSemidef.nonneg
    refine hcont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hC_lim ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (ouCovDiff_posSemidef hF.1 ht).nonneg
  have hcont_eval : ∀ z : GaussianSpinConfig n N,
      Continuous (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) M z) := fun z ↦ by
    have heq : (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) M z) =
        WithLp.toLp 2 ∘ fun M p ↦ ∑ q, M p q * z.ofLp q := by
      ext M p; rw [Matrix.toEuclideanCLM_apply]; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ)).comp (by fun_prop)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
    (Eventually.of_forall fun t ↦ (hg_cont.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact (hg_bd _).trans (le_max_left _ _))
    (integrable_const (max C 0))
    (ae_of_all _ fun y ↦ ?_)
  have hpt : Tendsto (fun t : ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) x +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y) atTop
      (𝓝 (B0 y)) := by
    have h1 : Tendsto (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) x)
        atTop (𝓝 0) := by
      have h1' := ((hcont_eval x).continuousAt.tendsto).comp hA_lim
      change Tendsto (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) x)
        atTop (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) 0 x)) at h1'
      simpa using h1'
    have h2 : Tendsto (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y)
        atTop (𝓝 (B0 y)) :=
      ((hcont_eval y).continuousAt.tendsto).comp hB_lim
    simpa using h1.add h2
  exact (hg_cont.continuousAt.tendsto).comp hpt

/-- **Large-time ergodicity of `ouSemigroupL2`** (Herbst, Section 3, line 518):
$\lim_{t \to \infty} \langle f, e^{tA} g \rangle_{L^2(\mu)} =
(\int f\, d\mu)(\int g\, d\mu)$ for all $f, g \in L^2(\mu)$. -/
theorem tendsto_inner_ouSemigroupL2_atTop (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (f g : Lp ℝ 2 (gaussianSpinMeasure n N F)) :
    Tendsto (fun t : ℝ ↦ ⟪f, ouSemigroupL2 n N hF t.toNNReal g⟫) atTop
      (𝓝 ((∫ x, f x ∂gaussianSpinMeasure n N F) * (∫ x, g x ∂gaussianSpinMeasure n N F))) := by
  let μ := gaussianSpinMeasure n N F
  have hbc : ∀ (u v : GaussianSpinConfig n N → ℝ) (hu_cont : Continuous u) (hv_cont : Continuous v)
      {Cu Cv : ℝ} (hu_bd : ∀ x, |u x| ≤ Cu) (hv_bd : ∀ x, |v x| ≤ Cv)
      (hu_mem : MemLp u 2 μ) (hv_mem : MemLp v 2 μ),
      Tendsto (fun t : ℝ ↦
        ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫) atTop
        (𝓝 ((∫ x, u x ∂μ) * (∫ x, v x ∂μ))) := by
    intro u v hu_cont hv_cont Cu Cv hu_bd hv_bd hu_mem hv_mem
    have hprod_eq : (∫ x, u x ∂μ) * (∫ z, v z ∂μ) =
        ∫ x, u x * (∫ z, v z ∂μ) ∂μ := (integral_mul_const _ _).symm
    rw [hprod_eq]
    have heq : ∀ᶠ t : ℝ in atTop,
        ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫ =
          ∫ x, u x * ouMehlerOp n N F t v x ∂μ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [ouSemigroupL2_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hu_mem,
        ouSemigroupL2Op_coeFn n N hF t.toNNReal (hv_mem.toLp v),
        ouMehlerOp_ae_congr hF (t := (t.toNNReal : ℝ)) t.toNNReal.2 (MemLp.coeFn_toLp hv_mem)]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, Real.coe_toNNReal t ht, RCLike.inner_apply, conj_trivial, mul_comm]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max Cu 0 * max Cv 0)
      (Eventually.of_forall fun t ↦ by
        have hcont_t : Continuous (ouMehlerOp n N F t v) := by
          rw [funext (ouMehlerOp_def n N F t v)]
          refine continuous_of_dominated (fun _ ↦ (hv_cont.comp (by fun_prop)).aestronglyMeasurable)
            (fun _ ↦ ae_of_all _ fun _ ↦ (hv_bd _).trans (le_max_left _ _))
            (integrable_const (max Cv 0)) (ae_of_all _ fun _ ↦ hv_cont.comp (by fun_prop))
        exact (hu_cont.mul hcont_t).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hMv : |ouMehlerOp n N F t v x| ≤ max Cv 0 := by
          rw [ouMehlerOp_def, ← Real.norm_eq_abs]
          calc ‖∫ y, v _ ∂stdGaussian (GaussianSpinConfig n N)‖
              ≤ max Cv 0 * (stdGaussian (GaussianSpinConfig n N)).real univ :=
                norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦
                  (hv_bd _).trans (le_max_left _ _))
            _ = max Cv 0 := by simp
        exact mul_le_mul ((hu_bd x).trans (le_max_left _ _)) hMv (abs_nonneg _) (le_max_right _ _))
      (integrable_const (max Cu 0 * max Cv 0))
      (ae_of_all _ fun x ↦
        tendsto_const_nhds.mul (tendsto_ouMehlerOp_atTop hF hv_cont hv_bd x))).congr'
      (heq.mono fun _ h ↦ h.symm)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  let L : ℝ := (∫ x, f x ∂μ) * (∫ x, g x ∂μ)
  let M : ℝ := ‖f‖ + ‖g‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε' / (6 * M)
  have hδ : 0 < δ := div_pos hε' (by positivity)
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀
    (by have := min_le_right ε 1; dsimp only [ε', M]; linarith [norm_nonneg f, norm_nonneg g])
    (by positivity)
  obtain ⟨u, hu_supp, hu_dist, hu_cont, hu_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨v, hv_supp, hv_dist, hv_cont, hv_mem⟩ :=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨Cu, hCu⟩ := hu_supp.exists_bound_of_continuous hu_cont
  obtain ⟨Cv, hCv⟩ := hv_supp.exists_bound_of_continuous hv_cont
  have hfu : ‖f - hu_mem.toLp u‖ ≤ δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub f _).trans
      ((ae_eq_refl _).sub (MemLp.coeFn_toLp hu_mem)))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu_dist).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hgv : ‖g - hv_mem.toLp v‖ ≤ δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub g _).trans
      ((ae_eq_refl _).sub (MemLp.coeFn_toLp hv_mem)))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv_dist).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hu_norm : ‖hu_mem.toLp u‖ ≤ M := by
    calc ‖hu_mem.toLp u‖ = ‖f - (f - hu_mem.toLp u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f‖ + ‖f - hu_mem.toLp u‖ := norm_sub_le _ _
      _ ≤ M := by dsimp only [M]; linarith [norm_nonneg g]
  have hint_norm : ∀ w : Lp ℝ 2 μ, |∫ x, w x ∂μ| ≤ ‖w‖ := fun w ↦ by
    have h1_mem : MemLp (fun _ : GaussianSpinConfig n N ↦ (1 : ℝ)) 2
        (gaussianSpinMeasure n N F) := memLp_const (1 : ℝ)
    have h1 : ⟪h1_mem.toLp (fun _ ↦ (1 : ℝ)), w⟫ = ∫ x, w x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp h1_mem] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
    have h1_norm : ‖h1_mem.toLp (fun _ ↦ (1 : ℝ))‖ ≤ 1 := by
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp h1_mem),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          h1_mem.aestronglyMeasurable]
      simp
    rw [← h1]
    calc |⟪h1_mem.toLp (fun _ ↦ (1 : ℝ)), w⟫|
        ≤ ‖h1_mem.toLp (fun _ ↦ (1 : ℝ))‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right h1_norm (norm_nonneg _)
      _ = ‖w‖ := one_mul _
  have hint_u : ∫ x, (hu_mem.toLp u : GaussianSpinConfig n N → ℝ) x ∂μ = ∫ x, u x ∂μ :=
    integral_congr_ae (MemLp.coeFn_toLp hu_mem)
  have hint_v : ∫ x, (hv_mem.toLp v : GaussianSpinConfig n N → ℝ) x ∂μ = ∫ x, v x ∂μ :=
    integral_congr_ae (MemLp.coeFn_toLp hv_mem)
  have hint_fu : |(∫ x, f x ∂μ) - (∫ x, u x ∂μ)| ≤ δ := by
    rw [← hint_u, ← integral_sub ((Lp.memLp f).integrable one_le_two)
      ((Lp.memLp (hu_mem.toLp u)).integrable one_le_two)]
    have hae : (fun x ↦ (f : GaussianSpinConfig n N → ℝ) x -
        (hu_mem.toLp u : GaussianSpinConfig n N → ℝ) x) =ᵐ[μ]
        (⇑(f - hu_mem.toLp u)) := (Lp.coeFn_sub f (hu_mem.toLp u)).symm
    rw [integral_congr_ae hae]
    exact (hint_norm _).trans hfu
  have hint_gv : |(∫ x, g x ∂μ) - (∫ x, v x ∂μ)| ≤ δ := by
    rw [← hint_v, ← integral_sub ((Lp.memLp g).integrable one_le_two)
      ((Lp.memLp (hv_mem.toLp v)).integrable one_le_two)]
    have hae : (fun x ↦ (g : GaussianSpinConfig n N → ℝ) x -
        (hv_mem.toLp v : GaussianSpinConfig n N → ℝ) x) =ᵐ[μ]
        (⇑(g - hv_mem.toLp v)) := (Lp.coeFn_sub g (hv_mem.toLp v)).symm
    rw [integral_congr_ae hae]
    exact (hint_norm _).trans hgv
  have hL_diff : |L - (∫ x, u x ∂μ) * (∫ x, v x ∂μ)| ≤ 2 * M * δ := by
    have hsplit : L - (∫ x, u x ∂μ) * (∫ x, v x ∂μ) =
        ((∫ x, f x ∂μ) - (∫ x, u x ∂μ)) * (∫ x, g x ∂μ) +
        (∫ x, u x ∂μ) * ((∫ x, g x ∂μ) - (∫ x, v x ∂μ)) := by dsimp only [L]; ring
    rw [hsplit]
    have hgu_bd : |∫ x, g x ∂μ| ≤ M :=
      (hint_norm g).trans (by dsimp only [M]; linarith [norm_nonneg f])
    have hu_bd : |∫ x, u x ∂μ| ≤ M := by rw [← hint_u]; exact (hint_norm _).trans hu_norm
    calc |((∫ x, f x ∂μ) - (∫ x, u x ∂μ)) * (∫ x, g x ∂μ) +
            (∫ x, u x ∂μ) * ((∫ x, g x ∂μ) - (∫ x, v x ∂μ))|
        ≤ |((∫ x, f x ∂μ) - (∫ x, u x ∂μ)) * (∫ x, g x ∂μ)| +
            |(∫ x, u x ∂μ) * ((∫ x, g x ∂μ) - (∫ x, v x ∂μ))| := abs_add_le _ _
      _ ≤ δ * M + M * δ := add_le_add
          (by rw [abs_mul]; exact mul_le_mul hint_fu hgu_bd (abs_nonneg _) hδ.le)
          (by rw [abs_mul]; exact mul_le_mul hu_bd hint_gv (abs_nonneg _) hM.le)
      _ = 2 * M * δ := by ring
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp
    (hbc u v hu_cont hv_cont (fun x ↦ by simpa using hCu x) (fun x ↦ by simpa using hCv x)
      hu_mem hv_mem) (ε' / 3) (by positivity)
  refine ⟨N0, fun t ht ↦ ?_⟩
  have hT : ∀ w, ‖ouSemigroupL2 n N hF t.toNNReal w‖ ≤ ‖w‖ := fun w ↦ by
    rw [ouSemigroupL2_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ouSemigroupL2Op_norm_le_one n N hF t.toNNReal))
  have hterm : |⟪f, ouSemigroupL2 n N hF t.toNNReal g⟫ -
      ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫| ≤ 2 * M * δ := by
    have hsp : ⟪f, ouSemigroupL2 n N hF t.toNNReal g⟫ -
        ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫ =
        ⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal g⟫ +
        ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (g - hv_mem.toLp v)⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, sub_add_sub_cancel]
    rw [hsp]
    calc |⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal g⟫ +
            ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (g - hv_mem.toLp v)⟫|
        ≤ |⟪f - hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal g⟫| +
            |⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (g - hv_mem.toLp v)⟫| := abs_add_le _ _
      _ ≤ ‖f - hu_mem.toLp u‖ * ‖ouSemigroupL2 n N hF t.toNNReal g‖ +
            ‖hu_mem.toLp u‖ * ‖ouSemigroupL2 n N hF t.toNNReal (g - hv_mem.toLp v)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ δ * M + M * δ := add_le_add
          (mul_le_mul hfu ((hT g).trans (by dsimp only [M]; linarith [norm_nonneg f]))
            (norm_nonneg _) hδ.le)
          (mul_le_mul hu_norm ((hT _).trans hgv) (norm_nonneg _) hM.le)
      _ = 2 * M * δ := by ring
  rw [Real.dist_eq]
  have hmid := hN0 t ht
  rw [Real.dist_eq] at hmid
  have h4M : 4 * M * δ ≤ 2 * ε' / 3 := by
    dsimp only [δ]
    have hne : M ≠ 0 := hM.ne'
    calc 4 * M * (ε' / (6 * M)) = 2 * ε' / 3 := by field_simp; ring
      _ ≤ 2 * ε' / 3 := le_rfl
  calc |⟪f, ouSemigroupL2 n N hF t.toNNReal g⟫ - L|
      ≤ |⟪f, ouSemigroupL2 n N hF t.toNNReal g⟫ -
            ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫| +
          |⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫ - L| :=
        abs_sub_le _ _ _
    _ ≤ |⟪f, ouSemigroupL2 n N hF t.toNNReal g⟫ -
            ⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫| +
          (|⟪hu_mem.toLp u, ouSemigroupL2 n N hF t.toNNReal (hv_mem.toLp v)⟫ -
              (∫ x, u x ∂μ) * (∫ x, v x ∂μ)| +
           |(∫ x, u x ∂μ) * (∫ x, v x ∂μ) - L|) := by
        gcongr
        exact abs_sub_le _ _ _
    _ < 2 * M * δ + (ε' / 3 + 2 * M * δ) := by
          rw [abs_sub_comm ((∫ x, u x ∂μ) * (∫ x, v x ∂μ)) L]
          linarith [hterm, hmid, hL_diff]
    _ = 4 * M * δ + ε' / 3 := by ring
    _ ≤ 2 * ε' / 3 + ε' / 3 := by gcongr
    _ = ε' := by ring
    _ ≤ ε := min_le_left ε 1

end L2SelfAdjointAndErgodic

end Papers.arxiv_2209_11850
end
