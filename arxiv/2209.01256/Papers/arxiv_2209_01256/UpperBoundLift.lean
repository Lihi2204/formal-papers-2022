module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.GaussianHeatExtrema
public import Papers.arxiv_2209_01256.WassersteinPDE

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Linear Lifting of Smooth PDE Supersolutions

Formalization of Section 4 (Eq. `\label{eq:simplepde}`, Lemma 4.1 `\label{lem:simplesuper}`, and
Remark 4.1) of Bayraktar, Ekren, and Zhang, *A PDE approach for regret bounds under partial
monitoring* (`arXiv:2209.01256v1`, `arXiv:2209.01256`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.IsSimplePDESupersolution`,
  `Papers.arxiv_2209_01256.linearLiftFunctional`,
  `Papers.arxiv_2209_01256.simple_supersolution_linear_lift`: linear lifting of smooth
  Euclidean supersolutions to smooth supersolutions of the Wasserstein
  PDE via $\Phi(t, m) = \int \phi(t, x)\,dm(x)$ (Lemma 4.1).
- `Papers.arxiv_2209_01256.remark_nonlinear_pde_non_lift`: concrete smooth non-lifting
  counterexample for arbitrary $2 \le K$ with global smoothness, quadratic-growth bounds, and
  `IsWassersteinC2` regularity on all of $\mathcal{P}_2(\mathbb{R}^K)$ (Remark 4.1).

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  - Sec. 4, Eq. `\label{eq:simplepde}` & Lemma 4.1 `\label{lem:simplesuper}` (L596–625):
    `IsSimplePDESupersolution`, `linearLiftFunctional`, `simple_supersolution_linear_lift`.
  - Sec. 4, Remark 4.1 (L627–634): `remark_nonlinear_pde_non_lift`.

## Formalization notes

See `Papers/arxiv_2209_01256/README.md` (`## Formalization Notes`, item 2) and `Errata.lean`
(`erratum_upperbound_nonneg_grad_counterexample`) for the coordinatewise nonnegativity
$\partial_{x^i}\phi \ge 0$ required so $\beta^*_n(m) = \partial_x \phi(t_n, [\widetilde{m}])$
lies in the probability simplex $\mathcal{P}([K])$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set intervalIntegral
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators ContDiff

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev P₂ (K : ℕ) : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))
private abbrev Mat (K : ℕ) : Type := Matrix (Fin K) (Fin K) ℝ

/-! ### Section 1: Linear Lifting of Smooth Supersolutions (Lemma 4.1 & Remark 4.1) -/

section SupersolutionLift

/-- Smooth Euclidean supersolution condition (`\label{eq:simplepde}`, supplemented with
$\partial_{x^i}\phi \ge 0$ so the induced gradient policy lies in $\mathcal{P}([K])$). -/
def IsSimplePDESupersolution {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ContDiff ℝ 2 (φ t)) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
    DifferentiableAt ℝ (fun τ ↦ φ τ x) t) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
    deriv (fun τ ↦ φ τ x) t +
      (1 / 2 : ℝ) * ⨆ p : Fin K × AdvDist K,
        Matrix.trace (hessianMatrix φ t x * stepSecondMoment p.1 p.2) ≤ 0) ∧
  (∀ x : EuclideanSpace ℝ (Fin K), maxCoord x ≤ φ 1 x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (c : ℝ),
    φ t (x + c • onesVec K) = φ t x + c) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (i : Fin K),
    0 ≤ spatialGrad φ t x i)

/-- Unfolding formula for `IsSimplePDESupersolution`. -/
lemma isSimplePDESupersolution_def {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) :
    IsSimplePDESupersolution φ =
      ((∀ t ∈ Set.Ico (0 : ℝ) 1, ContDiff ℝ 2 (φ t)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
        DifferentiableAt ℝ (fun τ ↦ φ τ x) t) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
        deriv (fun τ ↦ φ τ x) t +
          (1 / 2 : ℝ) * ⨆ p : Fin K × AdvDist K,
            Matrix.trace (hessianMatrix φ t x * stepSecondMoment p.1 p.2) ≤ 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin K), maxCoord x ≤ φ 1 x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (c : ℝ),
        φ t (x + c • onesVec K) = φ t x + c) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (i : Fin K),
        0 ≤ spatialGrad φ t x i)) := rfl

/-- Linear lift $\Phi(t, m) := \int \phi(t, x) \, m(dx)$ on
$[0, 1] \times \mathcal{P}_2(\mathbb{R}^K)$ in Lemma 4.1. -/
def linearLiftFunctional {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (t : ℝ) (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) : ℝ :=
  ∫ x, φ t x ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    Measure (EuclideanSpace ℝ (Fin K)))

/-- Unfolding formula for `linearLiftFunctional`. -/
lemma linearLiftFunctional_def {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (t : ℝ) (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) :
    linearLiftFunctional φ t m =
      ∫ x, φ t x ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
        Measure (EuclideanSpace ℝ (Fin K))) := rfl

private lemma abs_trace_mul_stepSecondMoment_le {K : ℕ} (H : Mat K) (i : Fin K) (a : AdvDist K) :
    |Matrix.trace (H * stepSecondMoment i a)| ≤
      (K : ℝ) ^ 2 * ∑ p : Fin K, ∑ q : Fin K, |H p q| := by
  rw [trace_mul_stepSecondMoment]
  calc |∑ j : Finset (Fin K), a.1 j * (if i ∈ j then
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            (H.mulVec (subsetVec K (Finset.univ \ j)).ofLp)
        else dotProduct (subsetVec K j).ofLp (H.mulVec (subsetVec K j).ofLp))|
      ≤ ∑ j : Finset (Fin K), a.1 j *
          ((K : ℝ) ^ 2 * ∑ p : Fin K, ∑ q : Fin K, |H p q|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (a.2.1 j)]
        refine mul_le_mul_of_nonneg_left ?_ (a.2.1 j)
        have hquad : ∀ v : E K, (∀ k, |v k| ≤ 1) →
            |dotProduct v.ofLp (H.mulVec v.ofLp)| ≤
              (K : ℝ) ^ 2 * ∑ p : Fin K, ∑ q : Fin K, |H p q| := fun v hv ↦ by
          simp only [dotProduct, Matrix.mulVec]
          have h1 : |∑ p : Fin K, v p * ∑ q : Fin K, H p q * v q| ≤
              ∑ p : Fin K, ∑ q : Fin K, |H p q| := by
            simp_rw [Finset.mul_sum]
            refine ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
              (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_)
            rw [abs_mul, abs_mul]
            calc |v p| * (|H p q| * |v q|) ≤ 1 * (|H p q| * 1) :=
                  mul_le_mul (hv p)
                    (mul_le_mul_of_nonneg_left (hv q) (abs_nonneg _))
                    (by positivity) zero_le_one
              _ = |H p q| := by ring
          have hnn : 0 ≤ ∑ p : Fin K, ∑ q : Fin K, |H p q| :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
              have h1' : (1 : ℝ) ≤ K := by exact_mod_cast hK
              nlinarith
            exact h1.trans (le_mul_of_one_le_left hnn hK1)
        split_ifs
        · exact hquad _ fun k ↦ by simp only [subsetVec_apply]; split_ifs <;> norm_num
        · exact hquad _ fun k ↦ by simp only [subsetVec_apply]; split_ifs <;> norm_num
    _ = (K : ℝ) ^ 2 * ∑ p : Fin K, ∑ q : Fin K, |H p q| := by
        rw [← Finset.sum_mul, a.2.2, one_mul]

/-- Boundedness of `(i, a) ↦ Tr(H M(i, a))` on `Fin K × AdvDist K`. -/
lemma bddAbove_trace_stepSecondMoment {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ) :
    BddAbove (Set.range fun p : Fin K × AdvDist K ↦
      Matrix.trace (H * stepSecondMoment p.1 p.2)) :=
  ⟨(K : ℝ) ^ 2 * ∑ p : Fin K, ∑ q : Fin K, |H p q|, by
    rintro _ ⟨p, rfl⟩; exact (le_abs_self _).trans (abs_trace_mul_stepSecondMoment_le H p.1 p.2)⟩

private lemma integrable_of_quad_growth {K : ℕ} (m : P₂ K) {f : E K → ℝ}
    (hf_meas : AEStronglyMeasurable f ((m : Prob K) : Meas K)) {C : ℝ}
    (hbd : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable f ((m : Prob K) : Meas K) := by
  have hmem : MemLp (id : E K → E K) 2 ((m : Prob K) : Meas K) := m.hasFiniteMoment.memLp_id
  have hsq : Integrable (fun x : E K ↦ ‖x‖ ^ 2) ((m : Prob K) : Meas K) := by
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine ((integrable_const (1 : ℝ)).add hsq |>.const_mul C).mono' hf_meas
    (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hbd x

private lemma integral_finsetSum_eq {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expectation commutes with `Matrix.trace (expectMatrix H m * stepSecondMoment i a)`. -/
lemma trace_expectMatrix_mul_stepSecondMoment {K : ℕ}
    {H : EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hH_int : ∀ p q, Integrable (fun x ↦ H x p q)
      (m : Measure (EuclideanSpace ℝ (Fin K))))
    (i : Fin K) (a : AdvDist K) :
    Matrix.trace (expectMatrix H m * stepSecondMoment i a) =
      ∫ x, Matrix.trace (H x * stepSecondMoment i a)
        ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, expectMatrix_apply]
  have hterm_int : ∀ p q : Fin K,
      Integrable (fun x ↦ H x p q * stepSecondMoment i a q p) (m : Meas K) :=
    fun p q ↦ (hH_int p q).mul_const _
  calc ∑ p : Fin K, ∑ q : Fin K, (∫ x, H x p q ∂(m : Meas K)) * stepSecondMoment i a q p
      = ∑ p : Fin K, ∑ q : Fin K, ∫ x, H x p q * stepSecondMoment i a q p ∂(m : Meas K) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← MeasureTheory.integral_mul_const]
    _ = ∑ p : Fin K, ∫ x, (∑ q : Fin K, H x p q * stepSecondMoment i a q p) ∂(m : Meas K) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← integral_finsetSum_eq Finset.univ (fun q x ↦ H x p q * stepSecondMoment i a q p)
            fun q _ ↦ hterm_int p q]
    _ = ∫ x, (∑ p : Fin K, ∑ q : Fin K, H x p q * stepSecondMoment i a q p) ∂(m : Meas K) := by
          rw [← integral_finsetSum_eq Finset.univ
            (fun p x ↦ ∑ q : Fin K, H x p q * stepSecondMoment i a q p)
            fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦ hterm_int p q]

/-- Lemma 4.1: if $\phi$ is a smooth supersolution of
`\label{eq:simplepde}` with quadratic growth bounds, then $\Phi(t, m) = \int \phi(t, x)\,dm(x)$
is Wasserstein $C^2$ with derivatives `(4.2)` and satisfies both
Wasserstein supersolution inequalities (`\label{eq:originalPDEu}` and `\label{eq:originalPDE}`). -/
theorem simple_supersolution_linear_lift {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} (hsup : IsSimplePDESupersolution φ)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ x, |φ t x| + ‖spatialGrad φ t x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (hhess_growth : ∀ x p q, |hessianMatrix φ t x p q| ≤ C * (1 + ‖x‖ ^ 2))
    (hdt_meas : ∀ m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)),
      AEStronglyMeasurable (fun x ↦ deriv (fun τ ↦ φ τ x) t)
        ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K))))
    (hdt_growth : ∀ x, |deriv (fun τ ↦ φ τ x) t| ≤ C * (1 + ‖x‖ ^ 2)) :
    IsWassersteinC2 (linearLiftFunctional φ t)
      (fun _ x ↦ φ t x) (fun _ x ↦ spatialGrad φ t x) (fun _ _ _ _ ↦ 0)
      (fun _ x ↦ hessianMatrix φ t x) (fun _ _ _ ↦ 0) ∧
    ∀ m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)),
      (∫ x, deriv (fun τ ↦ φ τ x) t
          ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) +
        pdeUpperOperator 0 (expectMatrix (hessianMatrix φ t)
          (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) ≤ 0 ∧
      (∫ x, deriv (fun τ ↦ φ τ x) t
          ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) +
        pdeOperator (expectVec (spatialGrad φ t)
          (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))))
          0 (expectMatrix (hessianMatrix φ t)
            (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) ≤ 0 := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have hcd2 : ContDiff ℝ 2 (φ t) := hsup.1 t ht
  have h1 : Differentiable ℝ (φ t) := (hcd2.of_le one_le_two).differentiable one_ne_zero
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ (φ t)) :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hhess_cont : Continuous (hessianMatrix φ t) := by
    refine continuous_matrix fun p q ↦ ?_
    simp only [hessianMatrix_apply]
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec K q)).comp
      (ContinuousLinearMap.apply ℝ (E K →L[ℝ] ℝ) (basisVec K p))).continuous.comp
      ((hcd2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
  have hφ_grad : ∀ x : E K, HasFDerivAt (φ t) (innerSL ℝ (spatialGrad φ t x)) x := fun x ↦ by
    have heq : innerSL ℝ (spatialGrad φ t x) = fderiv ℝ (φ t) x := by
      ext v
      simp only [innerSL_apply_apply, inner_spatialGrad_eq_fderiv]
    rw [heq]
    exact (h1 x).hasFDerivAt
  let eL : (Fin K → ℝ) ≃L[ℝ] E K :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm
  have hgrad_hess : ∀ x : E K, HasFDerivAt (spatialGrad φ t)
      (Matrix.toEuclideanLin (hessianMatrix φ t x)).toContinuousLinearMap x := fun x ↦ by
    have hcoord : HasFDerivAt (fun z : E K ↦ fun p : Fin K ↦ fderiv ℝ (φ t) z (basisVec K p))
        (ContinuousLinearMap.pi fun p : Fin K ↦
          (ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).comp
            (fderiv ℝ (fderiv ℝ (φ t)) x)) x :=
      hasFDerivAt_pi.mpr fun p ↦
        (ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).hasFDerivAt.comp x
          (hfderiv_diff x).hasFDerivAt
    refine (eL.toContinuousLinearMap.hasFDerivAt.comp x hcoord).congr_fderiv ?_
    ext w i
    simp only [eL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessianMatrix_apply]
    have hw_eq : w = ∑ q : Fin K, w q • basisVec K q := by
      ext k
      simp [WithLp.ofLp_sum]
    rw [hw_eq, map_sum (fderiv ℝ (fderiv ℝ (φ t)) x), sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsymm : IsSymmSndFDerivAt ℝ (φ t) x :=
      hcd2.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    rw [map_smul, smul_apply, smul_eq_mul, hsymm.eq (basisVec K q) (basisVec K i)]
    simp [basisVec_apply, mul_comm]
  have hgrad_cont : Continuous (spatialGrad φ t) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hgrad_hess x).continuousAt
  refine ⟨isWassersteinC2_integral hφ_grad hgrad_hess hhess_cont hC hgrowth hhess_growth,
    fun m ↦ ?_⟩
  let μ : Meas K := ((m : Prob K) : Meas K)
  have : IsProbabilityMeasure μ := (m : Prob K).prop
  have hdt_int : Integrable (fun x ↦ deriv (fun τ ↦ φ τ x) t) μ :=
    integrable_of_quad_growth m (hdt_meas m) hdt_growth
  have hH_int : ∀ p q : Fin K, Integrable (fun x ↦ hessianMatrix φ t x p q) μ := fun p q ↦
    integrable_of_quad_growth m
      ((continuous_apply_apply p q).comp hhess_cont).aestronglyMeasurable
      fun x ↦ hhess_growth x p q
  have hgrad_int : ∀ i : Fin K, Integrable (fun x ↦ spatialGrad φ t x i) μ := fun i ↦ by
    have hmeas_i : AEStronglyMeasurable (fun x ↦ spatialGrad φ t x i) μ :=
      ((EuclideanSpace.proj i).continuous.comp hgrad_cont).aestronglyMeasurable
    exact integrable_of_quad_growth m hmeas_i fun x ↦ by
      have hi : |spatialGrad φ t x i| ≤ ‖spatialGrad φ t x‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (spatialGrad φ t x) i)
      exact hi.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hgrowth x))
  have hupper_le : (∫ x, deriv (fun τ ↦ φ τ x) t ∂μ) +
      pdeUpperOperator 0 (expectMatrix (hessianMatrix φ t) (m : Prob K)) ≤ 0 := by
    rw [pdeUpperOperator_def, ← sub_nonpos, sub_zero]
    have hci : (⨆ p : Fin K × AdvDist K,
        pdeGeneratorAt (0 : Mat K) (expectMatrix (hessianMatrix φ t) (m : Prob K)) p.2 p.1) ≤
        -(∫ x, deriv (fun τ ↦ φ τ x) t ∂μ) := by
      refine ciSup_le fun ⟨i, a⟩ ↦ ?_
      rw [pdeGeneratorAt_def]
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero, zero_add]
      rw [trace_expectMatrix_mul_stepSecondMoment hH_int i a, ← MeasureTheory.integral_const_mul,
        le_neg_iff_add_nonpos_left, ← integral_add hdt_int]
      · calc ∫ x, (deriv (fun τ ↦ φ τ x) t +
              (1 / 2 : ℝ) * Matrix.trace (hessianMatrix φ t x * stepSecondMoment i a)) ∂μ
            ≤ ∫ _x : E K, (0 : ℝ) ∂μ := by
              refine integral_mono (hdt_int.add ?_) (integrable_const 0) fun x ↦ ?_
              · refine Integrable.const_mul ?_ _
                simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
                exact integrable_finsetSum Finset.univ fun p _ ↦
                  integrable_finsetSum Finset.univ fun q _ ↦ (hH_int p q).mul_const _
              · have hle_sup : Matrix.trace (hessianMatrix φ t x * stepSecondMoment i a) ≤
                    ⨆ p : Fin K × AdvDist K,
                      Matrix.trace (hessianMatrix φ t x * stepSecondMoment p.1 p.2) :=
                  le_ciSup (bddAbove_trace_stepSecondMoment (hessianMatrix φ t x)) (i, a)
                linarith [hsup.2.2.1 t ht x]
          _ = 0 := by simp
      · refine Integrable.const_mul ?_ _
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact integrable_finsetSum Finset.univ fun p _ ↦
          integrable_finsetSum Finset.univ fun q _ ↦ (hH_int p q).mul_const _
    linarith
  have hg_nonneg : ∀ i : Fin K, 0 ≤ expectVec (spatialGrad φ t) (m : Prob K) i := fun i ↦ by
    rw [expectVec_apply]
    exact integral_nonneg fun x ↦ hsup.2.2.2.2.2 t ht x i
  have hg_sum : ∑ i : Fin K, expectVec (spatialGrad φ t) (m : Prob K) i = 1 := by
    simp_rw [expectVec_apply]
    rw [← integral_finsetSum_eq Finset.univ _ fun i _ ↦ hgrad_int i]
    have h1_x : ∀ x : E K, ∑ i : Fin K, spatialGrad φ t x i = 1 := fun x ↦
      sum_spatialGrad_eq_one_of_shift (h1 x) (hsup.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩ x)
    simp_rw [h1_x, MeasureTheory.integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact ⟨hupper_le,
    (add_le_add_right (pdeOperator_le_pdeUpperOperator hK hg_nonneg hg_sum _ _) _).trans hupper_le⟩

private lemma isWassersteinC2_linearLift_of_contDiff2 {K : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {t : ℝ} (hcd2 : ContDiff ℝ 2 (φ t))
    {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ x, |φ t x| + ‖spatialGrad φ t x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (hhess_growth : ∀ x p q, |hessianMatrix φ t x p q| ≤ C * (1 + ‖x‖ ^ 2)) :
    IsWassersteinC2 (linearLiftFunctional φ t)
      (fun _ x ↦ φ t x) (fun _ x ↦ spatialGrad φ t x) (fun _ _ _ _ ↦ 0)
      (fun _ x ↦ hessianMatrix φ t x) (fun _ _ _ ↦ 0) := by
  have h1 : Differentiable ℝ (φ t) := (hcd2.of_le one_le_two).differentiable one_ne_zero
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ (φ t)) :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hhess_cont : Continuous (hessianMatrix φ t) := by
    refine continuous_matrix fun p q ↦ ?_
    simp only [hessianMatrix_apply]
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec K q)).comp
      (ContinuousLinearMap.apply ℝ (E K →L[ℝ] ℝ) (basisVec K p))).continuous.comp
      ((hcd2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
  have hφ_grad : ∀ x : E K, HasFDerivAt (φ t) (innerSL ℝ (spatialGrad φ t x)) x := fun x ↦ by
    have heq : innerSL ℝ (spatialGrad φ t x) = fderiv ℝ (φ t) x := by
      ext v
      simp only [innerSL_apply_apply, inner_spatialGrad_eq_fderiv]
    rw [heq]
    exact (h1 x).hasFDerivAt
  let eL : (Fin K → ℝ) ≃L[ℝ] E K :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm
  have hgrad_hess : ∀ x : E K, HasFDerivAt (spatialGrad φ t)
      (Matrix.toEuclideanLin (hessianMatrix φ t x)).toContinuousLinearMap x := fun x ↦ by
    have hcoord : HasFDerivAt (fun z : E K ↦ fun p : Fin K ↦ fderiv ℝ (φ t) z (basisVec K p))
        (ContinuousLinearMap.pi fun p : Fin K ↦
          (ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).comp
            (fderiv ℝ (fderiv ℝ (φ t)) x)) x :=
      hasFDerivAt_pi.mpr fun p ↦
        (ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).hasFDerivAt.comp x
          (hfderiv_diff x).hasFDerivAt
    refine (eL.toContinuousLinearMap.hasFDerivAt.comp x hcoord).congr_fderiv ?_
    ext w i
    simp only [eL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessianMatrix_apply]
    have hw_eq : w = ∑ q : Fin K, w q • basisVec K q := by
      ext k
      simp [WithLp.ofLp_sum]
    rw [hw_eq, map_sum (fderiv ℝ (fderiv ℝ (φ t)) x), sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsymm : IsSymmSndFDerivAt ℝ (φ t) x :=
      hcd2.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    rw [map_smul, smul_apply, smul_eq_mul, hsymm.eq (basisVec K q) (basisVec K i)]
    simp [basisVec_apply, mul_comm]
  exact isWassersteinC2_integral hφ_grad hgrad_hess hhess_cont hC hgrowth hhess_growth

private def remarkIdx0 {K : ℕ} (hK : 2 ≤ K) : Fin K := ⟨0, by omega⟩

private def remarkIdx1 {K : ℕ} (hK : 2 ≤ K) : Fin K := ⟨1, by omega⟩

private lemma remarkIdx0_ne_idx1 {K : ℕ} (hK : 2 ≤ K) : remarkIdx0 hK ≠ remarkIdx1 hK := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [remarkIdx0, remarkIdx1] at hval
  omega

private lemma proj_remarkIdx0 {K : ℕ} (hK : 2 ≤ K) (z : E K) :
    (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ) z = z (remarkIdx0 hK) := rfl

private lemma proj_remarkIdx1 {K : ℕ} (hK : 2 ≤ K) (z : E K) :
    (EuclideanSpace.proj (remarkIdx1 hK) : E K →L[ℝ] ℝ) z = z (remarkIdx1 hK) := rfl

private def remarkPhi {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) : ℝ :=
  200 * Real.exp (-(x (remarkIdx0 hK)) ^ 2) -
    Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2)) - 13 * t

private def remarkX1 {K : ℕ} (hK : 2 ≤ K) : E K :=
  (-1 : ℝ) • basisVec K (remarkIdx0 hK)

private def remarkX2 {K : ℕ} (hK : 2 ≤ K) : E K :=
  (8 : ℝ) • basisVec K (remarkIdx0 hK)

private def remarkWitnessProb {K : ℕ} (hK : 2 ≤ K) : Prob K :=
  ⟨ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (remarkX1 hK) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (remarkX2 hK),
    ⟨by
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩⟩

private def remarkWitnessMeasure {K : ℕ} (hK : 2 ≤ K) : P₂ K :=
  TauCeti.WassersteinSpace.mk (remarkWitnessProb hK) (by
    have _ : IsFiniteMeasure
        (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (remarkX2 hK)) := ⟨by simp⟩
    exact ((TauCeti.hasFiniteMoment_dirac 2 (remarkX1 hK)).smul_measure
        ENNReal.ofReal_ne_top).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 (remarkX2 hK)).smul_measure
        ENNReal.ofReal_ne_top))

private lemma remarkWitnessMeasure_coe {K : ℕ} (hK : 2 ≤ K) :
    (remarkWitnessMeasure hK : Prob K) = remarkWitnessProb hK :=
  TauCeti.WassersteinSpace.coe_mk _ _

private lemma deriv_remarkPhi {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) :
    deriv (fun τ ↦ remarkPhi hK τ x) t = -13 := by
  have hd : HasDerivAt (fun τ : ℝ ↦ remarkPhi hK τ x) (-13) t := by
    have h0 := ((hasDerivAt_id t).const_mul (13 : ℝ)).const_sub
      (200 * Real.exp (-(x (remarkIdx0 hK)) ^ 2) -
        Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2)))
    simpa [remarkPhi] using h0.congr_deriv (by ring)
  exact hd.deriv

private lemma hasFDerivAt_remarkExp1 {K : ℕ} (hK : 2 ≤ K) (x : E K) :
    HasFDerivAt (fun z : E K ↦ Real.exp (-((EuclideanSpace.proj (remarkIdx0 hK) z) ^ 2)))
      ((-2 * x (remarkIdx0 hK) * Real.exp (-(x (remarkIdx0 hK)) ^ 2)) •
        (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ)) x := by
  have hsq0 : HasFDerivAt
      (fun z : E K ↦ (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ) z ^ 2)
      ((2 * x (remarkIdx0 hK)) • (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ)) x := by
    refine ((EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ).hasFDerivAt.pow 2).congr_fderiv
      ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, proj_remarkIdx0 hK]
    ring
  refine hsq0.neg.exp.congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, proj_remarkIdx0 hK]
  ring

private lemma hasFDerivAt_remarkExp2 {K : ℕ} (hK : 2 ≤ K) (x : E K) :
    HasFDerivAt
      (fun z : E K ↦
        Real.exp (-((EuclideanSpace.proj (remarkIdx0 hK) z - 8) ^ 2 +
          (EuclideanSpace.proj (remarkIdx1 hK) z) ^ 2)))
      ((-2 * (x (remarkIdx0 hK) - 8) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) •
          (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ) +
        (-2 * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) •
          (EuclideanSpace.proj (remarkIdx1 hK) : E K →L[ℝ] ℝ)) x := by
  have hsq0_8 : HasFDerivAt
      (fun z : E K ↦ ((EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ) z - 8) ^ 2)
      ((2 * (x (remarkIdx0 hK) - 8)) •
        (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ)) x := by
    refine (((EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ).hasFDerivAt.sub_const
      (8 : ℝ)).pow 2).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, proj_remarkIdx0 hK]
    ring
  have hsq1 : HasFDerivAt
      (fun z : E K ↦ (EuclideanSpace.proj (remarkIdx1 hK) : E K →L[ℝ] ℝ) z ^ 2)
      ((2 * x (remarkIdx1 hK)) • (EuclideanSpace.proj (remarkIdx1 hK) : E K →L[ℝ] ℝ)) x := by
    refine ((EuclideanSpace.proj (remarkIdx1 hK) : E K →L[ℝ] ℝ).hasFDerivAt.pow 2).congr_fderiv
      ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, proj_remarkIdx1 hK]
    ring
  refine (hsq0_8.add hsq1).neg.exp.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul,
    proj_remarkIdx0 hK, proj_remarkIdx1 hK]
  ring

private lemma fderiv_remarkPhi {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    fderiv ℝ (remarkPhi hK t) = fun x : E K ↦
      (-400 * x (remarkIdx0 hK) * Real.exp (-(x (remarkIdx0 hK)) ^ 2) +
        2 * (x (remarkIdx0 hK) - 8) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) •
          (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ) +
        (2 * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) •
          (EuclideanSpace.proj (remarkIdx1 hK) : E K →L[ℝ] ℝ) := by
  ext x
  have hfd : HasFDerivAt (remarkPhi hK t)
      ((-400 * x (remarkIdx0 hK) * Real.exp (-(x (remarkIdx0 hK)) ^ 2) +
          2 * (x (remarkIdx0 hK) - 8) *
            Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) •
          (EuclideanSpace.proj (remarkIdx0 hK) : E K →L[ℝ] ℝ) +
        (2 * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) •
          (EuclideanSpace.proj (remarkIdx1 hK) : E K →L[ℝ] ℝ)) x := by
    refine ((((hasFDerivAt_remarkExp1 hK x).const_mul (200 : ℝ)).sub
      (hasFDerivAt_remarkExp2 hK x)).sub_const (13 * t)).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, proj_remarkIdx0 hK,
      proj_remarkIdx1 hK]
    ring
  rw [hfd.fderiv]

private lemma spatialGrad_remarkPhi {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) (k : Fin K) :
    spatialGrad (remarkPhi hK) t x k =
      if k = remarkIdx0 hK then
        -400 * x (remarkIdx0 hK) * Real.exp (-(x (remarkIdx0 hK)) ^ 2) +
          2 * (x (remarkIdx0 hK) - 8) *
            Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))
      else if k = remarkIdx1 hK then
        2 * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))
      else 0 := by
  have hi_ne : remarkIdx0 hK ≠ remarkIdx1 hK := remarkIdx0_ne_idx1 hK
  rw [spatialGrad_apply, fderiv_remarkPhi hK t]
  simp only [add_apply, smul_apply, smul_eq_mul, proj_remarkIdx0 hK, proj_remarkIdx1 hK,
    basisVec_apply]
  by_cases hk0 : k = remarkIdx0 hK
  · rw [hk0, ite_eq_left rfl, ite_eq_right hi_ne.symm, mul_one, mul_zero, add_zero,
      ite_eq_left rfl]
  · by_cases hk1 : k = remarkIdx1 hK
    · rw [hk1, ite_eq_right hi_ne, ite_eq_left rfl, mul_zero, mul_one, zero_add,
        ite_eq_right hi_ne.symm, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hk0), ite_eq_right (Ne.symm hk1), mul_zero, mul_zero, add_zero,
        ite_eq_right hk0, ite_eq_right hk1]

private lemma spatialGrad_remarkPhi_0 {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) :
    spatialGrad (remarkPhi hK) t x (remarkIdx0 hK) =
      -400 * x (remarkIdx0 hK) * Real.exp (-(x (remarkIdx0 hK)) ^ 2) +
        2 * (x (remarkIdx0 hK) - 8) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2)) := by
  rw [spatialGrad_remarkPhi hK t x (remarkIdx0 hK), ite_eq_left rfl]

private lemma spatialGrad_remarkPhi_1 {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) :
    spatialGrad (remarkPhi hK) t x (remarkIdx1 hK) =
      2 * x (remarkIdx1 hK) *
        Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2)) := by
  rw [spatialGrad_remarkPhi hK t x (remarkIdx1 hK),
    ite_eq_right (remarkIdx0_ne_idx1 hK).symm, ite_eq_left rfl]

private lemma hessianMatrix_remarkPhi {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) (p q : Fin K) :
    hessianMatrix (remarkPhi hK) t x p q =
      if p = remarkIdx0 hK ∧ q = remarkIdx0 hK then
        400 * (2 * (x (remarkIdx0 hK)) ^ 2 - 1) * Real.exp (-(x (remarkIdx0 hK)) ^ 2) +
          (2 - 4 * (x (remarkIdx0 hK) - 8) ^ 2) *
            Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))
      else if p = remarkIdx1 hK ∧ q = remarkIdx1 hK then
        (2 - 4 * (x (remarkIdx1 hK)) ^ 2) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))
      else if (p = remarkIdx0 hK ∧ q = remarkIdx1 hK) ∨
          (p = remarkIdx1 hK ∧ q = remarkIdx0 hK) then
        -4 * (x (remarkIdx0 hK) - 8) * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))
      else 0 := by
  have hi_ne : remarkIdx0 hK ≠ remarkIdx1 hK := remarkIdx0_ne_idx1 hK
  let proj0 : E K →L[ℝ] ℝ := EuclideanSpace.proj (remarkIdx0 hK)
  let proj1 : E K →L[ℝ] ℝ := EuclideanSpace.proj (remarkIdx1 hK)
  have hproj0 : ∀ z : E K, proj0 z = z (remarkIdx0 hK) := fun _ ↦ rfl
  have hproj1 : ∀ z : E K, proj1 z = z (remarkIdx1 hK) := fun _ ↦ rfl
  have he1 : HasFDerivAt (fun z : E K ↦ Real.exp (-(proj0 z) ^ 2))
      ((-2 * x (remarkIdx0 hK) * Real.exp (-(x (remarkIdx0 hK)) ^ 2)) • proj0) x :=
    hasFDerivAt_remarkExp1 hK x
  have he2 : HasFDerivAt (fun z : E K ↦ Real.exp (-((proj0 z - 8) ^ 2 + (proj1 z) ^ 2)))
      ((-2 * (x (remarkIdx0 hK) - 8) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj0 +
        (-2 * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj1) x :=
    hasFDerivAt_remarkExp2 hK x
  have hc0a : HasFDerivAt (fun z : E K ↦ -400 * proj0 z * Real.exp (-(proj0 z) ^ 2))
      ((400 * (2 * (x (remarkIdx0 hK)) ^ 2 - 1) * Real.exp (-(x (remarkIdx0 hK)) ^ 2)) • proj0)
      x := by
    refine ((proj0.hasFDerivAt.const_mul (-400 : ℝ)).mul he1).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, hproj0]
    ring
  have hc0b : HasFDerivAt
      (fun z : E K ↦ 2 * (proj0 z - 8) * Real.exp (-((proj0 z - 8) ^ 2 + (proj1 z) ^ 2)))
      (((2 - 4 * (x (remarkIdx0 hK) - 8) ^ 2) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj0 +
        (-4 * (x (remarkIdx0 hK) - 8) * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj1) x := by
    refine (((proj0.hasFDerivAt.sub_const (8 : ℝ)).const_mul (2 : ℝ)).mul he2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, hproj0, hproj1]
    ring
  have hc1 : HasFDerivAt
      (fun z : E K ↦ 2 * proj1 z * Real.exp (-((proj0 z - 8) ^ 2 + (proj1 z) ^ 2)))
      ((-4 * (x (remarkIdx0 hK) - 8) * x (remarkIdx1 hK) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj0 +
        ((2 - 4 * (x (remarkIdx1 hK)) ^ 2) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj1) x := by
    refine ((proj1.hasFDerivAt.const_mul (2 : ℝ)).mul he2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, hproj0, hproj1]
    ring
  have hfd2 : HasFDerivAt (fderiv ℝ (remarkPhi hK t))
      ((((400 * (2 * (x (remarkIdx0 hK)) ^ 2 - 1) * Real.exp (-(x (remarkIdx0 hK)) ^ 2) +
          (2 - 4 * (x (remarkIdx0 hK) - 8) ^ 2) *
            Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj0 +
          (-4 * (x (remarkIdx0 hK) - 8) * x (remarkIdx1 hK) *
            Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj1).smulRight
          proj0) +
        ((-4 * (x (remarkIdx0 hK) - 8) * x (remarkIdx1 hK) *
            Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj0 +
          ((2 - 4 * (x (remarkIdx1 hK)) ^ 2) *
            Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2))) • proj1).smulRight
          proj1) x := by
    rw [fderiv_remarkPhi hK t]
    have hs0 := (hc0a.add hc0b).smul (hasFDerivAt_const proj0 x)
    have hs1 := hc1.smul (hasFDerivAt_const proj1 x)
    refine (hs0.add hs1).congr_fderiv ?_
    ext v w
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_zero,
      zero_add, smul_eq_mul]
    ring
  rw [hessianMatrix_apply, hfd2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    hproj0, hproj1, basisVec_apply]
  by_cases hp0 : p = remarkIdx0 hK
  · subst hp0
    by_cases hq0 : q = remarkIdx0 hK
    · subst hq0; simp [hi_ne.symm]
    · by_cases hq1 : q = remarkIdx1 hK
      · subst hq1; simp [hi_ne, hi_ne.symm]
      · have hq0' : remarkIdx0 hK ≠ q := Ne.symm hq0
        have hq1' : remarkIdx1 hK ≠ q := Ne.symm hq1
        simp [hq0, hq1, hq0', hq1']
  · by_cases hp1 : p = remarkIdx1 hK
    · subst hp1
      by_cases hq0 : q = remarkIdx0 hK
      · subst hq0; simp [hi_ne, hi_ne.symm]
      · by_cases hq1 : q = remarkIdx1 hK
        · subst hq1; simp [hi_ne, hi_ne.symm]
        · have hq0' : remarkIdx0 hK ≠ q := Ne.symm hq0
          have hq1' : remarkIdx1 hK ≠ q := Ne.symm hq1
          simp [hq0, hq1, hq0', hq1']
    · have hp0' : remarkIdx0 hK ≠ p := Ne.symm hp0
      have hp1' : remarkIdx1 hK ≠ p := Ne.symm hp1
      simp [hp0, hp1, hp0', hp1']

private lemma hessianMatrix_remarkPhi_00 {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) :
    hessianMatrix (remarkPhi hK) t x (remarkIdx0 hK) (remarkIdx0 hK) =
      400 * (2 * (x (remarkIdx0 hK)) ^ 2 - 1) * Real.exp (-(x (remarkIdx0 hK)) ^ 2) +
        (2 - 4 * (x (remarkIdx0 hK) - 8) ^ 2) *
          Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2)) := by
  rw [hessianMatrix_remarkPhi hK t x (remarkIdx0 hK) (remarkIdx0 hK), ite_eq_left ⟨rfl, rfl⟩]

private lemma hessianMatrix_remarkPhi_11 {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) :
    hessianMatrix (remarkPhi hK) t x (remarkIdx1 hK) (remarkIdx1 hK) =
      (2 - 4 * (x (remarkIdx1 hK)) ^ 2) *
        Real.exp (-((x (remarkIdx0 hK) - 8) ^ 2 + (x (remarkIdx1 hK)) ^ 2)) := by
  rw [hessianMatrix_remarkPhi hK t x (remarkIdx1 hK) (remarkIdx1 hK),
    ite_eq_right (fun h ↦ (remarkIdx0_ne_idx1 hK).symm h.1), ite_eq_left ⟨rfl, rfl⟩]

private lemma abs_mul_exp_neg_half_sq_le (r : ℝ) : |r| * Real.exp (-(r ^ 2 / 2)) ≤ 1 := by
  have hle : |r| ≤ Real.exp (r ^ 2 / 2) := by
    have h1 := Real.add_one_le_exp (r ^ 2 / 2)
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith [sq_nonneg (|r| - 1)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hle

private lemma sq_mul_exp_neg_half_sq_le (r : ℝ) : r ^ 2 * Real.exp (-(r ^ 2 / 2)) ≤ 2 := by
  have hle : r ^ 2 ≤ 2 * Real.exp (r ^ 2 / 2) := by linarith [Real.add_one_le_exp (r ^ 2 / 2)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hle

private lemma abs_mul_exp_neg_sq_le (r : ℝ) : |r| * Real.exp (-(r ^ 2)) ≤ 1 := by
  have hle : |r| ≤ Real.exp (r ^ 2) := by
    have h1 := Real.add_one_le_exp (r ^ 2)
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith [sq_nonneg (|r| - 1)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hle

private lemma sq_mul_exp_neg_sq_le (r : ℝ) : r ^ 2 * Real.exp (-(r ^ 2)) ≤ 1 := by
  have hle : r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hle

private lemma exp_neg_le_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) : Real.exp (-r) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)

private lemma exp_neg_sixteen_le : Real.exp (-16 : ℝ) ≤ 1 / 65536 := by
  have he1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he16_ge : (65536 : ℝ) ≤ Real.exp 16 := by
    calc (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
      _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he1_ge 16
      _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) he16_ge

private lemma contDiff_remarkPhi {K : ℕ} (hK : 2 ≤ K) :
    ContDiff ℝ ∞ (Function.uncurry (remarkPhi hK)) := by
  let proj0 : E K →L[ℝ] ℝ := EuclideanSpace.proj (remarkIdx0 hK)
  let proj1 : E K →L[ℝ] ℝ := EuclideanSpace.proj (remarkIdx1 hK)
  have hp0 : ContDiff ℝ ∞ (fun q : ℝ × E K ↦ proj0 q.2) := proj0.contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ ∞ (fun q : ℝ × E K ↦ proj1 q.2) := proj1.contDiff.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun q : ℝ × E K ↦ q.1) := contDiff_fst
  change ContDiff ℝ ∞ (fun q : ℝ × E K ↦
    200 * Real.exp (-(proj0 q.2) ^ 2) -
      Real.exp (-((proj0 q.2 - 8) ^ 2 + (proj1 q.2) ^ 2)) - 13 * q.1)
  exact ((contDiff_const.mul ((hp0.pow 2).neg.exp)).sub
    ((((hp0.sub contDiff_const).pow 2).add (hp1.pow 2)).neg.exp)).sub
    (contDiff_const.mul ht)

private lemma contDiff_remarkPhi_t {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    ContDiff ℝ 2 (remarkPhi hK t) :=
  ((contDiff_remarkPhi hK).comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)

private lemma quadGrowth_remarkPhi {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    ∃ C ≥ 0, ∀ x : E K,
      |remarkPhi hK t x| + ‖spatialGrad (remarkPhi hK) t x‖ ≤ C * (1 + ‖x‖ ^ 2) ∧
      (∀ p q : Fin K, |hessianMatrix (remarkPhi hK) t x p q| ≤ C * (1 + ‖x‖ ^ 2)) ∧
      |deriv (fun τ ↦ remarkPhi hK τ x) t| ≤ C * (1 + ‖x‖ ^ 2) := by
  let i₀ := remarkIdx0 hK
  let i₁ := remarkIdx1 hK
  have hi_ne : i₀ ≠ i₁ := remarkIdx0_ne_idx1 hK
  refine ⟨1700 + 13 * |t|, by positivity, fun x ↦ ?_⟩
  set s : ℝ := x i₀
  set u : ℝ := x i₀ - 8
  set w : ℝ := x i₁
  have h1_quad : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hφ_bd : |remarkPhi hK t x| ≤ 201 + 13 * |t| := by
    have he1_le : Real.exp (-(s ^ 2)) ≤ 1 := exp_neg_le_one_of_nonneg (sq_nonneg s)
    have he2_le : Real.exp (-(u ^ 2 + w ^ 2)) ≤ 1 := exp_neg_le_one_of_nonneg (by positivity)
    calc |remarkPhi hK t x|
        = |200 * Real.exp (-(s ^ 2)) - Real.exp (-(u ^ 2 + w ^ 2)) - 13 * t| := rfl
      _ ≤ |200 * Real.exp (-(s ^ 2)) - Real.exp (-(u ^ 2 + w ^ 2))| + |13 * t| :=
          abs_sub _ _
      _ ≤ (|200 * Real.exp (-(s ^ 2))| + |Real.exp (-(u ^ 2 + w ^ 2))|) + |13 * t| := by
          gcongr; exact abs_sub _ _
      _ = 200 * Real.exp (-(s ^ 2)) + Real.exp (-(u ^ 2 + w ^ 2)) + 13 * |t| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 200),
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13)]
      _ ≤ 200 * 1 + 1 + 13 * |t| := by linarith
      _ = 201 + 13 * |t| := by ring
  have hg0_bd : |spatialGrad (remarkPhi hK) t x i₀| ≤ 402 := by
    rw [spatialGrad_remarkPhi_0 hK t x]
    have he_split : Real.exp (-(u ^ 2 + w ^ 2)) =
        Real.exp (-(u ^ 2)) * Real.exp (-(w ^ 2)) := by
      rw [neg_add, Real.exp_add]
    calc |-400 * s * Real.exp (-(s ^ 2)) + 2 * u * Real.exp (-(u ^ 2 + w ^ 2))|
        ≤ |-400 * s * Real.exp (-(s ^ 2))| + |2 * u * Real.exp (-(u ^ 2 + w ^ 2))| :=
          abs_add_le _ _
      _ = 400 * (|s| * Real.exp (-(s ^ 2))) +
            2 * (|u| * Real.exp (-(u ^ 2))) * Real.exp (-(w ^ 2)) := by
          rw [he_split, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400),
            abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          ring
      _ ≤ 400 * 1 + 2 * 1 * 1 := by
          have hs1 := abs_mul_exp_neg_sq_le s
          have h2 : (|u| * Real.exp (-(u ^ 2))) * Real.exp (-(w ^ 2)) ≤ 1 * 1 :=
            mul_le_mul (abs_mul_exp_neg_sq_le u) (exp_neg_le_one_of_nonneg (sq_nonneg w))
              (Real.exp_pos _).le zero_le_one
          linarith
      _ = 402 := by norm_num
  have hg1_bd : |spatialGrad (remarkPhi hK) t x i₁| ≤ 2 := by
    rw [spatialGrad_remarkPhi_1 hK t x]
    have he_split : Real.exp (-(u ^ 2 + w ^ 2)) =
        Real.exp (-(u ^ 2)) * Real.exp (-(w ^ 2)) := by
      rw [neg_add, Real.exp_add]
    calc |2 * w * Real.exp (-(u ^ 2 + w ^ 2))|
        = 2 * (|w| * Real.exp (-(w ^ 2))) * Real.exp (-(u ^ 2)) := by
          rw [he_split, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          ring
      _ ≤ 2 * 1 * 1 := by
          have h2 : (|w| * Real.exp (-(w ^ 2))) * Real.exp (-(u ^ 2)) ≤ 1 * 1 :=
            mul_le_mul (abs_mul_exp_neg_sq_le w) (exp_neg_le_one_of_nonneg (sq_nonneg u))
              (Real.exp_pos _).le zero_le_one
          linarith
      _ = 2 := by norm_num
  have hgrad_decomp :
      spatialGrad (remarkPhi hK) t x =
        spatialGrad (remarkPhi hK) t x i₀ • basisVec K i₀ +
          spatialGrad (remarkPhi hK) t x i₁ • basisVec K i₁ := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
    by_cases hk0 : k = i₀
    · rw [hk0, ite_eq_left rfl, ite_eq_right hi_ne, mul_one, mul_zero, add_zero]
    · by_cases hk1 : k = i₁
      · rw [hk1, ite_eq_right hi_ne.symm, ite_eq_left rfl, mul_zero, mul_one, zero_add]
      · rw [ite_eq_right hk0, ite_eq_right hk1, mul_zero, mul_zero, add_zero,
          spatialGrad_remarkPhi hK t x k, ite_eq_right hk0, ite_eq_right hk1]
  have hnorm_b0 : ‖basisVec K i₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [basisVec_apply]
  have hnorm_b1 : ‖basisVec K i₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [basisVec_apply]
  have hgrad_bd : ‖spatialGrad (remarkPhi hK) t x‖ ≤ 404 := by
    calc ‖spatialGrad (remarkPhi hK) t x‖
        = ‖spatialGrad (remarkPhi hK) t x i₀ • basisVec K i₀ +
            spatialGrad (remarkPhi hK) t x i₁ • basisVec K i₁‖ := by
          conv_lhs => rw [hgrad_decomp]
      _ ≤ ‖spatialGrad (remarkPhi hK) t x i₀ • basisVec K i₀‖ +
            ‖spatialGrad (remarkPhi hK) t x i₁ • basisVec K i₁‖ := norm_add_le _ _
      _ = |spatialGrad (remarkPhi hK) t x i₀| * 1 +
            |spatialGrad (remarkPhi hK) t x i₁| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnorm_b0, hnorm_b1]
      _ ≤ 402 + 2 := by linarith
      _ = 404 := by norm_num
  have hhess_bd : ∀ p q : Fin K, |hessianMatrix (remarkPhi hK) t x p q| ≤ 1206 := fun p q ↦ by
    have he_split : Real.exp (-(u ^ 2 + w ^ 2)) =
        Real.exp (-(u ^ 2)) * Real.exp (-(w ^ 2)) := by
      rw [neg_add, Real.exp_add]
    have hquad_exp : ∀ r : ℝ, |(2 - 4 * r ^ 2) * Real.exp (-(r ^ 2))| ≤ 6 := fun r ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |2 - 4 * r ^ 2| * Real.exp (-(r ^ 2))
          ≤ (2 + 4 * r ^ 2) * Real.exp (-(r ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            calc |2 - 4 * r ^ 2| ≤ |2| + |4 * r ^ 2| := abs_sub _ _
              _ = 2 + 4 * r ^ 2 := by
                rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * r ^ 2)]
        _ = 2 * Real.exp (-(r ^ 2)) + 4 * (r ^ 2 * Real.exp (-(r ^ 2))) := by ring
        _ ≤ 2 * 1 + 4 * 1 := by
            linarith [exp_neg_le_one_of_nonneg (sq_nonneg r), sq_mul_exp_neg_sq_le r]
        _ = 6 := by norm_num
    rw [hessianMatrix_remarkPhi hK t x p q]
    split_ifs
    · have hs_part : |400 * (2 * s ^ 2 - 1) * Real.exp (-(s ^ 2))| ≤ 1200 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400),
          abs_of_pos (Real.exp_pos _)]
        calc 400 * |2 * s ^ 2 - 1| * Real.exp (-(s ^ 2))
            ≤ 400 * (2 * s ^ 2 + 1) * Real.exp (-(s ^ 2)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Real.exp_pos _).le
              calc |2 * s ^ 2 - 1| ≤ |2 * s ^ 2| + |1| := abs_sub _ _
                _ = 2 * s ^ 2 + 1 := by
                  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s ^ 2),
                    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
          _ = 800 * (s ^ 2 * Real.exp (-(s ^ 2))) + 400 * Real.exp (-(s ^ 2)) := by ring
          _ ≤ 800 * 1 + 400 * 1 := by
              linarith [sq_mul_exp_neg_sq_le s, exp_neg_le_one_of_nonneg (sq_nonneg s)]
          _ = 1200 := by norm_num
      have hu_part : |(2 - 4 * u ^ 2) * Real.exp (-(u ^ 2 + w ^ 2))| ≤ 6 := by
        rw [he_split, ← mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (exp_neg_le_one_of_nonneg (sq_nonneg w))).trans (hquad_exp u)
      exact (abs_add_le _ _).trans (by linarith)
    · rw [show (2 - 4 * w ^ 2) * Real.exp (-(u ^ 2 + w ^ 2)) =
          (2 - 4 * w ^ 2) * Real.exp (-(w ^ 2)) * Real.exp (-(u ^ 2)) by
        rw [he_split]; ring]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_of_le_one_right (abs_nonneg _)
        (exp_neg_le_one_of_nonneg (sq_nonneg u))).trans (hquad_exp w)).trans (by norm_num)
    · calc |-4 * u * w * Real.exp (-(u ^ 2 + w ^ 2))|
          = 4 * (|u| * Real.exp (-(u ^ 2))) * (|w| * Real.exp (-(w ^ 2))) := by
            rw [he_split, abs_mul, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
              abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            ring
        _ ≤ 4 * 1 * 1 := by
            have h1 : 4 * (|u| * Real.exp (-(u ^ 2))) ≤ 4 * 1 :=
              mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_le u) (by norm_num)
            exact mul_le_mul h1 (abs_mul_exp_neg_sq_le w) (by positivity) (by norm_num)
        _ ≤ 1206 := by norm_num
    · norm_num
  refine ⟨?_, fun p q ↦ ?_, ?_⟩
  · calc |remarkPhi hK t x| + ‖spatialGrad (remarkPhi hK) t x‖
        ≤ (201 + 13 * |t|) + 404 := add_le_add hφ_bd hgrad_bd
      _ ≤ 1700 + 13 * |t| := by linarith
      _ ≤ (1700 + 13 * |t|) * (1 + ‖x‖ ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1_quad
  · exact (hhess_bd p q).trans
      ((by linarith [abs_nonneg t] : (1206 : ℝ) ≤ 1700 + 13 * |t|).trans
        (le_mul_of_one_le_right (by positivity) h1_quad))
  · rw [deriv_remarkPhi hK t x]
    have h13 : (|-13| : ℝ) ≤ 1700 + 13 * |t| := by
      linarith [abs_nonneg t, show (|-13| : ℝ) = 13 by norm_num]
    exact h13.trans (le_mul_of_one_le_right (by positivity) h1_quad)

private lemma isWassersteinC2_remarkPhi {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    IsWassersteinC2 (linearLiftFunctional (remarkPhi hK) t)
      (fun _ x ↦ remarkPhi hK t x) (fun _ x ↦ spatialGrad (remarkPhi hK) t x)
      (fun _ _ _ _ ↦ 0) (fun _ x ↦ hessianMatrix (remarkPhi hK) t x) (fun _ _ _ ↦ 0) := by
  obtain ⟨C, hC, hbd⟩ := quadGrowth_remarkPhi hK t
  exact isWassersteinC2_linearLift_of_contDiff2 (contDiff_remarkPhi_t hK t) hC
    (fun x ↦ (hbd x).1) (fun x p q ↦ (hbd x).2.1 p q)

private lemma stepSecondMoment_diag_zero {K : ℕ} (a : AdvDist K) (i p q : Fin K)
    (hpq : p = i ∨ q = i) : stepSecondMoment i a p q = 0 := by
  rw [stepSecondMoment_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h : i ∈ j <;> rcases hpq with rfl | rfl <;> simp [h]

private lemma stepSecondMoment_mem_unit {K : ℕ} (a : AdvDist K) (i p q : Fin K) :
    0 ≤ stepSecondMoment i a p q ∧ stepSecondMoment i a p q ≤ 1 := by
  rw [stepSecondMoment_apply]
  constructor
  · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (a.2.1 j) ?_
    split_ifs <;> norm_num
  · calc ∑ j : Finset (Fin K), a.1 j *
          (if i ∈ j then
            (if p ∈ Finset.univ \ j then (1 : ℝ) else 0) *
              if q ∈ Finset.univ \ j then 1 else 0
          else (if p ∈ j then 1 else 0) * if q ∈ j then 1 else 0)
        ≤ ∑ j : Finset (Fin K), a.1 j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle1 : (if i ∈ j then
              (if p ∈ Finset.univ \ j then (1 : ℝ) else 0) *
                if q ∈ Finset.univ \ j then 1 else 0
            else (if p ∈ j then 1 else 0) * if q ∈ j then 1 else 0) ≤ 1 := by
            split_ifs <;> norm_num
          exact mul_le_of_le_one_right (a.2.1 j) hle1
      _ = 1 := a.2.2

private lemma exp_neg_half_sq_sum_le (s : ℝ) :
    Real.exp (-((s ^ 2 + (s - 8) ^ 2) / 2)) ≤ 1 / 65536 := by
  refine le_trans (Real.exp_le_exp.mpr ?_) exp_neg_sixteen_le
  nlinarith [sq_nonneg (s - 4)]

private lemma exp_prod_split_remark (s u w : ℝ) :
    Real.exp (-(s ^ 2)) * Real.exp (-(u ^ 2 + w ^ 2)) =
      Real.exp (-(s ^ 2 / 2)) * Real.exp (-(w ^ 2 / 2)) *
        Real.exp (-((s ^ 2 + u ^ 2) / 2)) * Real.exp (-((u ^ 2 + w ^ 2) / 2)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma remarkPhi_prod_grad0_hess11_abs_le {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) :
    |spatialGrad (remarkPhi hK) t x (remarkIdx0 hK) *
      hessianMatrix (remarkPhi hK) t x (remarkIdx1 hK) (remarkIdx1 hK)| ≤ 13 := by
  set s : ℝ := x (remarkIdx0 hK)
  set u : ℝ := x (remarkIdx0 hK) - 8
  set w : ℝ := x (remarkIdx1 hK)
  rw [spatialGrad_remarkPhi_0 hK t x, hessianMatrix_remarkPhi_11 hK t x]
  change |(-400 * s * Real.exp (-(s ^ 2)) + 2 * u * Real.exp (-(u ^ 2 + w ^ 2))) *
      ((2 - 4 * w ^ 2) * Real.exp (-(u ^ 2 + w ^ 2)))| ≤ 13
  have hdecomp : (-400 * s * Real.exp (-(s ^ 2)) + 2 * u * Real.exp (-(u ^ 2 + w ^ 2))) *
        ((2 - 4 * w ^ 2) * Real.exp (-(u ^ 2 + w ^ 2))) =
      -400 * (s * Real.exp (-(s ^ 2 / 2))) * ((2 - 4 * w ^ 2) * Real.exp (-(w ^ 2 / 2))) *
        Real.exp (-((s ^ 2 + u ^ 2) / 2)) * Real.exp (-((u ^ 2 + w ^ 2) / 2)) +
      (2 * u * Real.exp (-(u ^ 2))) * ((2 - 4 * w ^ 2) * Real.exp (-(w ^ 2))) *
        Real.exp (-(u ^ 2 + w ^ 2)) := by
    have h1 : Real.exp (-(u ^ 2 + w ^ 2)) = Real.exp (-(u ^ 2)) * Real.exp (-(w ^ 2)) := by
      rw [neg_add, Real.exp_add]
    calc _ = -400 * s * (2 - 4 * w ^ 2) *
            (Real.exp (-(s ^ 2)) * Real.exp (-(u ^ 2 + w ^ 2))) +
          2 * u * (2 - 4 * w ^ 2) *
            (Real.exp (-(u ^ 2 + w ^ 2)) * Real.exp (-(u ^ 2 + w ^ 2))) := by ring
      _ = _ := by rw [exp_prod_split_remark s u w, h1]; ring
  rw [hdecomp]
  have hw_half : |(2 - 4 * w ^ 2) * Real.exp (-(w ^ 2 / 2))| ≤ 10 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |2 - 4 * w ^ 2| * Real.exp (-(w ^ 2 / 2))
        ≤ (2 + 4 * w ^ 2) * Real.exp (-(w ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc |2 - 4 * w ^ 2| ≤ |2| + |4 * w ^ 2| := abs_sub _ _
            _ = 2 + 4 * w ^ 2 := by
              rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * w ^ 2)]
      _ = 2 * Real.exp (-(w ^ 2 / 2)) + 4 * (w ^ 2 * Real.exp (-(w ^ 2 / 2))) := by ring
      _ ≤ 2 * 1 + 4 * 2 := by
          linarith [exp_neg_le_one_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2 / 2),
            sq_mul_exp_neg_half_sq_le w]
      _ = 10 := by norm_num
  have hw_full : |(2 - 4 * w ^ 2) * Real.exp (-(w ^ 2))| ≤ 6 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |2 - 4 * w ^ 2| * Real.exp (-(w ^ 2))
        ≤ (2 + 4 * w ^ 2) * Real.exp (-(w ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc |2 - 4 * w ^ 2| ≤ |2| + |4 * w ^ 2| := abs_sub _ _
            _ = 2 + 4 * w ^ 2 := by
              rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * w ^ 2)]
      _ = 2 * Real.exp (-(w ^ 2)) + 4 * (w ^ 2 * Real.exp (-(w ^ 2))) := by ring
      _ ≤ 2 * 1 + 4 * 1 := by
          linarith [exp_neg_le_one_of_nonneg (sq_nonneg w), sq_mul_exp_neg_sq_le w]
      _ = 6 := by norm_num
  have hp1 : |-400 * (s * Real.exp (-(s ^ 2 / 2))) *
        ((2 - 4 * w ^ 2) * Real.exp (-(w ^ 2 / 2))) *
        Real.exp (-((s ^ 2 + u ^ 2) / 2)) * Real.exp (-((u ^ 2 + w ^ 2) / 2))| ≤ 1 := by
    simp only [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400)]
    have hs1 := abs_mul_exp_neg_half_sq_le s
    have hw1 : |2 - 4 * w ^ 2| * Real.exp (-(w ^ 2 / 2)) ≤ 10 := by
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hw_half
    have hsep : Real.exp (-((s ^ 2 + u ^ 2) / 2)) ≤ 1 / 65536 := exp_neg_half_sq_sum_le s
    have heuw := exp_neg_le_one_of_nonneg (by positivity : (0 : ℝ) ≤ (u ^ 2 + w ^ 2) / 2)
    calc 400 * (|s| * Real.exp (-(s ^ 2 / 2))) *
          (|2 - 4 * w ^ 2| * Real.exp (-(w ^ 2 / 2))) *
          Real.exp (-((s ^ 2 + u ^ 2) / 2)) * Real.exp (-((u ^ 2 + w ^ 2) / 2))
        ≤ 400 * 1 * 10 * (1 / 65536) * 1 := by gcongr
      _ ≤ 1 := by norm_num
  have hp2 : |(2 * u * Real.exp (-(u ^ 2))) * ((2 - 4 * w ^ 2) * Real.exp (-(w ^ 2))) *
        Real.exp (-(u ^ 2 + w ^ 2))| ≤ 12 := by
    simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hu1 := abs_mul_exp_neg_sq_le u
    have hw1 : |2 - 4 * w ^ 2| * Real.exp (-(w ^ 2)) ≤ 6 := by
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hw_full
    have heuw := exp_neg_le_one_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 + w ^ 2)
    calc 2 * |u| * Real.exp (-(u ^ 2)) * (|2 - 4 * w ^ 2| * Real.exp (-(w ^ 2))) *
          Real.exp (-(u ^ 2 + w ^ 2))
        = 2 * (|u| * Real.exp (-(u ^ 2))) * (|2 - 4 * w ^ 2| * Real.exp (-(w ^ 2))) *
          Real.exp (-(u ^ 2 + w ^ 2)) := by ring
      _ ≤ 2 * 1 * 6 * 1 := by gcongr
      _ = 12 := by norm_num
  exact (abs_add_le _ _).trans (by linarith)

private lemma remarkPhi_prod_grad1_hess00_abs_le {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) :
    |spatialGrad (remarkPhi hK) t x (remarkIdx1 hK) *
      hessianMatrix (remarkPhi hK) t x (remarkIdx0 hK) (remarkIdx0 hK)| ≤ 13 := by
  set s : ℝ := x (remarkIdx0 hK)
  set u : ℝ := x (remarkIdx0 hK) - 8
  set w : ℝ := x (remarkIdx1 hK)
  rw [spatialGrad_remarkPhi_1 hK t x, hessianMatrix_remarkPhi_00 hK t x]
  change |(2 * w * Real.exp (-(u ^ 2 + w ^ 2))) *
      (400 * (2 * s ^ 2 - 1) * Real.exp (-(s ^ 2)) +
        (2 - 4 * u ^ 2) * Real.exp (-(u ^ 2 + w ^ 2)))| ≤ 13
  have hdecomp : (2 * w * Real.exp (-(u ^ 2 + w ^ 2))) *
        (400 * (2 * s ^ 2 - 1) * Real.exp (-(s ^ 2)) +
          (2 - 4 * u ^ 2) * Real.exp (-(u ^ 2 + w ^ 2))) =
      800 * (w * Real.exp (-(w ^ 2 / 2))) * ((2 * s ^ 2 - 1) * Real.exp (-(s ^ 2 / 2))) *
        Real.exp (-((s ^ 2 + u ^ 2) / 2)) * Real.exp (-((u ^ 2 + w ^ 2) / 2)) +
      (2 * w * Real.exp (-(w ^ 2))) * ((2 - 4 * u ^ 2) * Real.exp (-(u ^ 2))) *
        Real.exp (-(u ^ 2 + w ^ 2)) := by
    have h1 : Real.exp (-(u ^ 2 + w ^ 2)) = Real.exp (-(u ^ 2)) * Real.exp (-(w ^ 2)) := by
      rw [neg_add, Real.exp_add]
    calc _ = 800 * w * (2 * s ^ 2 - 1) *
            (Real.exp (-(s ^ 2)) * Real.exp (-(u ^ 2 + w ^ 2))) +
          2 * w * (2 - 4 * u ^ 2) *
            (Real.exp (-(u ^ 2 + w ^ 2)) * Real.exp (-(u ^ 2 + w ^ 2))) := by ring
      _ = _ := by rw [exp_prod_split_remark s u w, h1]; ring
  rw [hdecomp]
  have hs_half : |(2 * s ^ 2 - 1) * Real.exp (-(s ^ 2 / 2))| ≤ 5 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |2 * s ^ 2 - 1| * Real.exp (-(s ^ 2 / 2))
        ≤ (2 * s ^ 2 + 1) * Real.exp (-(s ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc |2 * s ^ 2 - 1| ≤ |2 * s ^ 2| + |1| := abs_sub _ _
            _ = 2 * s ^ 2 + 1 := by
              rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s ^ 2),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      _ = 2 * (s ^ 2 * Real.exp (-(s ^ 2 / 2))) + Real.exp (-(s ^ 2 / 2)) := by ring
      _ ≤ 2 * 2 + 1 := by
          linarith [exp_neg_le_one_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2),
            sq_mul_exp_neg_half_sq_le s]
      _ = 5 := by norm_num
  have hu_full : |(2 - 4 * u ^ 2) * Real.exp (-(u ^ 2))| ≤ 6 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |2 - 4 * u ^ 2| * Real.exp (-(u ^ 2))
        ≤ (2 + 4 * u ^ 2) * Real.exp (-(u ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc |2 - 4 * u ^ 2| ≤ |2| + |4 * u ^ 2| := abs_sub _ _
            _ = 2 + 4 * u ^ 2 := by
              rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * u ^ 2)]
      _ = 2 * Real.exp (-(u ^ 2)) + 4 * (u ^ 2 * Real.exp (-(u ^ 2))) := by ring
      _ ≤ 2 * 1 + 4 * 1 := by
          linarith [exp_neg_le_one_of_nonneg (sq_nonneg u), sq_mul_exp_neg_sq_le u]
      _ = 6 := by norm_num
  have hp1 : |800 * (w * Real.exp (-(w ^ 2 / 2))) *
        ((2 * s ^ 2 - 1) * Real.exp (-(s ^ 2 / 2))) *
        Real.exp (-((s ^ 2 + u ^ 2) / 2)) * Real.exp (-((u ^ 2 + w ^ 2) / 2))| ≤ 1 := by
    simp only [abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 800)]
    have hw1 := abs_mul_exp_neg_half_sq_le w
    have hs1 : |2 * s ^ 2 - 1| * Real.exp (-(s ^ 2 / 2)) ≤ 5 := by
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hs_half
    have hsep : Real.exp (-((s ^ 2 + u ^ 2) / 2)) ≤ 1 / 65536 := exp_neg_half_sq_sum_le s
    have heuw := exp_neg_le_one_of_nonneg (by positivity : (0 : ℝ) ≤ (u ^ 2 + w ^ 2) / 2)
    calc 800 * (|w| * Real.exp (-(w ^ 2 / 2))) *
          (|2 * s ^ 2 - 1| * Real.exp (-(s ^ 2 / 2))) *
          Real.exp (-((s ^ 2 + u ^ 2) / 2)) * Real.exp (-((u ^ 2 + w ^ 2) / 2))
        ≤ 800 * 1 * 5 * (1 / 65536) * 1 := by gcongr
      _ ≤ 1 := by norm_num
  have hp2 : |(2 * w * Real.exp (-(w ^ 2))) * ((2 - 4 * u ^ 2) * Real.exp (-(u ^ 2))) *
        Real.exp (-(u ^ 2 + w ^ 2))| ≤ 12 := by
    simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hw1 := abs_mul_exp_neg_sq_le w
    have hu1 : |2 - 4 * u ^ 2| * Real.exp (-(u ^ 2)) ≤ 6 := by
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hu_full
    have heuw := exp_neg_le_one_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 + w ^ 2)
    calc 2 * |w| * Real.exp (-(w ^ 2)) * (|2 - 4 * u ^ 2| * Real.exp (-(u ^ 2))) *
          Real.exp (-(u ^ 2 + w ^ 2))
        = 2 * (|w| * Real.exp (-(w ^ 2))) * (|2 - 4 * u ^ 2| * Real.exp (-(u ^ 2))) *
          Real.exp (-(u ^ 2 + w ^ 2)) := by ring
      _ ≤ 2 * 1 * 6 * 1 := by gcongr
      _ = 12 := by norm_num
  exact (abs_add_le _ _).trans (by linarith)

private lemma remarkPhi_euclid_pde_nonpos {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (x : E K) (a : AdvDist K) :
    deriv (fun τ ↦ remarkPhi hK τ x) t +
      (1 / 2 : ℝ) * ∑ i : Fin K, spatialGrad (remarkPhi hK) t x i *
        Matrix.trace (hessianMatrix (remarkPhi hK) t x * stepSecondMoment i a) ≤ 0 := by
  have hi_ne : remarkIdx0 hK ≠ remarkIdx1 hK := remarkIdx0_ne_idx1 hK
  have htr0 : Matrix.trace (hessianMatrix (remarkPhi hK) t x *
      stepSecondMoment (remarkIdx0 hK) a) =
      hessianMatrix (remarkPhi hK) t x (remarkIdx1 hK) (remarkIdx1 hK) *
        stepSecondMoment (remarkIdx0 hK) a (remarkIdx1 hK) (remarkIdx1 hK) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single (remarkIdx1 hK)]
    · rw [Finset.sum_eq_single (remarkIdx1 hK)]
      · intro q _ hq1
        by_cases hq0 : q = remarkIdx0 hK
        · subst hq0
          rw [stepSecondMoment_diag_zero a (remarkIdx0 hK) (remarkIdx0 hK) (remarkIdx1 hK)
            (Or.inl rfl), mul_zero]
        · rw [hessianMatrix_remarkPhi hK t x (remarkIdx1 hK) q,
            ite_eq_right (fun h ↦ hi_ne.symm h.1), ite_eq_right (fun h ↦ hq1 h.2),
            ite_eq_right (fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hi_ne.symm h1) (fun ⟨_, h2⟩ ↦ hq0 h2)),
            zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro p _ hp1
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hp0 : p = remarkIdx0 hK
      · subst hp0
        rw [stepSecondMoment_diag_zero a (remarkIdx0 hK) q (remarkIdx0 hK) (Or.inr rfl), mul_zero]
      · rw [hessianMatrix_remarkPhi hK t x p q, ite_eq_right (fun h ↦ hp0 h.1),
          ite_eq_right (fun h ↦ hp1 h.1),
          ite_eq_right (fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hp0 h1) (fun ⟨h1, _⟩ ↦ hp1 h1)), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have htr1 : Matrix.trace (hessianMatrix (remarkPhi hK) t x *
      stepSecondMoment (remarkIdx1 hK) a) =
      hessianMatrix (remarkPhi hK) t x (remarkIdx0 hK) (remarkIdx0 hK) *
        stepSecondMoment (remarkIdx1 hK) a (remarkIdx0 hK) (remarkIdx0 hK) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single (remarkIdx0 hK)]
    · rw [Finset.sum_eq_single (remarkIdx0 hK)]
      · intro q _ hq0
        by_cases hq1 : q = remarkIdx1 hK
        · subst hq1
          rw [stepSecondMoment_diag_zero a (remarkIdx1 hK) (remarkIdx1 hK) (remarkIdx0 hK)
            (Or.inl rfl), mul_zero]
        · rw [hessianMatrix_remarkPhi hK t x (remarkIdx0 hK) q,
            ite_eq_right (fun h ↦ hq0 h.2), ite_eq_right (fun h ↦ hi_ne h.1),
            ite_eq_right (fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hq1 h2) (fun ⟨h1, _⟩ ↦ hi_ne h1)),
            zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro p _ hp0
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hp1 : p = remarkIdx1 hK
      · subst hp1
        rw [stepSecondMoment_diag_zero a (remarkIdx1 hK) q (remarkIdx1 hK) (Or.inr rfl), mul_zero]
      · rw [hessianMatrix_remarkPhi hK t x p q, ite_eq_right (fun h ↦ hp0 h.1),
          ite_eq_right (fun h ↦ hp1 h.1),
          ite_eq_right (fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hp0 h1) (fun ⟨h1, _⟩ ↦ hp1 h1)), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum_eq :
      (∑ i : Fin K, spatialGrad (remarkPhi hK) t x i *
          Matrix.trace (hessianMatrix (remarkPhi hK) t x * stepSecondMoment i a)) =
        spatialGrad (remarkPhi hK) t x (remarkIdx0 hK) *
            Matrix.trace (hessianMatrix (remarkPhi hK) t x * stepSecondMoment (remarkIdx0 hK) a) +
          spatialGrad (remarkPhi hK) t x (remarkIdx1 hK) *
            Matrix.trace (hessianMatrix (remarkPhi hK) t x *
              stepSecondMoment (remarkIdx1 hK) a) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({remarkIdx0 hK, remarkIdx1 hK} : Finset (Fin K)))
      (fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [spatialGrad_remarkPhi hK t x i, ite_eq_right hi.1, ite_eq_right hi.2, zero_mul])]
    rw [Finset.sum_pair hi_ne]
  have hterm0_bd := remarkPhi_prod_grad0_hess11_abs_le hK t x
  have hterm1_bd := remarkPhi_prod_grad1_hess00_abs_le hK t x
  rw [deriv_remarkPhi hK t x, hsum_eq, htr0, htr1]
  have hm0 := stepSecondMoment_mem_unit a (remarkIdx0 hK) (remarkIdx1 hK) (remarkIdx1 hK)
  have hm1 := stepSecondMoment_mem_unit a (remarkIdx1 hK) (remarkIdx0 hK) (remarkIdx0 hK)
  have h0_le :
      spatialGrad (remarkPhi hK) t x (remarkIdx0 hK) *
        (hessianMatrix (remarkPhi hK) t x (remarkIdx1 hK) (remarkIdx1 hK) *
          stepSecondMoment (remarkIdx0 hK) a (remarkIdx1 hK) (remarkIdx1 hK)) ≤ 13 := by
    have h1 : (spatialGrad (remarkPhi hK) t x (remarkIdx0 hK) *
          hessianMatrix (remarkPhi hK) t x (remarkIdx1 hK) (remarkIdx1 hK)) *
          stepSecondMoment (remarkIdx0 hK) a (remarkIdx1 hK) (remarkIdx1 hK) ≤
        13 * stepSecondMoment (remarkIdx0 hK) a (remarkIdx1 hK) (remarkIdx1 hK) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hterm0_bd) hm0.1
    rw [← mul_assoc]
    exact h1.trans (mul_le_of_le_one_right (by norm_num) hm0.2)
  have h1_le :
      spatialGrad (remarkPhi hK) t x (remarkIdx1 hK) *
        (hessianMatrix (remarkPhi hK) t x (remarkIdx0 hK) (remarkIdx0 hK) *
          stepSecondMoment (remarkIdx1 hK) a (remarkIdx0 hK) (remarkIdx0 hK)) ≤ 13 := by
    have h1 : (spatialGrad (remarkPhi hK) t x (remarkIdx1 hK) *
          hessianMatrix (remarkPhi hK) t x (remarkIdx0 hK) (remarkIdx0 hK)) *
          stepSecondMoment (remarkIdx1 hK) a (remarkIdx0 hK) (remarkIdx0 hK) ≤
        13 * stepSecondMoment (remarkIdx1 hK) a (remarkIdx0 hK) (remarkIdx0 hK) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hterm1_bd) hm1.1
    rw [← mul_assoc]
    exact h1.trans (mul_le_of_le_one_right (by norm_num) hm1.2)
  have hsum := add_le_add h0_le h1_le
  linarith only [hsum]

private lemma remarkPhi_integrable {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (m' : P₂ K) :
    Integrable (remarkPhi hK t) ((m' : Prob K) : Meas K) ∧
    Integrable (fun x ↦ deriv (fun τ ↦ remarkPhi hK τ x) t) ((m' : Prob K) : Meas K) ∧
    (∀ i : Fin K, Integrable (fun x ↦ spatialGrad (remarkPhi hK) t x i)
      ((m' : Prob K) : Meas K)) ∧
    (∀ p q : Fin K, Integrable (fun x ↦ hessianMatrix (remarkPhi hK) t x p q)
      ((m' : Prob K) : Meas K)) := by
  obtain ⟨C, _, hbd⟩ := quadGrowth_remarkPhi hK t
  have hc2 := isWassersteinC2_remarkPhi hK t
  have hgrad_cont : Continuous (spatialGrad (remarkPhi hK) t) :=
    hc2.1.2.2.2.1.comp ((continuous_const (y := m')).prodMk continuous_id)
  have hhess_cont : Continuous (hessianMatrix (remarkPhi hK) t) :=
    hc2.2.2.1.comp ((continuous_const (y := m')).prodMk continuous_id)
  refine ⟨integrable_of_quad_growth m' (contDiff_remarkPhi_t hK t).continuous.aestronglyMeasurable
    (fun x ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd x).1), ?_,
    fun i ↦ integrable_of_quad_growth m'
      ((EuclideanSpace.proj i).continuous.comp hgrad_cont).aestronglyMeasurable
      (fun x ↦ ((Real.norm_eq_abs _).symm.trans_le
        (PiLp.norm_apply_le (spatialGrad (remarkPhi hK) t x) i)).trans
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (hbd x).1)),
    fun p q ↦ integrable_of_quad_growth m'
      ((continuous_apply_apply p q).comp hhess_cont).aestronglyMeasurable
      (fun x ↦ (hbd x).2.1 p q)⟩
  have hdt_meas : AEStronglyMeasurable (fun x ↦ deriv (fun τ ↦ remarkPhi hK τ x) t)
      ((m' : Prob K) : Meas K) := by
    simp_rw [deriv_remarkPhi hK t]
    exact continuous_const.aestronglyMeasurable
  exact integrable_of_quad_growth m' hdt_meas fun x ↦ (hbd x).2.2

private lemma remarkPhi_wasserstein_pde_pos {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    0 < (∫ x, deriv (fun τ ↦ remarkPhi hK τ x) t
        ∂((remarkWitnessMeasure hK : Prob K) : Meas K)) +
      pdeOperator (expectVec (spatialGrad (remarkPhi hK) t) (remarkWitnessMeasure hK : Prob K))
        0 (expectMatrix (hessianMatrix (remarkPhi hK) t) (remarkWitnessMeasure hK : Prob K)) ∧
    ∃ a : AdvDist K,
      0 < (∫ x, deriv (fun τ ↦ remarkPhi hK τ x) t
          ∂((remarkWitnessMeasure hK : Prob K) : Meas K)) +
        (1 / 2 : ℝ) * ∑ i : Fin K,
          (∫ x, spatialGrad (remarkPhi hK) t x i
            ∂((remarkWitnessMeasure hK : Prob K) : Meas K)) *
            Matrix.trace
              ((expectMatrix (hessianMatrix (remarkPhi hK) t)
                (remarkWitnessMeasure hK : Prob K)) *
                stepSecondMoment i a) := by
  have hi_ne : remarkIdx0 hK ≠ remarkIdx1 hK := remarkIdx0_ne_idx1 hK
  let x₁ := remarkX1 hK
  let x₂ := remarkX2 hK
  let m := remarkWitnessProb hK
  let a1 : AdvDist K := diracAdv ({remarkIdx1 hK} : Finset (Fin K))
  simp only [remarkWitnessMeasure_coe hK]
  have hint_m : ∀ f : E K → ℝ,
      ∫ x, f x ∂(m : Meas K) = (1 / 2 : ℝ) * f x₁ + (1 / 2 : ℝ) * f x₂ := fun f ↦ by
    have h1 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₁) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₂) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    change ∫ x, f x ∂(ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₁ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₂) = _
    rw [integral_add_measure h1 h2, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_ofReal (by norm_num)]
  have hx₁0 : x₁ (remarkIdx0 hK) = -1 := by
    dsimp only [x₁, remarkX1]
    rw [PiLp.smul_apply, smul_eq_mul, basisVec_apply, ite_eq_left rfl, mul_one]
  have hx₁1 : x₁ (remarkIdx1 hK) = 0 := by
    dsimp only [x₁, remarkX1]
    rw [PiLp.smul_apply, smul_eq_mul, basisVec_apply, ite_eq_right hi_ne.symm, mul_zero]
  have hx₂0 : x₂ (remarkIdx0 hK) = 8 := by
    dsimp only [x₂, remarkX2]
    rw [PiLp.smul_apply, smul_eq_mul, basisVec_apply, ite_eq_left rfl, mul_one]
  have hx₂1 : x₂ (remarkIdx1 hK) = 0 := by
    dsimp only [x₂, remarkX2]
    rw [PiLp.smul_apply, smul_eq_mul, basisVec_apply, ite_eq_right hi_ne.symm, mul_zero]
  have hdt_int : ∫ x, deriv (fun τ ↦ remarkPhi hK τ x) t ∂(m : Meas K) = -13 := by
    simp_rw [deriv_remarkPhi hK t]
    rw [hint_m]
    norm_num
  have hgrad_int_other : ∀ k : Fin K, k ≠ remarkIdx0 hK →
      ∫ x, spatialGrad (remarkPhi hK) t x k ∂(m : Meas K) = 0 := fun k hk0 ↦ by
    rw [hint_m]
    by_cases hk1 : k = remarkIdx1 hK
    · subst hk1
      simp_rw [spatialGrad_remarkPhi_1 hK t]
      rw [hx₁1, hx₂1]
      norm_num
    · have hk_zero : ∀ x : E K, spatialGrad (remarkPhi hK) t x k = 0 := fun x ↦ by
        rw [spatialGrad_remarkPhi hK t x k, ite_eq_right hk0, ite_eq_right hk1]
      simp_rw [hk_zero]
      norm_num
  have hexp_m1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp (-1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
      _ = Real.exp (-1) := by rw [sq, ← Real.exp_add]; norm_num
  have hexp_m64 : Real.exp (-64 : ℝ) ≤ 1 / 65536 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_sixteen_le
  have hexp_m81 : Real.exp (-81 : ℝ) ≤ 1 / 65536 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_neg_sixteen_le
  have hgrad_int0_ge : 49 ≤ ∫ x, spatialGrad (remarkPhi hK) t x (remarkIdx0 hK) ∂(m : Meas K) := by
    simp_rw [spatialGrad_remarkPhi_0 hK t]
    rw [hint_m, hx₁0, hx₁1, hx₂0, hx₂1]
    have hnorm1 : -(-1 : ℝ) ^ 2 = -1 := by norm_num
    have hnorm2 : -((-1 - 8 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = -81 := by norm_num
    have hnorm3 : -(8 : ℝ) ^ 2 = -64 := by norm_num
    have hnorm4 : -((8 - 8 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0 := by norm_num
    rw [hnorm1, hnorm2, hnorm3, hnorm4]
    linarith only [hexp_m1, hexp_m64, hexp_m81]
  have hH_int :
      ∀ p q : Fin K, Integrable (fun x ↦ hessianMatrix (remarkPhi hK) t x p q) (m : Meas K) :=
    fun p q ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top |>.add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have htr0_ge :
      1 ≤ Matrix.trace (expectMatrix (hessianMatrix (remarkPhi hK) t) m *
        stepSecondMoment (remarkIdx0 hK) a1) := by
    have hm_step : ∀ p q : Fin K,
        stepSecondMoment (remarkIdx0 hK) a1 p q =
          if p = remarkIdx1 hK ∧ q = remarkIdx1 hK then 1 else 0 := fun p q ↦ by
      rw [stepSecondMoment_apply, Finset.sum_eq_single ({remarkIdx1 hK} : Finset (Fin K))]
      · by_cases hp : p = remarkIdx1 hK <;> by_cases hq : q = remarkIdx1 hK <;>
          simp [a1, diracAdv_apply, hi_ne, hp, hq]
      · intro j _ hj; simp [a1, diracAdv_apply, hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [trace_expectMatrix_mul_stepSecondMoment hH_int (remarkIdx0 hK) a1]
    have htr_x : ∀ x : E K,
        Matrix.trace (hessianMatrix (remarkPhi hK) t x * stepSecondMoment (remarkIdx0 hK) a1) =
          hessianMatrix (remarkPhi hK) t x (remarkIdx1 hK) (remarkIdx1 hK) := fun x ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hm_step]
      rw [Finset.sum_eq_single (remarkIdx1 hK)]
      · rw [Finset.sum_eq_single (remarkIdx1 hK)]
        · simp
        · intro q _ hq1; simp [hq1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro p _ hp1
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hp1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [htr_x, hessianMatrix_remarkPhi_11 hK t]
    rw [hint_m, hx₁0, hx₁1, hx₂0, hx₂1]
    have h81 : -((-1 - 8 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = -81 := by norm_num
    have hzero : -((8 - 8 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0 := by norm_num
    have h0sq : (2 - 4 * (0 : ℝ) ^ 2) = 2 := by norm_num
    rw [h81, hzero, h0sq, Real.exp_zero]
    linarith [Real.exp_pos (-81 : ℝ)]
  have ha1_pos :
      0 < (∫ x, deriv (fun τ ↦ remarkPhi hK τ x) t ∂(m : Meas K)) +
        (1 / 2 : ℝ) * ∑ i : Fin K,
          (∫ x, spatialGrad (remarkPhi hK) t x i ∂(m : Meas K)) *
            Matrix.trace (expectMatrix (hessianMatrix (remarkPhi hK) t) m *
              stepSecondMoment i a1) := by
    have hsum_single :
        (∑ i : Fin K, (∫ x, spatialGrad (remarkPhi hK) t x i ∂(m : Meas K)) *
            Matrix.trace (expectMatrix (hessianMatrix (remarkPhi hK) t) m *
              stepSecondMoment i a1)) =
          (∫ x, spatialGrad (remarkPhi hK) t x (remarkIdx0 hK) ∂(m : Meas K)) *
            Matrix.trace (expectMatrix (hessianMatrix (remarkPhi hK) t) m *
              stepSecondMoment (remarkIdx0 hK) a1) := by
      rw [Finset.sum_eq_single (remarkIdx0 hK)]
      · intro i _ hi0; rw [hgrad_int_other i hi0, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hdt_int, hsum_single]
    nlinarith only [hgrad_int0_ge, htr0_ge]
  have hbdd :
      BddAbove (Set.range fun a : AdvDist K ↦
        ∑ i : Fin K, expectVec (spatialGrad (remarkPhi hK) t) m i *
          pdeGeneratorAt (0 : Mat K) (expectMatrix (hessianMatrix (remarkPhi hK) t) m) a i) := by
    let H := expectMatrix (hessianMatrix (remarkPhi hK) t) m
    refine ⟨∑ i : Fin K, |expectVec (spatialGrad (remarkPhi hK) t) m i| *
        ((1 / 2 : ℝ) * ((K : ℝ) ^ 2 * ∑ p : Fin K, ∑ q : Fin K, |H p q|)), ?_⟩
    rintro _ ⟨a, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pdeGeneratorAt_def]
    simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero, zero_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_trace_mul_stepSecondMoment_le H i a) (by norm_num))
      (abs_nonneg _)
  have hpde_pos :
      0 < (∫ x, deriv (fun τ ↦ remarkPhi hK τ x) t ∂(m : Meas K)) +
        pdeOperator (expectVec (spatialGrad (remarkPhi hK) t) m) 0
          (expectMatrix (hessianMatrix (remarkPhi hK) t) m) := by
    rw [pdeOperator_def]
    have hle_sup := le_ciSup hbdd a1
    have ha1_eq :
        (∑ i : Fin K, expectVec (spatialGrad (remarkPhi hK) t) m i *
            pdeGeneratorAt (0 : Mat K) (expectMatrix (hessianMatrix (remarkPhi hK) t) m) a1 i) =
          (1 / 2 : ℝ) * ∑ i : Fin K,
            (∫ x, spatialGrad (remarkPhi hK) t x i ∂(m : Meas K)) *
              Matrix.trace (expectMatrix (hessianMatrix (remarkPhi hK) t) m *
                stepSecondMoment i a1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pdeGeneratorAt_def, expectVec_apply]
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero, zero_add]
      ring
    linarith only [ha1_pos, hle_sup, ha1_eq]
  exact ⟨hpde_pos, a1, ha1_pos⟩

/-- Remark 4.1 (`BEZ_verification_sep1.tex` L627–634): smooth supersolutions of the nonlinear
Euclidean PDE `∂_t φ + (1/2) sup_a ∑_i ∂_{x^i} φ Tr(D²_{xx} φ M(i, a)) ≤ 0` do not in general
lift via `Φ(t, m) = ∫ φ(t, x) dm(x)` to supersolutions of the nonlinear Wasserstein PDE.
Explicit smooth witness for arbitrary `2 ≤ K`, valid for all
`t : ℝ`, with quadratic-growth bounds and `IsWassersteinC2` regularity on all of
$\mathcal{P}_2(\mathbb{R}^K)$. -/
theorem remark_nonlinear_pde_non_lift {K : ℕ} (hK : 2 ≤ K) :
    ∃ (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
      (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))),
      ContDiff ℝ ∞ (Function.uncurry φ) ∧
      (∀ t : ℝ, ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin K),
        |φ t x| + ‖spatialGrad φ t x‖ ≤ C * (1 + ‖x‖ ^ 2) ∧
        (∀ p q : Fin K, |hessianMatrix φ t x p q| ≤ C * (1 + ‖x‖ ^ 2)) ∧
        |deriv (fun τ ↦ φ τ x) t| ≤ C * (1 + ‖x‖ ^ 2)) ∧
      (∀ t : ℝ, IsWassersteinC2 (linearLiftFunctional φ t)
        (fun _ x ↦ φ t x) (fun _ x ↦ spatialGrad φ t x) (fun _ _ _ _ ↦ 0)
        (fun _ x ↦ hessianMatrix φ t x) (fun _ _ _ ↦ 0)) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin K)) (a : AdvDist K),
        deriv (fun τ ↦ φ τ x) t +
          (1 / 2 : ℝ) * ∑ i : Fin K, spatialGrad φ t x i *
            Matrix.trace (hessianMatrix φ t x * stepSecondMoment i a) ≤ 0) ∧
      (∀ (t : ℝ) (m' : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))),
        Integrable (φ t)
          ((m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K))) ∧
        Integrable (fun x ↦ deriv (fun τ ↦ φ τ x) t)
          ((m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K))) ∧
        (∀ i : Fin K, Integrable (fun x ↦ spatialGrad φ t x i)
          ((m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) ∧
        (∀ p q : Fin K, Integrable (fun x ↦ hessianMatrix φ t x p q)
          ((m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K))))) ∧
      ∀ t : ℝ,
        0 < (∫ x, deriv (fun τ ↦ φ τ x) t
            ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
              Measure (EuclideanSpace ℝ (Fin K)))) +
          pdeOperator (expectVec (spatialGrad φ t)
            (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))))
            0 (expectMatrix (hessianMatrix φ t)
              (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) ∧
        ∃ a : AdvDist K,
          0 < (∫ x, deriv (fun τ ↦ φ τ x) t
              ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
                Measure (EuclideanSpace ℝ (Fin K)))) +
            (1 / 2 : ℝ) * ∑ i : Fin K,
              (∫ x, spatialGrad φ t x i
                ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
                  Measure (EuclideanSpace ℝ (Fin K)))) *
                Matrix.trace
                  ((expectMatrix (hessianMatrix φ t)
                    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) *
                    stepSecondMoment i a) :=
  ⟨remarkPhi hK, remarkWitnessMeasure hK, contDiff_remarkPhi hK, quadGrowth_remarkPhi hK,
    isWassersteinC2_remarkPhi hK, remarkPhi_euclid_pde_nonpos hK, remarkPhi_integrable hK,
    remarkPhi_wasserstein_pde_pos hK⟩

end SupersolutionLift

end Papers.arxiv_2209_01256
