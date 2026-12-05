module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loc H. Nguyen, Huong T. Vu, "Reconstructing
   a space-dependent source term via the quasi-reversibility method", arXiv:2210.09112,
   https://arxiv.org/abs/2210.09112, DOI: https://doi.org/10.1090/conm/784/15755. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2210_09112.EllipticReduction
public import Papers.arxiv_2210_09112.SobolevHilbert

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quasi-Reversibility Method and Stability Convergence Estimate

Formalization of Section 4 (, lines 564--675) of Loc H. Nguyen and Huong T. T. Vu,
*Reconstructing a space-dependent source term via the quasi-reversibility method*
(`LocNguyenR1.tex`, arXiv:2210.09112), including:

* The weak coupled second-order elliptic differential operator
  $L(W) = \Delta W + \widetilde{A} W + \widetilde{\mathbf{B}} \cdot \nabla W$ with essentially
  bounded matrix coefficients, and its specialization to
  $\widetilde{A} = S^{-1} A$ and $\widetilde{\mathbf{B}} = S^{-1} \mathbf{B}$.
* The Tikhonov-regularized quasi-reversibility functional
  $J(W) = \|L(W)\|_{L^2(\Omega)^N}^2 + \epsilon \|W\|_{H^2(\Omega)^N}^2$, existence and uniqueness
  of its minimizer $W_{\min} \in H$ via Lax--Milgram (`IsCoercive.continuousLinearEquivOfBilin`),
  and the exact Euler--Lagrange quadratic expansion.
* **Theorem 4.1**: the Lipschitz-like stability and convergence estimate
  $\|W_{\min} - W^*\|_{H^1(\Omega)^N}^2 \le C (\delta^2 + \epsilon \|W^*\|_{H^2(\Omega)^N}^2)$
  for all $\epsilon > 0$ and $\delta \ge 0$, proved purely under standard Lean axioms from the
  global Carleman coercivity bound in `Papers.arxiv_2210_09112.CarlemanCoercivity`.

## Main declarations

* **Weak elliptic system operator**:
  * `Papers.arxiv_2210_09112.weakEllipticSystemOpL`,
    `Papers.arxiv_2210_09112.galerkinWeakEllipticOpL`,
    `Papers.arxiv_2210_09112.ae_sum_norm_sq_wkpWeakLaplacian_sub_weakEllipticSystemOpL_le`.
* **Quasi-reversibility functional and unique minimizer**:
  * `Papers.arxiv_2210_09112.quasiReversibilityFunctional`,
    `Papers.arxiv_2210_09112.quasiReversibilityFunctional_def`,
    `Papers.arxiv_2210_09112.norm_complexL2Vec_sq_eq_integral`,
    `Papers.arxiv_2210_09112.quasiReversibilityBilin`,
    `Papers.arxiv_2210_09112.isCoercive_quasiReversibilityBilin`,
    `Papers.arxiv_2210_09112.quasiReversibilityMinimizer`,
    `Papers.arxiv_2210_09112.quasiReversibilityMinimizer_mem_admissibleSet`,
    `Papers.arxiv_2210_09112.quasiReversibilityMinimizer_euler_lagrange`,
    `Papers.arxiv_2210_09112.quasiReversibilityFunctional_eq_minimizer_add`,
    `Papers.arxiv_2210_09112.exists_unique_quasiReversibilityMinimizer`.
* **Theorem 4.1 and non-vacuity witness**:
  * `Papers.arxiv_2210_09112.complexH2VecLowerOrder1`,
    `Papers.arxiv_2210_09112.quasiReversibility_stability_estimate`,
    `Papers.arxiv_2210_09112.theorem_main_quasiReversibility`,
    `Papers.arxiv_2210_09112.quasiReversibility_nonvacuity_witness`.

## Source correspondence

Corresponds to `LocNguyenR1.tex` (Section 4, lines 564--675):
* Section 4,  (lines 606--616): `W_star + E_err ∈ admissibleSet Ω N W_bg` and
  `‖E_err‖ ≤ δ`.
* Section 4, quasi-reversibility functional $J(W)$ (lines 642--645):
  `quasiReversibilityFunctional`, `norm_complexL2Vec_sq_eq_integral`.
* Section 4, Theorem 4.1 (, lines 657--665):
  `exists_unique_quasiReversibilityMinimizer`, `quasiReversibility_stability_estimate`,
  `theorem_main_quasiReversibility`.

## Formalization Notes

None. (Note: line 659 of `LocNguyenR1.tex` introduces the minimizer as $W_{\mathrm{min}}$ and
line 662 writes $W^\delta$ for the same minimizer; both refer to `quasiReversibilityMinimizer`.)
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Laplacian Matrix NNReal Topology

namespace Papers.arxiv_2210_09112

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  nlinarith [norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sub_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  nlinarith [norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]

/-! ### Section 2: Weak Second-Order Coupled Elliptic Differential Operator -/

section WeakEllipticOperator

private lemma memLp_bdd_mul_real {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {c : E → ℝ} (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, |c x| ≤ M) (g : Lp ℝ 2 μ) :
    MemLp (fun x ↦ c x * g x) 2 μ :=
  (((Lp.memLp g).const_smul M).norm).mono' (hc.mul (Lp.memLp g).aestronglyMeasurable) (by
    filter_upwards [hM] with x hx
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg hM_nonneg]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private def mulLpRealL {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (c : E → ℝ) (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, |c x| ≤ M) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_bdd_mul_real hc hM_nonneg hM g).toLp (fun x ↦ c x * g x)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_bdd_mul_real hc hM_nonneg hM (g₁ + g₂)).coeFn_toLp,
          (memLp_bdd_mul_real hc hM_nonneg hM g₁).coeFn_toLp,
          (memLp_bdd_mul_real hc hM_nonneg hM g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add ((memLp_bdd_mul_real hc hM_nonneg hM g₁).toLp _)
            ((memLp_bdd_mul_real hc hM_nonneg hM g₂).toLp _)] with x h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, mul_add]
      map_smul' := fun r g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_bdd_mul_real hc hM_nonneg hM (r • g)).coeFn_toLp,
          (memLp_bdd_mul_real hc hM_nonneg hM g).coeFn_toLp,
          Lp.coeFn_smul r g,
          Lp.coeFn_smul r ((memLp_bdd_mul_real hc hM_nonneg hM g).toLp _)] with x hrg hg hs1 hs2
        simp only [RingHom.id_apply]
        rw [hrg, hs2, Pi.smul_apply, hg, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    M
    fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (Lp.norm_toLp _ _).trans_le ?_
      have hpoint : ∀ᵐ x ∂μ, ‖c x * g x‖ ≤ M * ‖g x‖ := by
        filter_upwards [hM] with x hx
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hc.mul (Lp.memLp g).aestronglyMeasurable) hpoint 2
      rw [Lp.norm_def]
      calc (eLpNorm (fun x ↦ c x * g x) 2 μ).toReal
          = (eLpNorm (c * (g : E → ℝ)) 2 μ).toReal := rfl
        _ ≤ (ENNReal.ofReal M * eLpNorm (g : E → ℝ) 2 μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle
        _ = M * (eLpNorm (g : E → ℝ) 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nonneg]

private lemma mulLpRealL_apply_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (c : E → ℝ) (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, |c x| ≤ M) (g : Lp ℝ 2 μ) :
    (mulLpRealL c hc hM_nonneg hM g : E → ℝ) =ᵐ[μ] fun x ↦ c x * g x :=
  (memLp_bdd_mul_real hc hM_nonneg hM g).coeFn_toLp

private def complexScalarEntryL {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (α : E → ℂ) (hα : AEStronglyMeasurable α μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, ‖α x‖ ≤ M) (j k : Fin 2) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  have hre_m : AEStronglyMeasurable (fun x ↦ (α x).re) μ :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable hα
  have him_m : AEStronglyMeasurable (fun x ↦ (α x).im) μ :=
    Complex.imCLM.continuous.comp_aestronglyMeasurable hα
  have hre_b : ∀ᵐ x ∂μ, |(α x).re| ≤ M := by
    filter_upwards [hM] with x hx
    exact (Complex.abs_re_le_norm (α x)).trans hx
  have him_b : ∀ᵐ x ∂μ, |(α x).im| ≤ M := by
    filter_upwards [hM] with x hx
    exact (Complex.abs_im_le_norm (α x)).trans hx
  if j = 0 then
    if k = 0 then mulLpRealL (fun x ↦ (α x).re) hre_m hM_nonneg hre_b
    else -mulLpRealL (fun x ↦ (α x).im) him_m hM_nonneg him_b
  else
    if k = 0 then mulLpRealL (fun x ↦ (α x).im) him_m hM_nonneg him_b
    else mulLpRealL (fun x ↦ (α x).re) hre_m hM_nonneg hre_b

private lemma complexScalarEntryL_zero_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (α : E → ℂ) (hα : AEStronglyMeasurable α μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, ‖α x‖ ≤ M) (g₀ g₁ : Lp ℝ 2 μ) :
    ((complexScalarEntryL α hα hM_nonneg hM 0 0 g₀ +
        complexScalarEntryL α hα hM_nonneg hM 0 1 g₁ : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
      fun x ↦ (α x).re * g₀ x - (α x).im * g₁ x := by
  have hre_m : AEStronglyMeasurable (fun x ↦ (α x).re) μ :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable hα
  have him_m : AEStronglyMeasurable (fun x ↦ (α x).im) μ :=
    Complex.imCLM.continuous.comp_aestronglyMeasurable hα
  have hre_b : ∀ᵐ x ∂μ, |(α x).re| ≤ M :=
    hM.mono fun x hx ↦ (Complex.abs_re_le_norm (α x)).trans hx
  have him_b : ∀ᵐ x ∂μ, |(α x).im| ≤ M :=
    hM.mono fun x hx ↦ (Complex.abs_im_le_norm (α x)).trans hx
  have h00 : complexScalarEntryL α hα hM_nonneg hM 0 0 =
      mulLpRealL (fun x ↦ (α x).re) hre_m hM_nonneg hre_b := rfl
  have h01 : complexScalarEntryL α hα hM_nonneg hM 0 1 =
      -mulLpRealL (fun x ↦ (α x).im) him_m hM_nonneg him_b := rfl
  rw [h00, h01, neg_apply]
  filter_upwards [Lp.coeFn_add (mulLpRealL (fun x ↦ (α x).re) hre_m hM_nonneg hre_b g₀)
      (-mulLpRealL (fun x ↦ (α x).im) him_m hM_nonneg him_b g₁),
    Lp.coeFn_neg (mulLpRealL (fun x ↦ (α x).im) him_m hM_nonneg him_b g₁),
    mulLpRealL_apply_ae (fun x ↦ (α x).re) hre_m hM_nonneg hre_b g₀,
    mulLpRealL_apply_ae (fun x ↦ (α x).im) him_m hM_nonneg him_b g₁] with x ha hn hr hi
  rw [ha, Pi.add_apply, hn, Pi.neg_apply, hr, hi]
  ring

private lemma complexScalarEntryL_one_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (α : E → ℂ) (hα : AEStronglyMeasurable α μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, ‖α x‖ ≤ M) (g₀ g₁ : Lp ℝ 2 μ) :
    ((complexScalarEntryL α hα hM_nonneg hM 1 0 g₀ +
        complexScalarEntryL α hα hM_nonneg hM 1 1 g₁ : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
      fun x ↦ (α x).im * g₀ x + (α x).re * g₁ x := by
  have hre_m : AEStronglyMeasurable (fun x ↦ (α x).re) μ :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable hα
  have him_m : AEStronglyMeasurable (fun x ↦ (α x).im) μ :=
    Complex.imCLM.continuous.comp_aestronglyMeasurable hα
  have hre_b : ∀ᵐ x ∂μ, |(α x).re| ≤ M :=
    hM.mono fun x hx ↦ (Complex.abs_re_le_norm (α x)).trans hx
  have him_b : ∀ᵐ x ∂μ, |(α x).im| ≤ M :=
    hM.mono fun x hx ↦ (Complex.abs_im_le_norm (α x)).trans hx
  have h10 : complexScalarEntryL α hα hM_nonneg hM 1 0 =
      mulLpRealL (fun x ↦ (α x).im) him_m hM_nonneg him_b := rfl
  have h11 : complexScalarEntryL α hα hM_nonneg hM 1 1 =
      mulLpRealL (fun x ↦ (α x).re) hre_m hM_nonneg hre_b := rfl
  rw [h10, h11]
  filter_upwards [Lp.coeFn_add (mulLpRealL (fun x ↦ (α x).im) him_m hM_nonneg him_b g₀)
      (mulLpRealL (fun x ↦ (α x).re) hre_m hM_nonneg hre_b g₁),
    mulLpRealL_apply_ae (fun x ↦ (α x).im) him_m hM_nonneg him_b g₀,
    mulLpRealL_apply_ae (fun x ↦ (α x).re) hre_m hM_nonneg hre_b g₁] with x ha hi hr
  rw [ha, Pi.add_apply, hi, hr]

private def coordH2L {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (n : Fin N) (k : Fin 2) :
    ComplexH2Vec Ω N →L[ℝ] TauCeti.Wkp volume Ω 2 2 :=
  (h2HilbertEquivWkp Ω).toContinuousLinearMap.comp
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ H2Hilbert Ω) k).comp
      (PiLp.proj 2 (fun _ : Fin N ↦ ComplexH2 Ω) n))

private def weakEllipticComponentL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (B_tilde : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hA_meas : ∀ m n, AEStronglyMeasurable (fun x ↦ A_tilde x m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖A_tilde x m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable (fun x ↦ B_tilde x i m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖B_tilde x i m n‖ ≤ M_B)
    (m : Fin N) (j : Fin 2) :
    ComplexH2Vec Ω N →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (wkpWeakLaplacianL Ω 2).comp (coordH2L Ω N m j) +
    (∑ n : Fin N, ∑ k : Fin 2,
      ((complexScalarEntryL (fun x ↦ A_tilde x m n) (hA_meas m n) hMA_nonneg
          (hA_bdd.mono fun _ hx ↦ hx m n) j k).comp
        (TauCeti.Wkp.valueL 2)).comp (coordH2L Ω N n k)) +
    (∑ i : Fin d, ∑ n : Fin N, ∑ k : Fin 2,
      ((complexScalarEntryL (fun x ↦ B_tilde x i m n) (hB_meas i m n) hMB_nonneg
          (hB_bdd.mono fun _ hx ↦ hx i m n) j k).comp
        ((w1pPartialDerivL i).comp (TauCeti.Wkp.firstOrderL 1))).comp (coordH2L Ω N n k))

/-- Bounded linear second-order coupled elliptic differential operator
$L(W) = \Delta W + \widetilde{A} W + \widetilde{\mathbf{B}} \cdot \nabla W :
H^2(\Omega; \mathbb{C})^N \toL[\mathbb{R}] L^2(\Omega; \mathbb{C})^N$. -/
def weakEllipticSystemOpL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (B_tilde : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hA_meas : ∀ m n, AEStronglyMeasurable (fun x ↦ A_tilde x m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖A_tilde x m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable (fun x ↦ B_tilde x i m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖B_tilde x i m n‖ ≤ M_B) :
    ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N :=
  let comp (m : Fin N) (j : Fin 2) :=
    weakEllipticComponentL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
      hB_meas hMB_nonneg hB_bdd m j
  LinearMap.mkContinuous
    { toFun := fun W ↦ WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun j ↦ comp m j W
      map_add' := fun U V ↦ PiLp.ext fun m ↦ PiLp.ext fun j ↦ map_add (comp m j) U V
      map_smul' := fun c U ↦ PiLp.ext fun m ↦ PiLp.ext fun j ↦ map_smul (comp m j) c U }
    (Real.sqrt (∑ m : Fin N, ∑ j : Fin 2, ‖comp m j‖ ^ 2))
    fun W ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_sq_le_sq ?_ (by positivity)
      calc ‖(WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun j ↦ comp m j W : ComplexL2Vec Ω N)‖ ^ 2
          = ∑ m : Fin N, ∑ j : Fin 2, ‖comp m j W‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [PiLp.norm_sq_eq_of_L2]
        _ ≤ ∑ m : Fin N, ∑ j : Fin 2, (‖comp m j‖ * ‖W‖) ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) ((comp m j).le_opNorm W) 2
        _ = (Real.sqrt (∑ m : Fin N, ∑ j : Fin 2, ‖comp m j‖ ^ 2) * ‖W‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            simp_rw [mul_pow, ← Finset.sum_mul]

private lemma weakEllipticSystemOpL_apply_coord {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (B_tilde : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hA_meas : ∀ m n, AEStronglyMeasurable (fun x ↦ A_tilde x m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖A_tilde x m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable (fun x ↦ B_tilde x i m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖B_tilde x i m n‖ ≤ M_B)
    (W : ComplexH2Vec Ω N) (m : Fin N) (j : Fin 2) :
    weakEllipticSystemOpL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
        hB_meas hMB_nonneg hB_bdd W m j =
      weakEllipticComponentL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
        hB_meas hMB_nonneg hB_bdd m j W :=
  rfl

/-- Galerkin weak elliptic differential operator: specialization of
`weakEllipticSystemOpL` to $\widetilde{A}(x) = S^{-1} A(x)$ and
$\widetilde{\mathbf{B}}(x) = S^{-1} \mathbf{B}(x)$ constructed from the Klibanov derivative matrix
$S$ and Galerkin coefficient matrices $A(x), \mathbf{B}(x)$ in `EllipticReduction`. -/
@[expose] def galerkinWeakEllipticOpL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (a b k : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (hA_meas : ∀ m n, AEStronglyMeasurable
      (fun x ↦ ((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinZeroOrderMatrix a b k c₀ u₀ N x) m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinZeroOrderMatrix a b k c₀ u₀ N x) m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable
      (fun x ↦ ((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinFirstOrderMatrix a b u₀ N x i) m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinFirstOrderMatrix a b u₀ N x i) m n‖ ≤ M_B) :
    ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N :=
  weakEllipticSystemOpL Ω N
    (fun x ↦ (klibanovDerivMatrixComplex a b N)⁻¹ * galerkinZeroOrderMatrix a b k c₀ u₀ N x)
    (fun x i ↦ (klibanovDerivMatrixComplex a b N)⁻¹ * galerkinFirstOrderMatrix a b u₀ N x i)
    hA_meas hMA_nonneg hA_bdd hB_meas hMB_nonneg hB_bdd

/-- Definitional unfolding of `galerkinWeakEllipticOpL`. -/
theorem galerkinWeakEllipticOpL_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (a b k : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (hA_meas : ∀ m n, AEStronglyMeasurable
      (fun x ↦ ((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinZeroOrderMatrix a b k c₀ u₀ N x) m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinZeroOrderMatrix a b k c₀ u₀ N x) m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable
      (fun x ↦ ((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinFirstOrderMatrix a b u₀ N x i) m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinFirstOrderMatrix a b u₀ N x i) m n‖ ≤ M_B) :
    galerkinWeakEllipticOpL Ω a b k c₀ u₀ N
      hA_meas hMA_nonneg hA_bdd hB_meas hMB_nonneg hB_bdd =
    weakEllipticSystemOpL Ω N
      (fun x ↦ (klibanovDerivMatrixComplex a b N)⁻¹ * galerkinZeroOrderMatrix a b k c₀ u₀ N x)
      (fun x i ↦ (klibanovDerivMatrixComplex a b N)⁻¹ * galerkinFirstOrderMatrix a b u₀ N x i)
      hA_meas hMA_nonneg hA_bdd hB_meas hMB_nonneg hB_bdd :=
  rfl

private lemma complex_mul_norm_sq_add {N : ℕ} (α : Fin N → ℂ) (z : Fin N → ℂ) {M : ℝ}
    (hα : ∀ n, ‖α n‖ ≤ M) :
    ‖∑ n : Fin N, α n * z n‖ ^ 2 ≤ (N : ℝ) * M ^ 2 * ∑ n : Fin N, ‖z n‖ ^ 2 := by
  have h1 : ‖∑ n : Fin N, α n * z n‖ ≤ ∑ n : Fin N, M * ‖z n‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hα n) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ M) (fun n ↦ ‖z n‖)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcs
  have hsq : ‖∑ n : Fin N, α n * z n‖ ^ 2 ≤ (∑ n : Fin N, M * ‖z n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg M, Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) ↦ sq_nonneg ‖z n‖]

private lemma complex_mul_norm_sq_double_add {d N : ℕ} (β : Fin d → Fin N → ℂ)
    (g : Fin d → Fin N → ℂ) {M : ℝ} (hβ : ∀ i n, ‖β i n‖ ≤ M) :
    ‖∑ i : Fin d, ∑ n : Fin N, β i n * g i n‖ ^ 2 ≤
      (d : ℝ) * (N : ℝ) * M ^ 2 * ∑ i : Fin d, ∑ n : Fin N, ‖g i n‖ ^ 2 := by
  have h1 : ‖∑ p : Fin d × Fin N, β p.1 p.2 * g p.1 p.2‖ ≤
      ∑ p : Fin d × Fin N, M * ‖g p.1 p.2‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hβ p.1 p.2) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin N))
    (fun _ ↦ M) (fun p ↦ ‖g p.1 p.2‖)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at hcs
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hsq : ‖∑ p : Fin d × Fin N, β p.1 p.2 * g p.1 p.2‖ ^ 2 ≤
      (∑ p : Fin d × Fin N, M * ‖g p.1 p.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hnonneg : 0 ≤ ∑ p : Fin d × Fin N, ‖g p.1 p.2‖ ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖g p.1 p.2‖
  nlinarith [sq_nonneg M]

private lemma sum_w1pPartialDeriv_sq_eq_norm_iteratedGradient_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.Wkp volume Ω 2 2) :
    (fun x ↦ ∑ i : Fin d, (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 u) x) ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let w1 : W1p volume Ω 2 := TauCeti.Wkp.firstOrder 1 u
  have hpart : ∀ i : Fin d,
      (w1pPartialDerivL i w1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
        fun x ↦ ⟪W1p.gradient w1 x, EuclideanSpace.single i 1⟫_ℝ :=
    fun i ↦ w1pPartialDerivL_apply_ae i w1
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin d,
      w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 u) x =
        ⟪W1p.gradient w1 x, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ := by
    filter_upwards [ae_all_iff.mpr hpart] with x hx i
    have h1 : w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 u) x =
        w1pPartialDerivL i w1 x := by
      rw [TauCeti.Wkp.firstOrderL_apply]
    rw [h1, hx i, EuclideanSpace.basisFun_apply]
  have hlo : TauCeti.Wkp.lowerOrder 1 u = w1 := by
    dsimp only [w1]
    rw [TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.firstOrder_zero]
  have hg : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) =
      W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) :=
    TauCeti.Wkp.iteratedGradient_zero (TauCeti.Wkp.lowerOrder 1 u)
  filter_upwards [hall] with x hx
  rw [hg, hlo, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_right (W1p.gradient w1 x)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, real_inner_comm]

private lemma lp_coeFn_finset_sum {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, hx]
    rfl
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    simp only [Finset.sum_insert ha]
    rw [hadd, Pi.add_apply, hsum]

private lemma complexScalarEntryL_pair_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (α : E → ℂ) (hα : AEStronglyMeasurable α μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, ‖α x‖ ≤ M) (g : Fin 2 → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ,
      (((∑ k : Fin 2, complexScalarEntryL α hα hM_nonneg hM 0 k (g k) : Lp ℝ 2 μ) : E → ℝ) x : ℂ) +
        Complex.I * (((∑ k : Fin 2, complexScalarEntryL α hα hM_nonneg hM 1 k (g k) : Lp ℝ 2 μ) :
          E → ℝ) x : ℂ) =
      α x * ((g 0 x : ℂ) + Complex.I * (g 1 x : ℂ)) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  filter_upwards [complexScalarEntryL_zero_ae α hα hM_nonneg hM (g 0) (g 1),
    complexScalarEntryL_one_ae α hα hM_nonneg hM (g 0) (g 1)] with x hz0 hz1
  rw [hz0, hz1]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring

private lemma weakEllipticComponentL_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (B_tilde : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hA_meas : ∀ m n, AEStronglyMeasurable (fun x ↦ A_tilde x m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖A_tilde x m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable (fun x ↦ B_tilde x i m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖B_tilde x i m n‖ ≤ M_B)
    (m : Fin N) (j : Fin 2) (W : ComplexH2Vec Ω N) :
    weakEllipticComponentL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
        hB_meas hMB_nonneg hB_bdd m j W =
      wkpWeakLaplacian (coordH2L Ω N m j W) +
        (∑ n : Fin N, ∑ k : Fin 2,
          complexScalarEntryL (fun x ↦ A_tilde x m n) (hA_meas m n) hMA_nonneg
            (hA_bdd.mono fun _ hx ↦ hx m n) j k
            (TauCeti.Wkp.valueL 2 (coordH2L Ω N n k W))) +
        (∑ i : Fin d, ∑ n : Fin N, ∑ k : Fin 2,
          complexScalarEntryL (fun x ↦ B_tilde x i m n) (hB_meas i m n) hMB_nonneg
            (hB_bdd.mono fun _ hx ↦ hx i m n) j k
            (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (coordH2L Ω N n k W)))) := by
  simp only [weakEllipticComponentL, add_apply, sum_apply, ContinuousLinearMap.comp_apply]
  rw [TauCeti.PDE.wkpWeakLaplacianL_apply]

private lemma weakEllipticSystemOpL_complex_residual_ae {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (B_tilde : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hA_meas : ∀ m n, AEStronglyMeasurable (fun x ↦ A_tilde x m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖A_tilde x m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable (fun x ↦ B_tilde x i m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖B_tilde x i m n‖ ≤ M_B)
    (U : ComplexH02Vec Ω N) :
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    let W : ComplexH2Vec Ω N := (complexH02VecToSubmodule Ω N U : ComplexH2Vec Ω N)
    let L := weakEllipticSystemOpL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
      hB_meas hMB_nonneg hB_bdd
    ∀ᵐ x ∂μ, ∀ m : Fin N,
      ((L W m 0 x - wkpWeakLaplacian (U m 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
        Complex.I * ((L W m 1 x - wkpWeakLaplacian (U m 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) =
      (∑ n : Fin N, A_tilde x m n *
        (((TauCeti.Wkp.value 2 (U n 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
          Complex.I * ((TauCeti.Wkp.value 2 (U n 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ))) +
      (∑ i : Fin d, ∑ n : Fin N, B_tilde x i m n *
        (((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
          Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ))) := by
  intro μ W L
  refine ae_all_iff.mpr fun m ↦ ?_
  let fA : Fin 2 → Fin N → Lp ℝ 2 μ := fun j n ↦ ∑ k : Fin 2,
    complexScalarEntryL (fun y ↦ A_tilde y m n) (hA_meas m n) hMA_nonneg
      (hA_bdd.mono fun _ hx ↦ hx m n) j k
      (TauCeti.Wkp.valueL 2 (U n k : TauCeti.Wkp volume Ω 2 2))
  let fB : Fin 2 → Fin d → Fin N → Lp ℝ 2 μ := fun j i n ↦ ∑ k : Fin 2,
    complexScalarEntryL (fun y ↦ B_tilde y i m n) (hB_meas i m n) hMB_nonneg
      (hB_bdd.mono fun _ hx ↦ hx i m n) j k
      (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n k : TauCeti.Wkp volume Ω 2 2)))
  have hL_eq : ∀ j : Fin 2,
      L W m j = wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) +
        (∑ n : Fin N, fA j n) + (∑ i : Fin d, ∑ n : Fin N, fB j i n) := by
    intro j
    dsimp only [L]
    rw [weakEllipticSystemOpL_apply_coord, weakEllipticComponentL_apply]
    have hcoord : ∀ (n : Fin N) (k : Fin 2),
        coordH2L Ω N n k W = (U n k : TauCeti.Wkp volume Ω 2 2) := fun n k ↦
      coe_complexH02VecToSubmodule_apply U n k
    simp_rw [hcoord]
    rfl
  have hfA_ae : ∀ᵐ x ∂μ, ∀ n : Fin N,
      (fA 0 n x : ℂ) + Complex.I * (fA 1 n x : ℂ) =
      A_tilde x m n *
        (((TauCeti.Wkp.valueL 2 (U n 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
          Complex.I * ((TauCeti.Wkp.valueL 2 (U n 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ)) :=
    ae_all_iff.mpr fun n ↦ complexScalarEntryL_pair_ae (fun y ↦ A_tilde y m n) (hA_meas m n)
      hMA_nonneg (hA_bdd.mono fun _ hx ↦ hx m n)
      (fun k ↦ TauCeti.Wkp.valueL 2 (U n k : TauCeti.Wkp volume Ω 2 2))
  have hfB_ae : ∀ᵐ x ∂μ, ∀ (i : Fin d) (n : Fin N),
      (fB 0 i n x : ℂ) + Complex.I * (fB 1 i n x : ℂ) =
      B_tilde x i m n *
        (((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
          Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun n ↦
      complexScalarEntryL_pair_ae (fun y ↦ B_tilde y i m n) (hB_meas i m n)
        hMB_nonneg (hB_bdd.mono fun _ hx ↦ hx i m n)
        (fun k ↦ w1pPartialDerivL i
          (TauCeti.Wkp.firstOrderL 1 (U n k : TauCeti.Wkp volume Ω 2 2)))
  filter_upwards [Lp.coeFn_add (wkpWeakLaplacian (U m 0 : TauCeti.Wkp volume Ω 2 2) +
      ∑ n : Fin N, fA 0 n) (∑ i : Fin d, ∑ n : Fin N, fB 0 i n),
    Lp.coeFn_add (wkpWeakLaplacian (U m 0 : TauCeti.Wkp volume Ω 2 2)) (∑ n : Fin N, fA 0 n),
    Lp.coeFn_add (wkpWeakLaplacian (U m 1 : TauCeti.Wkp volume Ω 2 2) +
      ∑ n : Fin N, fA 1 n) (∑ i : Fin d, ∑ n : Fin N, fB 1 i n),
    Lp.coeFn_add (wkpWeakLaplacian (U m 1 : TauCeti.Wkp volume Ω 2 2)) (∑ n : Fin N, fA 1 n),
    lp_coeFn_finset_sum Finset.univ (fA 0),
    lp_coeFn_finset_sum Finset.univ (fA 1),
    lp_coeFn_finset_sum Finset.univ (fun i ↦ ∑ n : Fin N, fB 0 i n),
    lp_coeFn_finset_sum Finset.univ (fun i ↦ ∑ n : Fin N, fB 1 i n),
    ae_all_iff.mpr fun i ↦ lp_coeFn_finset_sum Finset.univ (fB 0 i),
    ae_all_iff.mpr fun i ↦ lp_coeFn_finset_sum Finset.univ (fB 1 i),
    hfA_ae, hfB_ae]
    with x h0ab h0a h1ab h1a hsA0 hsA1 hsB0 hsB1 hsBi0 hsBi1 hAx hBx
  have hL0x : L W m 0 x - wkpWeakLaplacian (U m 0 : TauCeti.Wkp volume Ω 2 2) x =
      (∑ n : Fin N, fA 0 n) x + (∑ i : Fin d, ∑ n : Fin N, fB 0 i n) x := by
    rw [hL_eq 0, h0ab, Pi.add_apply, h0a, Pi.add_apply]
    ring
  have hL1x : L W m 1 x - wkpWeakLaplacian (U m 1 : TauCeti.Wkp volume Ω 2 2) x =
      (∑ n : Fin N, fA 1 n) x + (∑ i : Fin d, ∑ n : Fin N, fB 1 i n) x := by
    rw [hL_eq 1, h1ab, Pi.add_apply, h1a, Pi.add_apply]
    ring
  have htermA : ∀ n : Fin N,
      (fA 0 n x : ℂ) + Complex.I * (fA 1 n x : ℂ) =
      A_tilde x m n *
        (((TauCeti.Wkp.value 2 (U n 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
          Complex.I * ((TauCeti.Wkp.value 2 (U n 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ)) := by
    intro n
    rw [hAx n, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
  have htermB_outer : ∀ i : Fin d,
      ((∑ n : Fin N, fB 0 i n) x : ℂ) + Complex.I * ((∑ n : Fin N, fB 1 i n) x : ℂ) =
      ∑ n : Fin N, B_tilde x i m n *
        (((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
          Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ)) := by
    intro i
    rw [hsBi0 i, hsBi1 i]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hBx i]
  calc ((L W m 0 x - wkpWeakLaplacian (U m 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
        Complex.I *
          ((L W m 1 x - wkpWeakLaplacian (U m 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ)
      = (((∑ n : Fin N, fA 0 n) x + (∑ i : Fin d, ∑ n : Fin N, fB 0 i n) x : ℝ) : ℂ) +
          Complex.I * (((∑ n : Fin N, fA 1 n) x +
            (∑ i : Fin d, ∑ n : Fin N, fB 1 i n) x : ℝ) : ℂ) := by
        rw [hL0x, hL1x]
    _ = ((∑ n : Fin N, fA 0 n x + ∑ i : Fin d, (∑ n : Fin N, fB 0 i n) x : ℝ) : ℂ) +
          Complex.I * ((∑ n : Fin N, fA 1 n x +
            ∑ i : Fin d, (∑ n : Fin N, fB 1 i n) x : ℝ) : ℂ) := by
        rw [hsA0, hsA1, hsB0, hsB1]
    _ = ((∑ n : Fin N, (fA 0 n x : ℂ)) + (∑ n : Fin N, Complex.I * (fA 1 n x : ℂ))) +
          ((∑ i : Fin d, ((∑ n : Fin N, fB 0 i n) x : ℂ)) +
            (∑ i : Fin d, Complex.I * ((∑ n : Fin N, fB 1 i n) x : ℂ))) := by
        push_cast
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        ring
    _ = (∑ n : Fin N, ((fA 0 n x : ℂ) + Complex.I * (fA 1 n x : ℂ))) +
          (∑ i : Fin d, (((∑ n : Fin N, fB 0 i n) x : ℂ) +
            Complex.I * ((∑ n : Fin N, fB 1 i n) x : ℂ))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = _ := by
        simp_rw [htermA, htermB_outer]

private lemma norm_ofReal_add_I_mul_ofReal_sq (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma norm_ofReal_add_I_mul_ofReal_sq_norm (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact norm_ofReal_add_I_mul_ofReal_sq a b

private lemma norm_sub_sq_add_norm_sub_sq_eq (w₀ l₀ w₁ l₁ : ℝ) :
    ‖w₀ - l₀‖ ^ 2 + ‖w₁ - l₁‖ ^ 2 =
      ‖((l₀ - w₀ : ℝ) : ℂ) + Complex.I * ((l₁ - w₁ : ℝ) : ℂ)‖ ^ 2 := by
  rw [norm_sub_rev w₀ l₀, norm_sub_rev w₁ l₁, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact (norm_ofReal_add_I_mul_ofReal_sq (l₀ - w₀) (l₁ - w₁)).symm

/-- Pointwise almost-everywhere lower-order residual estimate for `weakEllipticSystemOpL` on
$H_0^2(\Omega; \mathbb{C})^N$, supplying the exact hypothesis of
`exists_complexCarlemanCoercivityConst_of_isBounded`. -/
theorem ae_sum_norm_sq_wkpWeakLaplacian_sub_weakEllipticSystemOpL_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (B_tilde : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hA_meas : ∀ m n, AEStronglyMeasurable (fun x ↦ A_tilde x m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖A_tilde x m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable (fun x ↦ B_tilde x i m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖B_tilde x i m n‖ ≤ M_B)
    (U : ComplexH02Vec Ω N) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ m : Fin N, ∑ j : Fin 2,
          ‖wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x -
            weakEllipticSystemOpL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
              hB_meas hMB_nonneg hB_bdd
              (complexH02VecToSubmodule Ω N U : ComplexH2Vec Ω N) m j x‖ ^ 2 ≤
        (Real.sqrt 2 * (N : ℝ) * M_A) ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
          ‖TauCeti.Wkp.value 2 (U m j : TauCeti.Wkp volume Ω 2 2) x‖ ^ 2 +
        (Real.sqrt (2 * (d : ℝ)) * (N : ℝ) * M_B) ^ 2 * ∑ m : Fin N, ∑ j : Fin 2,
          ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (U m j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let W : ComplexH2Vec Ω N := (complexH02VecToSubmodule Ω N U : ComplexH2Vec Ω N)
  let L := weakEllipticSystemOpL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
    hB_meas hMB_nonneg hB_bdd
  have hgrad_ae : ∀ᵐ x ∂μ, ∀ (n : Fin N) (k : Fin 2),
      ∑ i : Fin d, (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n k :
        TauCeti.Wkp volume Ω 2 2)) x) ^ 2 =
      ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (U n k :
        TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      sum_w1pPartialDeriv_sq_eq_norm_iteratedGradient_sq (U n k : TauCeti.Wkp volume Ω 2 2)
  have hcomp_ae := weakEllipticSystemOpL_complex_residual_ae Ω N A_tilde B_tilde
    hA_meas hMA_nonneg hA_bdd hB_meas hMB_nonneg hB_bdd U
  filter_upwards [hA_bdd, hB_bdd, hgrad_ae, hcomp_ae] with x hAx hBx hgx hcx
  have hnorm_pair : ∀ m : Fin N,
      (∑ j : Fin 2, ‖wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x - L W m j x‖ ^ 2) =
      ‖((L W m 0 x - wkpWeakLaplacian (U m 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
        Complex.I * ((L W m 1 x - wkpWeakLaplacian (U m 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ)‖ ^
          2 := by
    intro m
    rw [Fin.sum_univ_two]
    exact norm_sub_sq_add_norm_sub_sq_eq _ _ _ _
  have hterm_m : ∀ m : Fin N,
      (∑ j : Fin 2, ‖wkpWeakLaplacian (U m j : TauCeti.Wkp volume Ω 2 2) x - L W m j x‖ ^ 2) ≤
      2 * ((N : ℝ) * M_A ^ 2 * ∑ n : Fin N, ∑ j : Fin 2,
        ‖TauCeti.Wkp.value 2 (U n j : TauCeti.Wkp volume Ω 2 2) x‖ ^ 2) +
      2 * ((d : ℝ) * (N : ℝ) * M_B ^ 2 * ∑ n : Fin N, ∑ j : Fin 2,
        ‖TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (U n j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2) := by
    intro m
    rw [hnorm_pair m, hcx m]
    have htri := norm_add_sq_le_two_mul
      (∑ n : Fin N, A_tilde x m n *
        (((TauCeti.Wkp.value 2 (U n 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
          Complex.I * ((TauCeti.Wkp.value 2 (U n 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ)))
      (∑ i : Fin d, ∑ n : Fin N, B_tilde x i m n *
        (((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
          Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ)))
    have hzA_le :
        ‖∑ n : Fin N, A_tilde x m n *
          (((TauCeti.Wkp.value 2 (U n 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
            Complex.I * ((TauCeti.Wkp.value 2 (U n 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ))‖ ^ 2 ≤
        (N : ℝ) * M_A ^ 2 * ∑ n : Fin N, ∑ j : Fin 2,
          ‖TauCeti.Wkp.value 2 (U n j : TauCeti.Wkp volume Ω 2 2) x‖ ^ 2 := by
      have hraw := complex_mul_norm_sq_add (fun n ↦ A_tilde x m n)
        (fun n ↦ ((TauCeti.Wkp.value 2 (U n 0 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ) +
          Complex.I * ((TauCeti.Wkp.value 2 (U n 1 : TauCeti.Wkp volume Ω 2 2) x : ℝ) : ℂ))
        (fun n ↦ hAx m n)
      refine hraw.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact (norm_ofReal_add_I_mul_ofReal_sq_norm _ _).trans
        (Fin.sum_univ_two fun j : Fin 2 ↦
          ‖TauCeti.Wkp.value 2 (U n j : TauCeti.Wkp volume Ω 2 2) x‖ ^ 2).symm
    have hzB_le :
        ‖∑ i : Fin d, ∑ n : Fin N, B_tilde x i m n *
          (((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
              TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
            Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
              TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ))‖ ^ 2 ≤
        (d : ℝ) * (N : ℝ) * M_B ^ 2 * ∑ n : Fin N, ∑ j : Fin 2,
          ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (U n j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 := by
      have hraw := complex_mul_norm_sq_double_add (fun i n ↦ B_tilde x i m n)
        (fun i n ↦ ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
          Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
            TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ))
        (fun i n ↦ hBx i m n)
      refine hraw.trans_eq ?_
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsum_i :
          (∑ i : Fin d, ‖((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
              TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
            Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
              TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ)‖ ^ 2) =
          ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (U n 0 : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 +
          ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (U n 1 : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 := by
        calc (∑ i : Fin d, ‖((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
                TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ) +
              Complex.I * ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
                TauCeti.Wkp volume Ω 2 2)) x : ℝ) : ℂ)‖ ^ 2)
            = ∑ i : Fin d, ((w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
                TauCeti.Wkp volume Ω 2 2)) x) ^ 2 +
              (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
                TauCeti.Wkp volume Ω 2 2)) x) ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ norm_ofReal_add_I_mul_ofReal_sq _ _
          _ = (∑ i : Fin d, (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 0 :
                TauCeti.Wkp volume Ω 2 2)) x) ^ 2) +
              (∑ i : Fin d, (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (U n 1 :
                TauCeti.Wkp volume Ω 2 2)) x) ^ 2) :=
              Finset.sum_add_distrib
          _ = ‖TauCeti.Wkp.iteratedGradient 0
                (TauCeti.Wkp.lowerOrder 1 (U n 0 : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 +
              ‖TauCeti.Wkp.iteratedGradient 0
                (TauCeti.Wkp.lowerOrder 1 (U n 1 : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 :=
              congrArg₂ (· + ·) (hgx n 0) (hgx n 1)
      exact hsum_i.trans (Fin.sum_univ_two fun j : Fin 2 ↦
        ‖TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (U n j : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2).symm
    linarith
  have hsum_all := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin N))) ↦ hterm_m m
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_all
  have hsqA : (Real.sqrt 2 * (N : ℝ) * M_A) ^ 2 = 2 * ((N : ℝ) * ((N : ℝ) * M_A ^ 2)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hsqB : (Real.sqrt (2 * (d : ℝ)) * (N : ℝ) * M_B) ^ 2 =
      2 * ((N : ℝ) * ((d : ℝ) * (N : ℝ) * M_B ^ 2)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsqA, hsqB]
  linarith

private lemma complexScalarEntryL_eq_zero_of_ae_zero {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (α : E → ℂ) (hα : AEStronglyMeasurable α μ) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ, ‖α x‖ ≤ M) (hzero : ∀ᵐ x ∂μ, α x = 0) (j k : Fin 2) (g : Lp ℝ 2 μ) :
    complexScalarEntryL α hα hM_nonneg hM j k g = 0 := by
  have hmul0 : ∀ (c : E → ℝ) (hc : AEStronglyMeasurable c μ) (hb : ∀ᵐ x ∂μ, |c x| ≤ M),
      (∀ᵐ x ∂μ, c x = 0) → mulLpRealL c hc hM_nonneg hb g = 0 := by
    intro c hc hb hc0
    apply Lp.ext
    filter_upwards [mulLpRealL_apply_ae c hc hM_nonneg hb g, hc0, Lp.coeFn_zero ℝ 2 μ] with
      x hm hx h0
    rw [hm, hx, h0, zero_mul]
    rfl
  dsimp only [complexScalarEntryL]
  split_ifs
  · exact hmul0 _ _ _ (hzero.mono fun x hx ↦ by simp [hx])
  · rw [neg_apply]
    exact neg_eq_zero.mpr (hmul0 _ _ _ (hzero.mono fun x hx ↦ by simp [hx]))
  · exact hmul0 _ _ _ (hzero.mono fun x hx ↦ by simp [hx])
  · exact hmul0 _ _ _ (hzero.mono fun x hx ↦ by simp [hx])

/-- If every component of $W \in H^2(\Omega; \mathbb{C})^N$ has vanishing weak Laplacian and
vanishing first-order weak partial derivatives, and $\widetilde{A} = 0$ almost everywhere on
$\Omega$, then `weakEllipticSystemOpL` vanishes on $W$. -/
theorem weakEllipticSystemOpL_eq_zero_of_weakDerivs_eq_zero {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (B_tilde : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hA_meas : ∀ m n, AEStronglyMeasurable (fun x ↦ A_tilde x m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖A_tilde x m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable (fun x ↦ B_tilde x i m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖B_tilde x i m n‖ ≤ M_B)
    (hA_zero : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, A_tilde x m n = 0)
    (W : ComplexH2Vec Ω N)
    (hlap : ∀ (m : Fin N) (j : Fin 2), wkpWeakLaplacian (W m j).toWkp = 0)
    (hgrad : ∀ (i : Fin d) (n : Fin N) (k : Fin 2),
      w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (W n k).toWkp) = 0) :
    weakEllipticSystemOpL Ω N A_tilde B_tilde hA_meas hMA_nonneg hA_bdd
      hB_meas hMB_nonneg hB_bdd W = 0 := by
  apply PiLp.ext fun m ↦ PiLp.ext fun j ↦ ?_
  rw [weakEllipticSystemOpL_apply_coord, weakEllipticComponentL_apply]
  have h1 : wkpWeakLaplacian (coordH2L Ω N m j W) = 0 := hlap m j
  have h2 : (∑ n : Fin N, ∑ k : Fin 2,
      complexScalarEntryL (fun x ↦ A_tilde x m n) (hA_meas m n) hMA_nonneg
        (hA_bdd.mono fun _ hx ↦ hx m n) j k
        (TauCeti.Wkp.valueL 2 (coordH2L Ω N n k W))) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun k _ ↦
      complexScalarEntryL_eq_zero_of_ae_zero (fun x ↦ A_tilde x m n) (hA_meas m n) hMA_nonneg
        (hA_bdd.mono fun _ hx ↦ hx m n) (hA_zero.mono fun _ hx ↦ hx m n) j k _
  have h3 : (∑ i : Fin d, ∑ n : Fin N, ∑ k : Fin 2,
      complexScalarEntryL (fun x ↦ B_tilde x i m n) (hB_meas i m n) hMB_nonneg
        (hB_bdd.mono fun _ hx ↦ hx i m n) j k
        (w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (coordH2L Ω N n k W)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun n _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    have hg0 : w1pPartialDerivL i (TauCeti.Wkp.firstOrderL 1 (coordH2L Ω N n k W)) = 0 :=
      hgrad i n k
    rw [hg0, map_zero]
  rw [h1, h2, h3, add_zero, add_zero]
  rfl

end WeakEllipticOperator

/-! ### Section 3: Quasi-Reversibility Functional and Unique Minimizer -/

section QuasiReversibilityMinimizer

/-- Tikhonov-regularized quasi-reversibility functional
$J(W) = \|L(W)\|_{L^2(\Omega; \mathbb{C})^N}^2 + \epsilon \|W\|_{H^2(\Omega; \mathbb{C})^N}^2$
(`Section 4`, line 642). -/
@[expose] def quasiReversibilityFunctional {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) (eps : ℝ) (W : ComplexH2Vec Ω N) : ℝ :=
  ‖L W‖ ^ 2 + eps * ‖W‖ ^ 2

/-- Definitional unfolding of `quasiReversibilityFunctional`. -/
theorem quasiReversibilityFunctional_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) (eps : ℝ) (W : ComplexH2Vec Ω N) :
    quasiReversibilityFunctional L eps W = ‖L W‖ ^ 2 + eps * ‖W‖ ^ 2 :=
  rfl

/-- Integral representation of the squared $L^2(\Omega; \mathbb{C})^N$ norm:
$\|F\|_{L^2(\Omega; \mathbb{C})^N}^2 = \sum_{m=0}^{N-1} \int_\Omega |F_m(x)|^2\,dx$. -/
theorem norm_complexL2Vec_sq_eq_integral {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (F : ComplexL2Vec Ω N) :
    ‖F‖ ^ 2 = ∑ m : Fin N, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖(F m 0 x : ℂ) + Complex.I * (F m 1 x : ℂ)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (F m 0),
    ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (F m 1)]
  have hi0 := (memLp_two_iff_integrable_sq_norm (Lp.memLp (F m 0)).aestronglyMeasurable).1
    (Lp.memLp (F m 0))
  have hi1 := (memLp_two_iff_integrable_sq_norm (Lp.memLp (F m 1)).aestronglyMeasurable).1
    (Lp.memLp (F m 1))
  rw [← integral_add hi0 hi1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq]

/-- Symmetric continuous bilinear form on $H_0^2(\Omega; \mathbb{C})^N$ associated with the
quasi-reversibility functional $J$. -/
@[expose] def quasiReversibilityBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) (eps : ℝ) :
    complexH02VecSubmodule Ω N →L[ℝ] complexH02VecSubmodule Ω N →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun U ↦
        { toFun := fun V ↦
            ⟪L (U : ComplexH2Vec Ω N), L (V : ComplexH2Vec Ω N)⟫_ℝ +
              eps * ⟪(U : ComplexH2Vec Ω N), (V : ComplexH2Vec Ω N)⟫_ℝ
          map_add' := fun V₁ V₂ ↦ by
            simp only [Submodule.coe_add, map_add, inner_add_right]
            ring
          map_smul' := fun c V ↦ by
            simp only [Submodule.coe_smul, map_smul, inner_smul_right, RingHom.id_apply]
            ring }
      map_add' := fun U₁ U₂ ↦ LinearMap.ext fun V ↦ by
        simp only [Submodule.coe_add, map_add, inner_add_left, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]
        ring
      map_smul' := fun c U ↦ LinearMap.ext fun V ↦ by
        simp only [Submodule.coe_smul, map_smul, inner_smul_left, RingHom.id_apply,
          starRingEnd_apply, star_trivial, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul]
        ring }
    (‖L‖ ^ 2 + |eps|)
    fun U V ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hU : ‖(U : ComplexH2Vec Ω N)‖ = ‖U‖ := rfl
      have hV : ‖(V : ComplexH2Vec Ω N)‖ = ‖V‖ := rfl
      have h1 : |⟪L (U : ComplexH2Vec Ω N), L (V : ComplexH2Vec Ω N)⟫_ℝ| ≤
          ‖L‖ ^ 2 * ‖U‖ * ‖V‖ := by
        calc |⟪L (U : ComplexH2Vec Ω N), L (V : ComplexH2Vec Ω N)⟫_ℝ|
            ≤ ‖L (U : ComplexH2Vec Ω N)‖ * ‖L (V : ComplexH2Vec Ω N)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖L‖ * ‖(U : ComplexH2Vec Ω N)‖) * (‖L‖ * ‖(V : ComplexH2Vec Ω N)‖) :=
              mul_le_mul (L.le_opNorm _) (L.le_opNorm _) (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖L‖ ^ 2 * ‖U‖ * ‖V‖ := by
              rw [hU, hV]; ring
      have h2 : |eps * ⟪(U : ComplexH2Vec Ω N), (V : ComplexH2Vec Ω N)⟫_ℝ| ≤
          |eps| * ‖U‖ * ‖V‖ := by
        rw [abs_mul]
        calc |eps| * |⟪(U : ComplexH2Vec Ω N), (V : ComplexH2Vec Ω N)⟫_ℝ|
            ≤ |eps| * (‖(U : ComplexH2Vec Ω N)‖ * ‖(V : ComplexH2Vec Ω N)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ = |eps| * ‖U‖ * ‖V‖ := by
              rw [hU, hV]; ring
      calc |⟪L (U : ComplexH2Vec Ω N), L (V : ComplexH2Vec Ω N)⟫_ℝ +
              eps * ⟪(U : ComplexH2Vec Ω N), (V : ComplexH2Vec Ω N)⟫_ℝ|
          ≤ |⟪L (U : ComplexH2Vec Ω N), L (V : ComplexH2Vec Ω N)⟫_ℝ| +
              |eps * ⟪(U : ComplexH2Vec Ω N), (V : ComplexH2Vec Ω N)⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖L‖ ^ 2 * ‖U‖ * ‖V‖ + |eps| * ‖U‖ * ‖V‖ := add_le_add h1 h2
        _ = (‖L‖ ^ 2 + |eps|) * ‖U‖ * ‖V‖ := by ring

/-- Pointwise evaluation of `quasiReversibilityBilin`. -/
@[simp, grind =]
theorem quasiReversibilityBilin_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) (eps : ℝ)
    (U V : complexH02VecSubmodule Ω N) :
    quasiReversibilityBilin L eps U V =
      ⟪L (U : ComplexH2Vec Ω N), L (V : ComplexH2Vec Ω N)⟫_ℝ +
        eps * ⟪(U : ComplexH2Vec Ω N), (V : ComplexH2Vec Ω N)⟫_ℝ :=
  rfl

/-- For $\epsilon > 0$, `quasiReversibilityBilin L eps` is coercive on
$H_0^2(\Omega; \mathbb{C})^N$ with coercivity constant $\epsilon$. -/
theorem isCoercive_quasiReversibilityBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) {eps : ℝ} (heps : 0 < eps) :
    IsCoercive (quasiReversibilityBilin L eps) := by
  refine ⟨eps, heps, fun U ↦ ?_⟩
  have hU : ‖(U : ComplexH2Vec Ω N)‖ = ‖U‖ := rfl
  rw [quasiReversibilityBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hU]
  nlinarith [sq_nonneg ‖L (U : ComplexH2Vec Ω N)‖]

private def quasiReversibilityRhs {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) (eps : ℝ) (W_bg : ComplexH2Vec Ω N) :
    StrongDual ℝ (complexH02VecSubmodule Ω N) :=
  -((innerSL ℝ (L W_bg)).comp (L.comp (complexH02VecSubmodule Ω N).subtypeL) +
    eps • ((innerSL ℝ W_bg).comp (complexH02VecSubmodule Ω N).subtypeL))

/-- Unique minimizer $W_{\min} \in H$ of the Tikhonov-regularized quasi-reversibility functional
$J(W)$ over the admissible affine space $H = W_{\mathrm{bg}} + H_0^2(\Omega; \mathbb{C})^N$ for
$\epsilon > 0$, constructed via Lax--Milgram. -/
def quasiReversibilityMinimizer {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) {eps : ℝ} (heps : 0 < eps)
    (W_bg : ComplexH2Vec Ω N) : ComplexH2Vec Ω N :=
  W_bg +
    (((isCoercive_quasiReversibilityBilin L heps).continuousLinearEquivOfBilin).symm
      ((InnerProductSpace.toDual ℝ (complexH02VecSubmodule Ω N)).symm
        (quasiReversibilityRhs L eps W_bg)) : ComplexH2Vec Ω N)

/-- `quasiReversibilityMinimizer` belongs to `admissibleSet Ω N W_bg`. -/
theorem quasiReversibilityMinimizer_mem_admissibleSet {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) {eps : ℝ} (heps : 0 < eps)
    (W_bg : ComplexH2Vec Ω N) :
    quasiReversibilityMinimizer L heps W_bg ∈ admissibleSet Ω N W_bg := by
  rw [mem_admissibleSet_iff, quasiReversibilityMinimizer, add_sub_cancel_left]
  exact SetLike.coe_mem _

/-- Euler--Lagrange variational optimality condition satisfied by `quasiReversibilityMinimizer`:
$\langle L(W_{\min}), L(V) \rangle + \epsilon \langle W_{\min}, V \rangle = 0$ for all
$V \in H_0^2(\Omega; \mathbb{C})^N$. -/
theorem quasiReversibilityMinimizer_euler_lagrange {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) {eps : ℝ} (heps : 0 < eps)
    (W_bg : ComplexH2Vec Ω N) {V : ComplexH2Vec Ω N}
    (hV : V ∈ complexH02VecSubmodule Ω N) :
    ⟪L (quasiReversibilityMinimizer L heps W_bg), L V⟫_ℝ +
      eps * ⟪quasiReversibilityMinimizer L heps W_bg, V⟫_ℝ = 0 := by
  set hB := isCoercive_quasiReversibilityBilin L heps
  set rhs := (InnerProductSpace.toDual ℝ (complexH02VecSubmodule Ω N)).symm
    (quasiReversibilityRhs L eps W_bg)
  set U0 : complexH02VecSubmodule Ω N := hB.continuousLinearEquivOfBilin.symm rhs
  set Vsub : complexH02VecSubmodule Ω N := ⟨V, hV⟩
  have happly := hB.continuousLinearEquivOfBilin_apply U0 Vsub
  rw [ContinuousLinearEquiv.apply_symm_apply] at happly
  have hrhs : ⟪rhs, Vsub⟫_ℝ = quasiReversibilityRhs L eps W_bg Vsub :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
  rw [hrhs] at happly
  have hB_exp : quasiReversibilityBilin L eps U0 Vsub =
      ⟪L (U0 : ComplexH2Vec Ω N), L V⟫_ℝ + eps * ⟪(U0 : ComplexH2Vec Ω N), V⟫_ℝ := rfl
  have hrhs_exp : quasiReversibilityRhs L eps W_bg Vsub =
      -(⟪L W_bg, L V⟫_ℝ + eps * ⟪W_bg, V⟫_ℝ) := by
    change -(⟪L W_bg, L V⟫_ℝ + eps * ⟪W_bg, V⟫_ℝ) = -(⟪L W_bg, L V⟫_ℝ + eps * ⟪W_bg, V⟫_ℝ)
    rfl
  rw [hB_exp, hrhs_exp] at happly
  have hW_min : quasiReversibilityMinimizer L heps W_bg = W_bg + (U0 : ComplexH2Vec Ω N) := rfl
  rw [hW_min, map_add, inner_add_left, inner_add_left]
  linarith

/-- Exact quadratic expansion of `quasiReversibilityFunctional` around
`quasiReversibilityMinimizer` on `admissibleSet Ω N W_bg`. -/
theorem quasiReversibilityFunctional_eq_minimizer_add {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) {eps : ℝ} (heps : 0 < eps)
    (W_bg : ComplexH2Vec Ω N) {W : ComplexH2Vec Ω N}
    (hW : W ∈ admissibleSet Ω N W_bg) :
    quasiReversibilityFunctional L eps W =
      quasiReversibilityFunctional L eps (quasiReversibilityMinimizer L heps W_bg) +
        ‖L (W - quasiReversibilityMinimizer L heps W_bg)‖ ^ 2 +
        eps * ‖W - quasiReversibilityMinimizer L heps W_bg‖ ^ 2 := by
  set W_min := quasiReversibilityMinimizer L heps W_bg
  set V := W - W_min
  have hV : V ∈ complexH02VecSubmodule Ω N :=
    sub_mem_complexH02VecSubmodule_of_mem_admissibleSet hW
      (quasiReversibilityMinimizer_mem_admissibleSet L heps W_bg)
  have hsplit : W = W_min + V := by simp [V]
  have hel : ⟪L W_min, L V⟫_ℝ + eps * ⟪W_min, V⟫_ℝ = 0 :=
    quasiReversibilityMinimizer_euler_lagrange L heps W_bg hV
  rw [real_inner_comm (L V) (L W_min), real_inner_comm V W_min] at hel
  rw [hsplit, quasiReversibilityFunctional_def, quasiReversibilityFunctional_def, map_add,
    ← real_inner_self_eq_norm_sq (L W_min + L V),
    ← real_inner_self_eq_norm_sq (W_min + V),
    ← real_inner_self_eq_norm_sq (L W_min),
    ← real_inner_self_eq_norm_sq W_min,
    ← real_inner_self_eq_norm_sq (L V),
    ← real_inner_self_eq_norm_sq V,
    inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (L V) (L W_min), real_inner_comm V W_min]
  ring_nf at hel ⊢
  linarith

/-- **Existence and uniqueness of the quasi-reversibility minimizer (, Part 1)**:
for any $W_{\mathrm{bg}} \in H^2(\Omega; \mathbb{C})^N$ ($H \ne \emptyset$) and any $\epsilon > 0$,
there exists a unique $W_{\min} \in H$ minimizing $J(W)$ over $H$. -/
theorem exists_unique_quasiReversibilityMinimizer {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) {eps : ℝ} (heps : 0 < eps)
    (W_bg : ComplexH2Vec Ω N) :
    ∃! W_min : ComplexH2Vec Ω N,
      W_min ∈ admissibleSet Ω N W_bg ∧
      ∀ W ∈ admissibleSet Ω N W_bg,
        quasiReversibilityFunctional L eps W_min ≤ quasiReversibilityFunctional L eps W := by
  refine ⟨quasiReversibilityMinimizer L heps W_bg,
    ⟨quasiReversibilityMinimizer_mem_admissibleSet L heps W_bg, fun W hW ↦ ?_⟩,
    fun W ⟨hW, hmin⟩ ↦ ?_⟩
  · rw [quasiReversibilityFunctional_eq_minimizer_add L heps W_bg hW]
    nlinarith [sq_nonneg ‖L (W - quasiReversibilityMinimizer L heps W_bg)‖,
      sq_nonneg ‖W - quasiReversibilityMinimizer L heps W_bg‖]
  · have hle := hmin (quasiReversibilityMinimizer L heps W_bg)
      (quasiReversibilityMinimizer_mem_admissibleSet L heps W_bg)
    rw [quasiReversibilityFunctional_eq_minimizer_add L heps W_bg hW] at hle
    have hnorm0 : ‖W - quasiReversibilityMinimizer L heps W_bg‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖L (W - quasiReversibilityMinimizer L heps W_bg)‖,
        sq_nonneg ‖W - quasiReversibilityMinimizer L heps W_bg‖]
    have hsq0 : ‖W - quasiReversibilityMinimizer L heps W_bg‖ = 0 := by
      nlinarith [norm_nonneg (W - quasiReversibilityMinimizer L heps W_bg)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hsq0)

end QuasiReversibilityMinimizer

/-! ### Section 4: Stability and Convergence Estimate — Theorem 4.1 -/

section ConvergenceEstimate

/-- Continuous restriction map from $H^2(\Omega; \mathbb{C})^N$ to $H^1(\Omega; \mathbb{C})^N$ of
operator norm at most $1$. -/
def complexH2VecLowerOrder1 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    ComplexH2Vec Ω N →L[ℝ] ComplexH1Vec Ω N :=
  LinearMap.mkContinuous
    { toFun := fun W ↦ WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun j ↦
        TauCeti.Wkp.lowerOrderL 1 (W m j).toWkp
      map_add' := fun U V ↦ PiLp.ext fun m ↦ PiLp.ext fun j ↦
        map_add (TauCeti.Wkp.lowerOrderL 1) (U m j).toWkp (V m j).toWkp
      map_smul' := fun c U ↦ PiLp.ext fun m ↦ PiLp.ext fun j ↦
        map_smul (TauCeti.Wkp.lowerOrderL 1) c (U m j).toWkp }
    1
    fun W ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg W)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : ‖TauCeti.Wkp.lowerOrderL 1 (W m j).toWkp‖ ≤ ‖W m j‖ := by
        rw [TauCeti.Wkp.lowerOrderL_apply]
        exact (TauCeti.Wkp.norm_lowerOrder_le 1 (W m j).toWkp).trans
          (norm_toWkp_le_norm_h2Hilbert (W m j))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma complexH2VecLowerOrder1_submodel_eq {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) (U : complexH02VecSubmodule Ω N) :
    complexH2VecLowerOrder1 Ω N (U : ComplexH2Vec Ω N) =
      complexH02VecLowerOrder1 Ω N (complexH02VecSubmoduleToH02 Ω N U) := by
  apply PiLp.ext fun m ↦ PiLp.ext fun j ↦ ?_
  dsimp only [complexH2VecLowerOrder1, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [complexH02VecLowerOrder1_apply, coe_complexH02VecSubmoduleToH02_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma norm_complexH2VecLowerOrder1_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    ‖complexH2VecLowerOrder1 Ω N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Operator-level Theorem 4.1 (, Part 2)**: for any bounded elliptic system
operator $L : H^2(\Omega; \mathbb{C})^N \toL[\mathbb{R}] L^2(\Omega; \mathbb{C})^N$ satisfying the
Carleman $H^1(\Omega)^N$ coercivity bound on $H_0^2(\Omega; \mathbb{C})^N$, there exists $C > 0$
(depending only on $L$ and the Carleman constant $C_{\mathrm{Carl}}$) such that for all noisy
boundary extensions $W_{\mathrm{bg}}$, all noiseless solutions $W^*$ ($L W^* = 0$), all error
functions $\mathcal{E}$ with $W^* + \mathcal{E} \in H$ and
$\|\mathcal{E}\|_{H^2(\Omega)^N} \le \delta$ ($\delta \ge 0$), and all $\epsilon > 0$, the unique
quasi-reversibility minimizer $W_{\min}$ satisfies
$\|W_{\min} - W^*\|_{H^1(\Omega)^N}^2 \le C (\delta^2 + \epsilon \|W^*\|_{H^2(\Omega)^N}^2)$. -/
theorem quasiReversibility_stability_estimate {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (L : ComplexH2Vec Ω N →L[ℝ] ComplexL2Vec Ω N) {C_Carl : ℝ} (hC_Carl : 0 < C_Carl)
    (hcoerc : ∀ U : complexH02VecSubmodule Ω N,
      ‖complexH02VecLowerOrder1 Ω N (complexH02VecSubmoduleToH02 Ω N U)‖ ^ 2 ≤
        C_Carl * ‖L (U : ComplexH2Vec Ω N)‖ ^ 2) :
    ∃ C > 0, ∀ (W_bg W_star E_err : ComplexH2Vec Ω N) {δ eps : ℝ},
      0 ≤ δ → ∀ (heps : 0 < eps),
      L W_star = 0 →
      W_star + E_err ∈ admissibleSet Ω N W_bg →
      ‖E_err‖ ≤ δ →
      ‖complexH2VecLowerOrder1 Ω N (quasiReversibilityMinimizer L heps W_bg - W_star)‖ ^ 2 ≤
        C * (δ ^ 2 + eps * ‖W_star‖ ^ 2) := by
  let C : ℝ := max (2 * (C_Carl + 1) * (4 * ‖L‖ ^ 2 + 4) + 2) (max (8 * C_Carl) 6)
  have hC : 0 < C := by
    have h1 : 0 < 2 * (C_Carl + 1) * (4 * ‖L‖ ^ 2 + 4) + 2 := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨C, hC, fun W_bg W_star E_err {δ eps} hδ heps hW_star hmem hE_norm ↦ ?_⟩
  have hW_min_mem : quasiReversibilityMinimizer L heps W_bg ∈ admissibleSet Ω N W_bg :=
    quasiReversibilityMinimizer_mem_admissibleSet L heps W_bg
  have hmin_le : quasiReversibilityFunctional L eps (quasiReversibilityMinimizer L heps W_bg) ≤
      quasiReversibilityFunctional L eps (W_star + E_err) := by
    rw [quasiReversibilityFunctional_eq_minimizer_add L heps W_bg hmem]
    have h1 : 0 ≤ ‖L (W_star + E_err - quasiReversibilityMinimizer L heps W_bg)‖ ^ 2 :=
      sq_nonneg _
    have h2 : 0 ≤ eps * ‖W_star + E_err - quasiReversibilityMinimizer L heps W_bg‖ ^ 2 :=
      mul_nonneg heps.le (sq_nonneg _)
    linarith
  generalize quasiReversibilityMinimizer L heps W_bg = W_min at hW_min_mem hmin_le ⊢
  have hU_mem : W_min - (W_star + E_err) ∈ complexH02VecSubmodule Ω N :=
    sub_mem_complexH02VecSubmodule_of_mem_admissibleSet hW_min_mem hmem
  obtain ⟨U, hU_val⟩ : ∃ U : complexH02VecSubmodule Ω N,
      (U : ComplexH2Vec Ω N) = W_min - (W_star + E_err) :=
    ⟨⟨W_min - (W_star + E_err), hU_mem⟩, rfl⟩
  have hL_sum : L (W_star + E_err) = L E_err := by
    rw [map_add, hW_star, zero_add]
  have hLE_bound : ‖L E_err‖ ^ 2 ≤ ‖L‖ ^ 2 * δ ^ 2 := by
    have h1 : ‖L E_err‖ ≤ ‖L‖ * δ :=
      (L.le_opNorm E_err).trans (mul_le_mul_of_nonneg_left hE_norm (norm_nonneg L))
    calc ‖L E_err‖ ^ 2 ≤ (‖L‖ * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖L‖ ^ 2 * δ ^ 2 := by ring
  have hWE_bound : ‖W_star + E_err‖ ^ 2 ≤ 2 * ‖W_star‖ ^ 2 + 2 * δ ^ 2 := by
    have h0 := norm_add_sq_le_two_mul W_star E_err
    have h1 : ‖E_err‖ ^ 2 ≤ δ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hδ]; exact hE_norm)
    linarith
  have hJ_bound : ‖L W_min‖ ^ 2 + eps * ‖W_min‖ ^ 2 ≤
      (‖L‖ ^ 2 + 2 * eps) * δ ^ 2 + 2 * eps * ‖W_star‖ ^ 2 := by
    rw [quasiReversibilityFunctional_def, quasiReversibilityFunctional_def, hL_sum] at hmin_le
    have h1 : eps * ‖W_star + E_err‖ ^ 2 ≤ eps * (2 * ‖W_star‖ ^ 2 + 2 * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hWE_bound heps.le
    linarith
  by_cases heps1 : eps ≤ 1
  · have hLU_eq : L (U : ComplexH2Vec Ω N) = L W_min - L E_err := by
      rw [hU_val, map_sub, map_add, hW_star, zero_add]
    have hLU_bound : ‖L (U : ComplexH2Vec Ω N)‖ ^ 2 ≤
        (4 * ‖L‖ ^ 2 + 4) * δ ^ 2 + 4 * eps * ‖W_star‖ ^ 2 := by
      rw [hLU_eq]
      have htri := norm_sub_sq_le_two_mul (L W_min) (L E_err)
      have hLW_min_le : ‖L W_min‖ ^ 2 ≤
          (‖L‖ ^ 2 + 2 * eps) * δ ^ 2 + 2 * eps * ‖W_star‖ ^ 2 := by
        linarith [mul_nonneg heps.le (sq_nonneg ‖W_min‖)]
      have heps_d : 4 * eps * δ ^ 2 ≤ 4 * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right heps1 (sq_nonneg δ)
        linarith
      linarith
    have hU_H1 : ‖complexH2VecLowerOrder1 Ω N (U : ComplexH2Vec Ω N)‖ ^ 2 ≤
        C_Carl * ((4 * ‖L‖ ^ 2 + 4) * δ ^ 2 + 4 * eps * ‖W_star‖ ^ 2) := by
      have hU_eq_lo : ‖complexH2VecLowerOrder1 Ω N (U : ComplexH2Vec Ω N)‖ ^ 2 =
          ‖complexH02VecLowerOrder1 Ω N (complexH02VecSubmoduleToH02 Ω N U)‖ ^ 2 :=
        congrArg (fun x ↦ ‖x‖ ^ 2) (complexH2VecLowerOrder1_submodel_eq Ω N U)
      rw [hU_eq_lo]
      exact (hcoerc U).trans (mul_le_mul_of_nonneg_left hLU_bound hC_Carl.le)
    have hE_H1 : ‖complexH2VecLowerOrder1 Ω N E_err‖ ^ 2 ≤ δ ^ 2 := by
      have h1 : ‖complexH2VecLowerOrder1 Ω N E_err‖ ≤ δ :=
        ((complexH2VecLowerOrder1 Ω N).le_opNorm E_err).trans
          ((mul_le_mul_of_nonneg_right (norm_complexH2VecLowerOrder1_le Ω N)
            (norm_nonneg E_err)).trans (by rw [one_mul]; exact hE_norm))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsplit_diff : W_min - W_star = (U : ComplexH2Vec Ω N) + E_err := by
      rw [hU_val]; abel
    have hdiff_H1 : ‖complexH2VecLowerOrder1 Ω N (W_min - W_star)‖ ^ 2 ≤
        2 * ‖complexH2VecLowerOrder1 Ω N (U : ComplexH2Vec Ω N)‖ ^ 2 +
          2 * ‖complexH2VecLowerOrder1 Ω N E_err‖ ^ 2 := by
      rw [hsplit_diff, map_add]
      exact norm_add_sq_le_two_mul _ _
    have hC1 : 2 * C_Carl * (4 * ‖L‖ ^ 2 + 4) + 2 ≤ C := by
      have hsub : 2 * C_Carl * (4 * ‖L‖ ^ 2 + 4) + 2 ≤
          2 * (C_Carl + 1) * (4 * ‖L‖ ^ 2 + 4) + 2 := by
        have hpos : 0 ≤ 4 * ‖L‖ ^ 2 + 4 := by positivity
        linarith
      exact hsub.trans (le_max_left _ _)
    have hC2 : 8 * C_Carl ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC1_d : (2 * C_Carl * (4 * ‖L‖ ^ 2 + 4) + 2) * δ ^ 2 ≤ C * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hC1 (sq_nonneg δ)
    have hC2_w : 8 * C_Carl * (eps * ‖W_star‖ ^ 2) ≤ C * (eps * ‖W_star‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hC2 (mul_nonneg heps.le (sq_nonneg ‖W_star‖))
    linarith
  · push Not at heps1
    have hW_min_H2 : ‖W_min‖ ^ 2 ≤ (‖L‖ ^ 2 + 2) * δ ^ 2 + 2 * eps * ‖W_star‖ ^ 2 := by
      have heps_W : eps * ‖W_min‖ ^ 2 ≤
          (‖L‖ ^ 2 + 2 * eps) * δ ^ 2 + 2 * eps * ‖W_star‖ ^ 2 := by
        linarith [sq_nonneg ‖L W_min‖]
      have h1 : ‖W_min‖ ^ 2 ≤ eps * ‖W_min‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right heps1.le (sq_nonneg ‖W_min‖)
      have h2 : ‖L‖ ^ 2 * δ ^ 2 ≤ eps * (‖L‖ ^ 2 * δ ^ 2) := by
        simpa using mul_le_mul_of_nonneg_right heps1.le
          (mul_nonneg (sq_nonneg ‖L‖) (sq_nonneg δ))
      have h3 : 2 * eps * ‖W_star‖ ^ 2 ≤ 2 * eps ^ 2 * ‖W_star‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right heps1.le
          (mul_nonneg (by positivity : 0 ≤ 2 * eps) (sq_nonneg ‖W_star‖))
        linarith
      have hsum : eps * ‖W_min‖ ^ 2 ≤
          eps * ((‖L‖ ^ 2 + 2) * δ ^ 2 + 2 * eps * ‖W_star‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hsum heps
    have hdiff_H2 : ‖W_min - W_star‖ ^ 2 ≤ 2 * ‖W_min‖ ^ 2 + 2 * ‖W_star‖ ^ 2 :=
      norm_sub_sq_le_two_mul W_min W_star
    have hdiff_H1 : ‖complexH2VecLowerOrder1 Ω N (W_min - W_star)‖ ^ 2 ≤
        ‖W_min - W_star‖ ^ 2 := by
      have h1 : ‖complexH2VecLowerOrder1 Ω N (W_min - W_star)‖ ≤ ‖W_min - W_star‖ :=
        ((complexH2VecLowerOrder1 Ω N).le_opNorm (W_min - W_star)).trans
          ((mul_le_mul_of_nonneg_right (norm_complexH2VecLowerOrder1_le Ω N)
            (norm_nonneg (W_min - W_star))).trans (by rw [one_mul]))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hC1 : 2 * (‖L‖ ^ 2 + 2) ≤ C := by
      have hsub : 2 * (‖L‖ ^ 2 + 2) ≤ 2 * (C_Carl + 1) * (4 * ‖L‖ ^ 2 + 4) + 2 := by
        have hpos : 0 ≤ C_Carl * (4 * ‖L‖ ^ 2 + 4) := by positivity
        linarith [sq_nonneg ‖L‖]
      exact hsub.trans (le_max_left _ _)
    have hC2 : 6 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hC1_d : 2 * (‖L‖ ^ 2 + 2) * δ ^ 2 ≤ C * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hC1 (sq_nonneg δ)
    have hC2_w : 6 * (eps * ‖W_star‖ ^ 2) ≤ C * (eps * ‖W_star‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hC2 (mul_nonneg heps.le (sq_nonneg ‖W_star‖))
    have heps_w : ‖W_star‖ ^ 2 ≤ eps * ‖W_star‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right heps1.le (sq_nonneg ‖W_star‖)
    linarith

/-- **Theorem 4.1 (, lines 657--665)**: for a bounded open domain
$\Omega \subset \mathbb{R}^d$ ($d \ge 1$) and the coupled Galerkin elliptic system operator
$L(W) = \Delta W + S^{-1} A(x) W + S^{-1} \mathbf{B}(x) \cdot \nabla W$ with essentially bounded
coefficients:
1. For any nonempty admissible boundary set $H$ (, represented by $W_{\mathrm{bg}}$)
   and any $\epsilon > 0$, the Tikhonov-regularized quasi-reversibility functional $J(W)$ has a
   unique minimizer $W_{\min} \in H$.
2. There exists a constant $C > 0$ independent of $\delta$, $\epsilon$, $W^*$, $\mathcal{E}$, and
   $W_{\mathrm{bg}}$ such that for any noiseless solution $W^*$ ($L W^* = 0$) and any error
   function $\mathcal{E}$ with $W^* + \mathcal{E} \in H$ and
   $\|\mathcal{E}\|_{H^2(\Omega)^N} \le \delta$ ($\delta \ge 0$),
   $$\|W_{\min} - W^*\|_{H^1(\Omega)^N}^2 \le
     C\bigl(\delta^2 + \epsilon \|W^*\|_{H^2(\Omega)^N}^2\bigr).$$ -/
theorem theorem_main_quasiReversibility {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (a b k : ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (N : ℕ)
    (hA_meas : ∀ m n, AEStronglyMeasurable
      (fun x ↦ ((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinZeroOrderMatrix a b k c₀ u₀ N x) m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_A : ℝ} (hMA_nonneg : 0 ≤ M_A)
    (hA_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ m n, ‖((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinZeroOrderMatrix a b k c₀ u₀ N x) m n‖ ≤ M_A)
    (hB_meas : ∀ i m n, AEStronglyMeasurable
      (fun x ↦ ((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinFirstOrderMatrix a b u₀ N x i) m n)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M_B : ℝ} (hMB_nonneg : 0 ≤ M_B)
    (hB_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i m n, ‖((klibanovDerivMatrixComplex a b N)⁻¹ *
        galerkinFirstOrderMatrix a b u₀ N x i) m n‖ ≤ M_B) :
    let L := galerkinWeakEllipticOpL Ω a b k c₀ u₀ N
      hA_meas hMA_nonneg hA_bdd hB_meas hMB_nonneg hB_bdd
    (∀ (W_bg : ComplexH2Vec Ω N) {eps : ℝ}, 0 < eps →
      ∃! W_min : ComplexH2Vec Ω N,
        W_min ∈ admissibleSet Ω N W_bg ∧
        ∀ W ∈ admissibleSet Ω N W_bg,
          quasiReversibilityFunctional L eps W_min ≤ quasiReversibilityFunctional L eps W) ∧
    (∃ C > 0, ∀ (W_bg W_star E_err : ComplexH2Vec Ω N) {δ eps : ℝ},
      0 ≤ δ → ∀ (heps : 0 < eps),
      L W_star = 0 →
      W_star + E_err ∈ admissibleSet Ω N W_bg →
      ‖E_err‖ ≤ δ →
      ‖complexH2VecLowerOrder1 Ω N (quasiReversibilityMinimizer L heps W_bg - W_star)‖ ^ 2 ≤
        C * (δ ^ 2 + eps * ‖W_star‖ ^ 2)) := by
  intro L
  refine ⟨fun W_bg {eps} heps ↦ exists_unique_quasiReversibilityMinimizer L heps W_bg, ?_⟩
  obtain ⟨C_Carl, hC_Carl, hcarl⟩ := exists_complexCarlemanCoercivityConst_of_isBounded hd Ω hΩ N
    (M₀ := Real.sqrt 2 * (N : ℝ) * M_A) (M₁ := Real.sqrt (2 * (d : ℝ)) * (N : ℝ) * M_B)
    (by positivity) (by positivity)
  refine quasiReversibility_stability_estimate Ω N L hC_Carl fun U ↦ ?_
  let U0 : ComplexH02Vec Ω N := complexH02VecSubmoduleToH02 Ω N U
  have hres := ae_sum_norm_sq_wkpWeakLaplacian_sub_weakEllipticSystemOpL_le Ω N
    (fun x ↦ (klibanovDerivMatrixComplex a b N)⁻¹ * galerkinZeroOrderMatrix a b k c₀ u₀ N x)
    (fun x i ↦ (klibanovDerivMatrixComplex a b N)⁻¹ * galerkinFirstOrderMatrix a b u₀ N x i)
    hA_meas hMA_nonneg hA_bdd hB_meas hMB_nonneg hB_bdd U0
  have hU_eq : ((complexH02VecToSubmodule Ω N U0 : complexH02VecSubmodule Ω N) :
      ComplexH2Vec Ω N) = (U : ComplexH2Vec Ω N) :=
    WithLp.ofLp_injective (p := 2) (funext fun m ↦
      WithLp.ofLp_injective (p := 2) (funext fun j ↦
        TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_injective (by
          dsimp only [U0]
          rw [coe_complexH02VecToSubmodule_apply, coe_complexH02VecSubmoduleToH02_apply])))
  rw [hU_eq] at hres
  exact hcarl U0 (L (U : ComplexH2Vec Ω N)) hres

end ConvergenceEstimate

end Papers.arxiv_2210_09112

end
