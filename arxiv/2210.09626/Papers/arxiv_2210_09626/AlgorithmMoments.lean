module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Agafonov, Brahim Erraji, Martin
   Takáč, "FLECS-CGD: A Federated Learning Second-Order Framework via Compression and Sketching
   with Compressed Gradient Differences", arXiv:2210.09626 (v1),
   https://arxiv.org/abs/2210.09626. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2210_09626.Preliminaries
public import Papers.arxiv_2210_09626.MatrixOperators
public import Papers.arxiv_2210_09626.Algorithm
public import TauCeti.Probability.ProductMeasure
public import TauCeti.Probability.Independence.CondExp
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# FLECS-CGD Total-Expectation Moment Bounds and Inhabitation Witness

Formalization of the total-expectation one-step moment identities and bounds from Appendix C.2
and Appendix C.3 of Agafonov, Erraji, and Takáč (arXiv:2210.09626v1), together with a
non-degenerate multi-step product-measure inhabitation witness for `IsFlecsCgdProcess`.

## Main declarations

* **Total-expectation bounds** (Appendix C.2, `\eqref{eq:cg_lm1_1}`–`\eqref{eq:cg_lm1_7}`;
  Appendix C.3):
  `IsFlecsCgdProcess.integral_gtildeAvg_eq`,
  `IsFlecsCgdProcess.integral_inner_grad_precond_gtildeAvg_eq`,
  `IsFlecsCgdProcess.integral_norm_gtildeAvg_sub_gAvg_sq_le`,
  `IsFlecsCgdProcess.integral_norm_gtildeAvg_sq_le`,
  `IsFlecsCgdProcess.integral_norm_gtildeAvg_sub_grad_sq_le`,
  `IsFlecsCgdProcess.integral_norm_gtildeAvg_sub_hstar_sq_le`,
  `IsFlecsCgdProcess.integral_h_next_eq`,
  `IsFlecsCgdProcess.integral_norm_h_next_sub_sq_le_nonconvex`,
  `IsFlecsCgdProcess.integral_norm_h_next_sub_sq_le_convex`,
  `IsFlecsCgdProcess.integral_norm_h_next_sub_sq_le_of_hasBoundedGradVariance`.
* **Non-degenerate inhabitation witness**: `exists_nontrivial_flecsCgdProcess`.

## Formalization Notes

* In `main.tex` line 550, the left-hand side of the second-moment bound writes
  $\mathbb{E}[\|\tilde{g}_k - h_*^i\|^2]$ instead of $\mathbb{E}[\|\tilde{g}_k - h_*\|^2]$ with
  $h_* = \nabla F(w^*) = 0$ as derived on lines 569–603; `integral_norm_gtildeAvg_sub_hstar_sq_le`
  states the general identity around the worker average $\frac{1}{n}\sum_{i=1}^n h_*^i$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2210_09626

/-! ### Private Bochner-Integral Helpers -/

private lemma integrable_inner_two_real {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

private lemma integrable_sq_norm_of_memLp {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integral_norm_add_sq_eq_of_condExp_zero {Ω H : Type*} {ℱ mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : @Measure Ω mΩ) [IsFiniteMeasure P] (hℱ : ℱ ≤ mΩ)
    {X Y : Ω → H} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX_meas : AEStronglyMeasurable[ℱ] X P) (hY_zero : P[Y | ℱ] =ᵐ[P] 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P = ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  have hintX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := integrable_sq_norm_of_memLp hX
  have hintY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := integrable_sq_norm_of_memLp hY
  have hint_cross : Integrable (fun ω ↦ 2 * ⟪X ω, Y ω⟫_ℝ) P :=
    (integrable_inner_two_real hX hY).const_mul 2
  have hint_in_zero : ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P = 0 := by
    rw [← integral_condExp hℱ]
    exact (integral_congr_ae
      (condExp_inner_eq_zero_of_aestronglyMeasurable_left P hX hY hX_meas hY_zero)).trans
      (by simp)
  have hexpand : ∀ ω : Ω, ‖X ω + Y ω‖ ^ 2 = ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ + ‖Y ω‖ ^ 2 :=
    fun ω ↦ norm_add_sq_real (X ω) (Y ω)
  simp_rw [hexpand]
  rw [integral_add (f := fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ)
    (g := fun ω ↦ ‖Y ω‖ ^ 2) (hintX.add hint_cross) hintY,
    integral_add hintX hint_cross, integral_const_mul, hint_in_zero, mul_zero, add_zero]

/-! ### 1. Total-Expectation Moment Identities and Bounds -/

namespace IsFlecsCgdProcess

section TotalExpectationBounds

variable {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {n d m : ℕ}
  {P : Measure Ω_prob} {ℱ ℋ 𝒢 : Filtration ℕ mΩ}
  {w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {c : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {α γ : ℕ → ℝ} {ω_comp ω_trunc Ω_trunc : ℝ}
  {hessRule : FlecsHessianRule} {dirRule : FlecsDirectionRule}
  {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

local notation "FlecsProc" =>
  IsFlecsCgdProcess P ℱ ℋ 𝒢 w h B S g Y c C α γ ω_comp ω_trunc Ω_trunc hessRule dirRule gradF

private lemma integral_le_of_condExp_le [IsProbabilityMeasure P]
    {ℱ' : MeasurableSpace Ω_prob} (hℱ' : ℱ' ≤ mΩ) (f g : Ω_prob → ℝ)
    (hg : Integrable g P) (hfg : P[f | ℱ'] ≤ᵐ[P] g) {C : ℝ} (hC : ∫ ω, g ω ∂P ≤ C) :
    ∫ ω, f ω ∂P ≤ C := by
  calc
    ∫ ω, f ω ∂P = ∫ ω, P[f | ℱ'] ω ∂P := (integral_condExp hℱ').symm
    _ ≤ ∫ ω, g ω ∂P := integral_mono_ae integrable_condExp hg hfg
    _ ≤ C := hC

private lemma integral_norm_g_sub_vec_sq_le [IsProbabilityMeasure P] (hp : FlecsProc)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ)
    (k : ℕ) (i : Fin n) {v : Ω_prob → EuclideanSpace ℝ (Fin d)}
    (hv_meas : AEStronglyMeasurable[ℋ k] v P) (hv_mem : MemLp v 2 P) :
    ∫ ω, ‖g k i ω - v ω‖ ^ 2 ∂P ≤ ∫ ω, ‖gradF i (w k ω) - v ω‖ ^ 2 ∂P + (σ i) ^ 2 := by
  have hint_gv : Integrable (fun ω ↦ ‖gradF i (w k ω) - v ω‖ ^ 2) P :=
    integrable_sq_norm_of_memLp ((hp.memLp_gradF_w k i).sub hv_mem)
  refine integral_le_of_condExp_le (ℋ.le k) _ (fun ω ↦ ‖gradF i (w k ω) - v ω‖ ^ 2 + (σ i) ^ 2)
    (hint_gv.add (integrable_const _))
    (hp.condExp_norm_g_sub_vec_sq_le hvar k i hv_meas hv_mem) ?_
  rw [integral_add (f := fun ω ↦ ‖gradF i (w k ω) - v ω‖ ^ 2)
    (g := fun _ ↦ (σ i) ^ 2) hint_gv (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Total expectation unbiasedness $\mathbb{E}[\widetilde{g}_k] = \mathbb{E}[\nabla F(w_k)]$. -/
theorem integral_gtildeAvg_eq [IsProbabilityMeasure P] (hp : FlecsProc) (k : ℕ) :
    ∫ ω, flecsProcGtildeAvg c h k ω ∂P = ∫ ω, fedAvgGrad gradF (w k ω) ∂P := by
  calc
    ∫ ω, flecsProcGtildeAvg c h k ω ∂P
      = ∫ ω, P[flecsProcGtildeAvg c h k | 𝒢 k] ω ∂P := (integral_condExp (𝒢.le k)).symm
    _ = ∫ ω, flecsProcGAvg g k ω ∂P := integral_congr_ae (hp.condExp_gtildeAvg_eq k)
    _ = ∫ ω, P[flecsProcGAvg g k | ℋ k] ω ∂P := (integral_condExp (ℋ.le k)).symm
    _ = ∫ ω, fedAvgGrad gradF (w k ω) ∂P := integral_congr_ae (hp.condExp_gAvg_eq k)

/-- Total expectation inner-product identity
$\mathbb{E}[\langle \nabla F(w_k), \mathcal{A}_k \widetilde{g}_k \rangle] =
\mathbb{E}[\langle \nabla F(w_k), \mathcal{A}_k \nabla F(w_k) \rangle]$. -/
theorem integral_inner_grad_precond_gtildeAvg_eq [IsProbabilityMeasure P] (hp : FlecsProc)
    {μ₁ μ₂ : ℝ} (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂) (k : ℕ) :
    ∫ ω, ⟪fedAvgGrad gradF (w k ω),
      (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGtildeAvg c h k ω)⟫_ℝ ∂P =
    ∫ ω, ⟪fedAvgGrad gradF (w k ω),
      (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (fedAvgGrad gradF (w k ω))⟫_ℝ ∂P := by
  calc
    ∫ ω, ⟪fedAvgGrad gradF (w k ω),
        (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (flecsProcGtildeAvg c h k ω)⟫_ℝ ∂P
      = ∫ ω, P[fun ω' ↦ ⟪fedAvgGrad gradF (w k ω'),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω').toEuclideanLin
            (flecsProcGtildeAvg c h k ω')⟫_ℝ | 𝒢 k] ω ∂P :=
        (integral_condExp (𝒢.le k)).symm
    _ = ∫ ω, ⟪fedAvgGrad gradF (w k ω),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (flecsProcGAvg g k ω)⟫_ℝ ∂P :=
        integral_congr_ae (hp.condExp_inner_grad_precond_gtildeAvg_eq hbnd k)
    _ = ∫ ω, P[fun ω' ↦ ⟪fedAvgGrad gradF (w k ω'),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω').toEuclideanLin
            (flecsProcGAvg g k ω')⟫_ℝ | ℋ k] ω ∂P :=
        (integral_condExp (ℋ.le k)).symm
    _ = ∫ ω, ⟪fedAvgGrad gradF (w k ω),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (fedAvgGrad gradF (w k ω))⟫_ℝ ∂P :=
        integral_congr_ae (hp.condExp_inner_grad_precond_gAvg_eq hbnd k)

/-- Total expectation variance bound
$\mathbb{E}[\|\widetilde{g}_k - g_k\|^2] \le
\frac{\omega_{\mathrm{comp}}}{n^2} \sum_{i=1}^n \mathbb{E}[\|g_k^i - h_k^i\|^2]$. -/
theorem integral_norm_gtildeAvg_sub_gAvg_sq_le [IsProbabilityMeasure P] (hp : FlecsProc) (k : ℕ) :
    ∫ ω, ‖flecsProcGtildeAvg c h k ω - flecsProcGAvg g k ω‖ ^ 2 ∂P ≤
      (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P := by
  have hint_term : ∀ i : Fin n, Integrable (fun ω ↦ ‖g k i ω - h k i ω‖ ^ 2) P := fun i ↦
    integrable_sq_norm_of_memLp ((hp.memLp_g k i).sub (hp.memLp_h k i))
  refine integral_le_of_condExp_le (𝒢.le k) _
    (fun ω ↦ (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖g k i ω - h k i ω‖ ^ 2)
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint_term i).const_mul (ω_comp / (n : ℝ) ^ 2))
    (hp.condExp_norm_gtildeAvg_sub_gAvg_sq_le k) ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]

/-- Total expectation second-moment bound for $\widetilde{g}_k$:
$\mathbb{E}[\|\widetilde{g}_k\|^2] \le \mathbb{E}[\|\nabla F(w_k)\|^2] +
\frac{\omega_{\mathrm{comp}}}{n^2} \sum_{i=1}^n \mathbb{E}[\|g_k^i - h_k^i\|^2] +
\frac{\sigma^2}{n}$. -/
theorem integral_norm_gtildeAvg_sq_le [IsProbabilityMeasure P] (hp : FlecsProc)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
        (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P +
        avgVarBound σ / (n : ℝ) := by
  have hint_gAvg : Integrable (fun ω ↦ ‖flecsProcGAvg g k ω‖ ^ 2) P :=
    integrable_sq_norm_of_memLp (hp.memLp_gAvg k)
  have hint_term : ∀ i : Fin n, Integrable (fun ω ↦ ‖g k i ω - h k i ω‖ ^ 2) P := fun i ↦
    integrable_sq_norm_of_memLp ((hp.memLp_g k i).sub (hp.memLp_h k i))
  have hint_sum :
      Integrable (fun ω ↦ (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖g k i ω - h k i ω‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_term i).const_mul (ω_comp / (n : ℝ) ^ 2)
  have hint_grad : Integrable (fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2) P :=
    integrable_sq_norm_of_memLp (hp.memLp_fedAvgGrad_w k)
  have h1 : ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖flecsProcGAvg g k ω‖ ^ 2 ∂P +
        (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P := by
    refine integral_le_of_condExp_le (𝒢.le k) _
      (fun ω ↦ ‖flecsProcGAvg g k ω‖ ^ 2 +
        (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖g k i ω - h k i ω‖ ^ 2)
      (hint_gAvg.add hint_sum) (hp.condExp_norm_gtildeAvg_sq_le k) ?_
    rw [integral_add (f := fun ω ↦ ‖flecsProcGAvg g k ω‖ ^ 2)
      (g := fun ω ↦ (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖g k i ω - h k i ω‖ ^ 2)
      hint_gAvg hint_sum, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  have h2 : ∫ ω, ‖flecsProcGAvg g k ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P + avgVarBound σ / (n : ℝ) := by
    refine integral_le_of_condExp_le (ℋ.le k) _
      (fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2 + avgVarBound σ / (n : ℝ))
      (hint_grad.add (integrable_const _)) (hp.condExp_norm_gAvg_sq_le hvar k) ?_
    rw [integral_add (f := fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2)
      (g := fun _ ↦ avgVarBound σ / (n : ℝ)) hint_grad (integrable_const _),
      integral_const, probReal_univ, one_smul]
  linarith

private lemma integral_norm_gtildeAvg_sub_grad_sq_eq_add [IsProbabilityMeasure P] (hp : FlecsProc)
    (k : ℕ) :
    ∫ ω, ‖flecsProcGtildeAvg c h k ω - fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P =
      ∫ ω, ‖flecsProcGAvg g k ω - fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
        ∫ ω, ‖flecsProcGtildeAvg c h k ω - flecsProcGAvg g k ω‖ ^ 2 ∂P := by
  have hY_zero : P[fun ω ↦ flecsProcGtildeAvg c h k ω - flecsProcGAvg g k ω | 𝒢 k] =ᵐ[P] 0 := by
    have hsub := condExp_sub ((hp.memLp_gtildeAvg k).integrable one_le_two)
      ((hp.memLp_gAvg k).integrable one_le_two) (𝒢 k)
    have hself := condExp_of_aestronglyMeasurable' (𝒢.le k) (hp.aestronglyMeasurable_gAvg k)
      ((hp.memLp_gAvg k).integrable one_le_two)
    filter_upwards [hsub, hp.condExp_gtildeAvg_eq k, hself] with ω hs hm hsf
    change P[flecsProcGtildeAvg c h k - flecsProcGAvg g k | 𝒢 k] ω = 0
    rw [hs, Pi.sub_apply, hm, hsf, sub_self]
  have heq : (fun ω ↦ ‖flecsProcGtildeAvg c h k ω - fedAvgGrad gradF (w k ω)‖ ^ 2) =
      fun ω ↦ ‖(flecsProcGAvg g k ω - fedAvgGrad gradF (w k ω)) +
        (flecsProcGtildeAvg c h k ω - flecsProcGAvg g k ω)‖ ^ 2 := by
    ext ω; simp only [sub_add_sub_cancel']
  rw [heq]
  exact integral_norm_add_sq_eq_of_condExp_zero P (𝒢.le k)
    ((hp.memLp_gAvg k).sub (hp.memLp_fedAvgGrad_w k))
    ((hp.memLp_gtildeAvg k).sub (hp.memLp_gAvg k))
    ((hp.aestronglyMeasurable_gAvg k).sub
      ((hp.aestronglyMeasurable_fedAvgGrad_w k).mono (hp.ℋ_le_𝒢 k))) hY_zero

/-- Total expectation gradient estimation error bound:
$\mathbb{E}[\|\widetilde{g}_k - \nabla F(w_k)\|^2] \le
\frac{\omega_{\mathrm{comp}}}{n^2} \sum_{i=1}^n \mathbb{E}[\|\nabla f_i(w_k) - h_k^i\|^2] +
(1 + \omega_{\mathrm{comp}})\frac{\sigma^2}{n}$. -/
theorem integral_norm_gtildeAvg_sub_grad_sq_le [IsProbabilityMeasure P] (hp : FlecsProc)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    ∫ ω, ‖flecsProcGtildeAvg c h k ω - fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P ≤
      (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P +
        (1 + ω_comp) * (avgVarBound σ / (n : ℝ)) := by
  have hsplit := integral_norm_gtildeAvg_sub_grad_sq_eq_add hp k
  have hX_le : ∫ ω, ‖flecsProcGAvg g k ω - fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P ≤
      avgVarBound σ / (n : ℝ) :=
    integral_le_of_condExp_le (ℋ.le k) _ _ (integrable_const _)
      (hp.condExp_norm_gAvg_sub_grad_sq_le hvar k) (by simp [probReal_univ])
  have hworker_le : ∀ i : Fin n,
      ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P + (σ i) ^ 2 := fun i ↦
    integral_norm_g_sub_vec_sq_le hp hvar k i
      ((hp.stronglyMeasurable_h k i).mono (hp.le_ℋ k)).aestronglyMeasurable (hp.memLp_h k i)
  have hY_le := hp.integral_norm_gtildeAvg_sub_gAvg_sq_le k
  have hsum_le :
      (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P ≤
        (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P +
          ω_comp * (avgVarBound σ / (n : ℝ)) := by
    have h1 : (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P ≤
        (ω_comp / (n : ℝ) ^ 2) *
          ∑ i : Fin n, (∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P + (σ i) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hworker_le i)
        (div_nonneg hp.omega_comp_nonneg (sq_nonneg (n : ℝ)))
    rw [Finset.sum_add_distrib, mul_add] at h1
    have hsig : (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, (σ i) ^ 2 =
        ω_comp * (avgVarBound σ / (n : ℝ)) := by
      rw [avgVarBound_def, div_eq_mul_inv, div_eq_mul_inv]; ring
    linarith
  linarith

/-- Total expectation second-moment bound around a reference worker gradient family $h_*$:
$\mathbb{E}[\|\widetilde{g}_k - \frac{1}{n}\sum_{i=1}^n h_*^i\|^2] \le
\frac{2\omega_{\mathrm{comp}}}{n^2}\sum_{i=1}^n \mathbb{E}[\|h_k^i - h_*^i\|^2] +
\left(\frac{2\omega_{\mathrm{comp}}}{n} + 1\right)\frac{1}{n}\sum_{i=1}^n
\mathbb{E}[\|\nabla f_i(w_k) - h_*^i\|^2] + (1 + \omega_{\mathrm{comp}})\frac{\sigma^2}{n}$. -/
theorem integral_norm_gtildeAvg_sub_hstar_sq_le [IsProbabilityMeasure P] (hp : FlecsProc)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ)
    (k : ℕ) (h_star : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖flecsProcGtildeAvg c h k ω - (n : ℝ)⁻¹ • ∑ i : Fin n, h_star i‖ ^ 2 ∂P ≤
      (2 * ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
        (2 * ω_comp / (n : ℝ) + 1) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) +
        (1 + ω_comp) * (avgVarBound σ / (n : ℝ)) := by
  let h_bar : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, h_star i
  let X : Ω_prob → EuclideanSpace ℝ (Fin d) := fun ω ↦ fedAvgGrad gradF (w k ω) - h_bar
  let Y_err : Ω_prob → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ flecsProcGtildeAvg c h k ω - fedAvgGrad gradF (w k ω)
  have hY_zero : P[Y_err | ℋ k] =ᵐ[P] 0 := by
    have hgtilde_H : P[flecsProcGtildeAvg c h k | ℋ k] =ᵐ[P] fun ω ↦ fedAvgGrad gradF (w k ω) := by
      have htower :
          P[P[flecsProcGtildeAvg c h k | 𝒢 k] | ℋ k] =ᵐ[P] P[flecsProcGtildeAvg c h k | ℋ k] :=
        condExp_condExp_of_le (hp.ℋ_le_𝒢 k) (𝒢.le k)
      exact htower.symm.trans ((condExp_congr_ae (hp.condExp_gtildeAvg_eq k)).trans
        (hp.condExp_gAvg_eq k))
    have hsub := condExp_sub ((hp.memLp_gtildeAvg k).integrable one_le_two)
      ((hp.memLp_fedAvgGrad_w k).integrable one_le_two) (ℋ k)
    have hself := condExp_of_aestronglyMeasurable' (ℋ.le k)
      (hp.aestronglyMeasurable_fedAvgGrad_w k) ((hp.memLp_fedAvgGrad_w k).integrable one_le_two)
    filter_upwards [hsub, hgtilde_H, hself] with ω hs hm hsf
    change P[flecsProcGtildeAvg c h k - fun ω' ↦ fedAvgGrad gradF (w k ω') | ℋ k] ω = 0
    rw [hs, Pi.sub_apply, hm, hsf, sub_self]
  have hsplit : ∫ ω, ‖flecsProcGtildeAvg c h k ω - h_bar‖ ^ 2 ∂P =
      ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Y_err ω‖ ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖flecsProcGtildeAvg c h k ω - h_bar‖ ^ 2) =
        fun ω ↦ ‖X ω + Y_err ω‖ ^ 2 := by ext ω; simp only [X, Y_err, sub_add_sub_cancel']
    rw [heq]
    exact integral_norm_add_sq_eq_of_condExp_zero P (ℋ.le k)
      ((hp.memLp_fedAvgGrad_w k).sub (memLp_const h_bar))
      ((hp.memLp_gtildeAvg k).sub (hp.memLp_fedAvgGrad_w k))
      ((hp.aestronglyMeasurable_fedAvgGrad_w k).sub aestronglyMeasurable_const) hY_zero
  have hint_gh : ∀ i : Fin n, Integrable (fun ω ↦ ‖gradF i (w k ω) - h_star i‖ ^ 2) P := fun i ↦
    integrable_sq_norm_of_memLp ((hp.memLp_gradF_w k i).sub (memLp_const (h_star i)))
  have hX_le : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P := by
    have hpt : ∀ ω : Ω_prob,
        ‖X ω‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2 := by
      intro ω
      have hrew : X ω = (n : ℝ)⁻¹ • ∑ i : Fin n, (gradF i (w k ω) - h_star i) := by
        simp [X, h_bar, fedAvgGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hrew]
      exact norm_avg_sq_le_avg_norm_sq fun i ↦ gradF i (w k ω) - h_star i
    calc
      ∫ ω, ‖X ω‖ ^ 2 ∂P
        ≤ ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2) ∂P :=
          integral_mono (integrable_sq_norm_of_memLp
            ((hp.memLp_fedAvgGrad_w k).sub (memLp_const h_bar)))
            ((integrable_finsetSum Finset.univ fun i _ ↦ hint_gh i).const_mul (n : ℝ)⁻¹) hpt
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_gh i]
  have hint_hh : ∀ i : Fin n, Integrable (fun ω ↦ ‖h k i ω - h_star i‖ ^ 2) P := fun i ↦
    integrable_sq_norm_of_memLp ((hp.memLp_h k i).sub (memLp_const (h_star i)))
  have hpara : ∀ i : Fin n,
      ∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P +
          2 * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P := by
    intro i
    have hpt : ∀ ω : Ω_prob,
        ‖gradF i (w k ω) - h k i ω‖ ^ 2 ≤
          2 * ‖gradF i (w k ω) - h_star i‖ ^ 2 + 2 * ‖h k i ω - h_star i‖ ^ 2 := by
      intro ω
      have hsub : gradF i (w k ω) - h k i ω =
          (gradF i (w k ω) - h_star i) - (h k i ω - h_star i) := by abel
      rw [hsub]
      exact norm_sub_sq_le_two_mul_norm_sq _ _
    calc
      ∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * ‖gradF i (w k ω) - h_star i‖ ^ 2 + 2 * ‖h k i ω - h_star i‖ ^ 2) ∂P :=
          integral_mono (integrable_sq_norm_of_memLp ((hp.memLp_gradF_w k i).sub (hp.memLp_h k i)))
            ((hint_gh i).const_mul 2 |>.add ((hint_hh i).const_mul 2)) hpt
      _ = 2 * ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P +
            2 * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P := by
          rw [integral_add (f := fun ω ↦ 2 * ‖gradF i (w k ω) - h_star i‖ ^ 2)
            (g := fun ω ↦ 2 * ‖h k i ω - h_star i‖ ^ 2)
            ((hint_gh i).const_mul 2) ((hint_hh i).const_mul 2),
            integral_const_mul, integral_const_mul]
  have hY_le := hp.integral_norm_gtildeAvg_sub_grad_sq_le hvar k
  have hsum_para :
      (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P ≤
        (2 * ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
          (2 * ω_comp / (n : ℝ)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) := by
    have h1 : (ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h k i ω‖ ^ 2 ∂P ≤
        (ω_comp / (n : ℝ) ^ 2) *
          ∑ i : Fin n, (2 * ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P +
            2 * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpara i)
        (div_nonneg hp.omega_comp_nonneg (sq_nonneg (n : ℝ)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hident :
        (ω_comp / (n : ℝ) ^ 2) *
            (2 * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P +
              2 * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P) =
          (2 * ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
            (2 * ω_comp / (n : ℝ)) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq]; ring
    linarith
  change ∫ ω, ‖flecsProcGtildeAvg c h k ω - h_bar‖ ^ 2 ∂P ≤ _
  linarith

/-- Total expectation identity for the worker gradient-shift memory:
$\mathbb{E}[h_{k+1}^i] = (1 - \gamma_k)\mathbb{E}[h_k^i] + \gamma_k \mathbb{E}[g_k^i]$. -/
theorem integral_h_next_eq [IsProbabilityMeasure P] (hp : FlecsProc) (k : ℕ) (i : Fin n) :
    ∫ ω, h (k + 1) i ω ∂P = (1 - γ k) • ∫ ω, h k i ω ∂P + γ k • ∫ ω, g k i ω ∂P := by
  have hint_h : Integrable (fun ω ↦ (1 - γ k) • h k i ω) P :=
    ((hp.memLp_h k i).const_smul (1 - γ k)).integrable one_le_two
  have hint_g : Integrable (fun ω ↦ γ k • g k i ω) P :=
    ((hp.memLp_g k i).const_smul (γ k)).integrable one_le_two
  calc
    ∫ ω, h (k + 1) i ω ∂P
      = ∫ ω, P[h (k + 1) i | 𝒢 k] ω ∂P := (integral_condExp (𝒢.le k)).symm
    _ = ∫ ω, ((1 - γ k) • h k i ω + γ k • g k i ω) ∂P :=
        integral_congr_ae (hp.condExp_h_next_eq k i)
    _ = (1 - γ k) • ∫ ω, h k i ω ∂P + γ k • ∫ ω, g k i ω ∂P := by
        rw [integral_add (f := fun ω ↦ (1 - γ k) • h k i ω) (g := fun ω ↦ γ k • g k i ω)
          hint_h hint_g, integral_smul, integral_smul]

/-- Total expectation one-step memory error bound (general / nonconvex step-size form):
$\mathbb{E}[\|h_{k+1}^i - h_*^i\|^2] \le (1 - \gamma_k)\mathbb{E}[\|h_k^i - h_*^i\|^2] +
\gamma_k \mathbb{E}[\|g_k^i - h_*^i\|^2] +
(\gamma_k^2 \omega_{\mathrm{comp}} - \gamma_k(1 - \gamma_k))\mathbb{E}[\|g_k^i - h_k^i\|^2]$. -/
theorem integral_norm_h_next_sub_sq_le_nonconvex [IsProbabilityMeasure P] (hp : FlecsProc)
    (k : ℕ) (i : Fin n) (h_star : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
      (1 - γ k) * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
        γ k * ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P +
        ((γ k) ^ 2 * ω_comp - γ k * (1 - γ k)) * ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P := by
  have hint1 : Integrable (fun ω ↦ ‖h k i ω - h_star i‖ ^ 2) P :=
    integrable_sq_norm_of_memLp ((hp.memLp_h k i).sub (memLp_const (h_star i)))
  have hint2 : Integrable (fun ω ↦ ‖g k i ω - h_star i‖ ^ 2) P :=
    integrable_sq_norm_of_memLp ((hp.memLp_g k i).sub (memLp_const (h_star i)))
  have hint3 : Integrable (fun ω ↦ ‖g k i ω - h k i ω‖ ^ 2) P :=
    integrable_sq_norm_of_memLp ((hp.memLp_g k i).sub (hp.memLp_h k i))
  have hint12 : Integrable (fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2 +
      γ k * ‖g k i ω - h_star i‖ ^ 2) P :=
    (hint1.const_mul (1 - γ k)).add (hint2.const_mul (γ k))
  let c₃ := (γ k) ^ 2 * ω_comp - γ k * (1 - γ k)
  refine integral_le_of_condExp_le (𝒢.le k) _
    (fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2 + γ k * ‖g k i ω - h_star i‖ ^ 2 +
      c₃ * ‖g k i ω - h k i ω‖ ^ 2)
    (hint12.add (hint3.const_mul c₃))
    (hp.condExp_norm_h_next_sub_sq_le_nonconvex k i h_star) ?_
  rw [integral_add
      (f := fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2 + γ k * ‖g k i ω - h_star i‖ ^ 2)
      (g := fun ω ↦ c₃ * ‖g k i ω - h k i ω‖ ^ 2) hint12 (hint3.const_mul c₃),
    integral_add (f := fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2)
      (g := fun ω ↦ γ k * ‖g k i ω - h_star i‖ ^ 2)
      (hint1.const_mul (1 - γ k)) (hint2.const_mul (γ k)),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Total expectation one-step memory error bound under `0 ≤ γ k` and `γ k * (ω_comp + 1) ≤ 1`:
$\mathbb{E}[\|h_{k+1}^i - h_*^i\|^2] \le (1 - \gamma_k)\mathbb{E}[\|h_k^i - h_*^i\|^2] +
\gamma_k \mathbb{E}[\|g_k^i - h_*^i\|^2]$. -/
theorem integral_norm_h_next_sub_sq_le_convex [IsProbabilityMeasure P] (hp : FlecsProc)
    (k : ℕ) (i : Fin n) (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    (hγ0 : 0 ≤ γ k) (hγ1 : γ k * (ω_comp + 1) ≤ 1) :
    ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
      (1 - γ k) * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
        γ k * ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P := by
  have hint1 : Integrable (fun ω ↦ ‖h k i ω - h_star i‖ ^ 2) P :=
    integrable_sq_norm_of_memLp ((hp.memLp_h k i).sub (memLp_const (h_star i)))
  have hint2 : Integrable (fun ω ↦ ‖g k i ω - h_star i‖ ^ 2) P :=
    integrable_sq_norm_of_memLp ((hp.memLp_g k i).sub (memLp_const (h_star i)))
  refine integral_le_of_condExp_le (𝒢.le k) _
    (fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2 + γ k * ‖g k i ω - h_star i‖ ^ 2)
    ((hint1.const_mul (1 - γ k)).add (hint2.const_mul (γ k)))
    (hp.condExp_norm_h_next_sub_sq_le_convex k i h_star hγ0 hγ1) ?_
  rw [integral_add (f := fun ω ↦ (1 - γ k) * ‖h k i ω - h_star i‖ ^ 2)
    (g := fun ω ↦ γ k * ‖g k i ω - h_star i‖ ^ 2)
    (hint1.const_mul (1 - γ k)) (hint2.const_mul (γ k)),
    integral_const_mul, integral_const_mul]

/-- Total expectation one-step memory error bound combining `integral_norm_h_next_sub_sq_le_convex`
with `HasBoundedGradVariance`:
$\mathbb{E}[\|h_{k+1}^i - h_*^i\|^2] \le (1 - \gamma_k)\mathbb{E}[\|h_k^i - h_*^i\|^2] +
\gamma_k \mathbb{E}[\|\nabla f_i(w_k) - h_*^i\|^2] + \gamma_k \sigma_i^2$. -/
theorem integral_norm_h_next_sub_sq_le_of_hasBoundedGradVariance [IsProbabilityMeasure P]
    (hp : FlecsProc) {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ)
    (k : ℕ) (i : Fin n) (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    (hγ0 : 0 ≤ γ k) (hγ1 : γ k * (ω_comp + 1) ≤ 1) :
    ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
      (1 - γ k) * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
        γ k * ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P + γ k * (σ i) ^ 2 := by
  have hg_le := integral_norm_g_sub_vec_sq_le hp hvar k i aestronglyMeasurable_const
    (memLp_const (h_star i))
  have hconv := hp.integral_norm_h_next_sub_sq_le_convex k i h_star hγ0 hγ1
  have hmul := mul_le_mul_of_nonneg_left hg_le hγ0
  linarith

end TotalExpectationBounds

end IsFlecsCgdProcess

/-! ### 2. Non-Degenerate Multi-Step Product-Measure Inhabitation Witness -/

section Witness

private abbrev WitnessStep : Type := (Fin 2 → Bool) × (Fin 2 → Bool)
private abbrev WitnessSpace : Type := ℕ → WitnessStep

private noncomputable def witnessCoinPairMeasure : Measure (Fin 2 → Bool) :=
  Measure.pi (fun _ : Fin 2 ↦ Optimization.fairCoinMeasure)

private instance : IsProbabilityMeasure witnessCoinPairMeasure := by
  dsimp [witnessCoinPairMeasure]; infer_instance

private noncomputable def witnessStepMeasure : Measure WitnessStep :=
  witnessCoinPairMeasure.prod witnessCoinPairMeasure

private instance : IsProbabilityMeasure witnessStepMeasure := by
  dsimp [witnessStepMeasure]; infer_instance

private noncomputable def witnessMeasure : Measure WitnessSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ witnessStepMeasure)

private instance : IsProbabilityMeasure witnessMeasure := by
  dsimp [witnessMeasure]; infer_instance

private def witnessCoord (p : ℕ × Bool) (ω : WitnessSpace) : Fin 2 → Bool :=
  cond p.2 (ω p.1).2 (ω p.1).1

private lemma measurable_witnessCoord (p : ℕ × Bool) : Measurable (witnessCoord p) := by
  rcases p with ⟨k, b⟩
  cases b
  · exact measurable_fst.comp (measurable_pi_apply k)
  · exact measurable_snd.comp (measurable_pi_apply k)

private def witnessCondSwap (s : WitnessStep) (b : Bool) : Fin 2 → Bool := cond b s.2 s.1

private lemma measurable_witnessCondSwap : Measurable witnessCondSwap := by
  refine measurable_pi_iff.mpr fun b ↦ ?_
  cases b <;> [exact measurable_fst; exact measurable_snd]

private lemma witnessStepMeasure_map_cond :
    witnessStepMeasure.map witnessCondSwap =
      Measure.pi (fun _ : Bool ↦ witnessCoinPairMeasure) := by
  refine (Measure.pi_eq fun s ms ↦ ?_).symm
  rw [Measure.map_apply measurable_witnessCondSwap (.univ_pi ms)]
  have hpre : witnessCondSwap ⁻¹' (Set.univ.pi s) = s false ×ˢ s true := by
    ext ⟨x, y⟩
    simp only [witnessCondSwap, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_prod, Bool.forall_bool, Bool.cond_false, Bool.cond_true]
  rw [hpre, witnessStepMeasure, Measure.prod_prod, Fintype.prod_bool, mul_comm]

private lemma witnessMeasure_map_witnessCoord_all :
    witnessMeasure.map (fun ω (p : ℕ × Bool) ↦ witnessCoord p ω) =
      Measure.infinitePi (fun _ : ℕ × Bool ↦ witnessCoinPairMeasure) := by
  have h1 : witnessMeasure.map (fun ω k ↦ witnessCondSwap (ω k)) =
      Measure.infinitePi
        (fun _ : ℕ ↦ Measure.infinitePi (fun _ : Bool ↦ witnessCoinPairMeasure)) := by
    rw [witnessMeasure,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ witnessStepMeasure)
        (fun _ ↦ measurable_witnessCondSwap)]
    refine congrArg Measure.infinitePi (funext fun _ ↦ ?_)
    rw [witnessStepMeasure_map_cond, ← Measure.infinitePi_eq_pi]
  have hcomp : (fun ω (p : ℕ × Bool) ↦ witnessCoord p ω) =
      (MeasurableEquiv.curry ℕ Bool (Fin 2 → Bool)).symm ∘
        (fun ω k ↦ witnessCondSwap (ω k)) := by
    ext ω ⟨k, b⟩; rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), h1]
  exact Measure.infinitePi_map_curry_symm (fun (_ : ℕ) (_ : Bool) ↦ witnessCoinPairMeasure)

private lemma witnessMeasure_map_witnessCoord (p : ℕ × Bool) :
    witnessMeasure.map (witnessCoord p) = witnessCoinPairMeasure := by
  have hcomp : witnessCoord p = (Function.eval p) ∘ (fun ω q ↦ witnessCoord q ω) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply p)
    (measurable_pi_iff.mpr measurable_witnessCoord), witnessMeasure_map_witnessCoord_all]
  exact Measure.infinitePi_map_eval (fun _ : ℕ × Bool ↦ witnessCoinPairMeasure) p

private lemma iIndepFun_witnessCoord :
    ProbabilityTheory.iIndepFun witnessCoord witnessMeasure := by
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map measurable_witnessCoord,
    witnessMeasure_map_witnessCoord_all]
  exact congrArg Measure.infinitePi (funext fun p ↦ (witnessMeasure_map_witnessCoord p).symm)

private noncomputable def witnessℱ :
    Filtration ℕ (inferInstance : MeasurableSpace WitnessSpace) where
  seq k := TauCeti.Probability.blockSigma witnessCoord {p : ℕ × Bool | p.1 < k}
  mono' _ _ hjk := TauCeti.Probability.blockSigma_mono fun _ hp ↦ lt_of_lt_of_le hp hjk
  le' _ := TauCeti.Probability.blockSigma_le _ fun p _ ↦ measurable_witnessCoord p

private noncomputable def witness𝒢 :
    Filtration ℕ (inferInstance : MeasurableSpace WitnessSpace) where
  seq k := TauCeti.Probability.blockSigma witnessCoord ({p : ℕ × Bool | p.1 < k} ∪ {(k, false)})
  mono' j k hjk := by
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · refine TauCeti.Probability.blockSigma_mono fun p hp ↦ Or.inl ?_
      rcases hp with hp | rfl
      · exact lt_trans hp hlt
      · exact hlt
  le' _ := TauCeti.Probability.blockSigma_le _ fun p _ ↦ measurable_witnessCoord p

private def witnessPrefix (k : ℕ) (ω : WitnessSpace) : Fin k → WitnessStep := fun t ↦ ω t.1

private lemma measurable_witnessPrefix (k : ℕ) : Measurable[witnessℱ k] (witnessPrefix k) := by
  refine Measurable.of_comap_le ?_
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  have hf : Measurable[witnessℱ k] (fun ω : WitnessSpace ↦ (ω t.1).1) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord)
      (S := {p : ℕ × Bool | p.1 < k}) (i := (t.1, false)) t.2
  have hs : Measurable[witnessℱ k] (fun ω : WitnessSpace ↦ (ω t.1).2) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord)
      (S := {p : ℕ × Bool | p.1 < k}) (i := (t.1, true)) t.2
  exact (hf.prodMk hs).comap_le

private def witnessGPrefix (k : ℕ) (ω : WitnessSpace) :
    (Fin k → WitnessStep) × (Fin 2 → Bool) :=
  (witnessPrefix k ω, witnessCoord (k, false) ω)

private lemma measurable_witnessGPrefix (k : ℕ) : Measurable[witness𝒢 k] (witnessGPrefix k) :=
  ((measurable_witnessPrefix k).mono
    (TauCeti.Probability.blockSigma_mono Set.subset_union_left) le_rfl).prodMk
    (TauCeti.Probability.measurable_blockSigma_of_mem (Or.inr rfl))

private lemma indep_witnessCoord_blockSigma {idx : ℕ × Bool} {T : Set (ℕ × Bool)}
    (hdisj : idx ∉ T) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (witnessCoord idx) inferInstance)
      (TauCeti.Probability.blockSigma witnessCoord T) witnessMeasure := by
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    iIndepFun_witnessCoord measurable_witnessCoord (Set.disjoint_singleton_left.mpr hdisj)
  have hsing : TauCeti.Probability.blockSigma witnessCoord ({idx} : Set (ℕ × Bool)) =
      MeasurableSpace.comap (witnessCoord idx) inferInstance := by
    rw [TauCeti.Probability.blockSigma_def, iSup_singleton]
  rwa [hsing] at hind

private lemma integrable_of_fintype_domain {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → E) :
    Integrable f μ := by
  cases nonempty_fintype α
  exact Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
    (∑ a : α, ‖f a‖) (ae_of_all _ fun a ↦
      Finset.single_le_sum (fun b _ ↦ norm_nonneg (f b)) (Finset.mem_univ a))

private lemma stronglyMeasurable_comp_finite {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [TopologicalSpace E]
    {m : MeasurableSpace WitnessSpace} {X : WitnessSpace → α} (hX : Measurable[m] X)
    (f : α → E) :
    StronglyMeasurable[m] (fun ω ↦ f (X ω)) := by
  cases nonempty_fintype α
  exact (StronglyMeasurable.of_discrete (f := f)).comp_measurable hX

private lemma memLp_comp_fintype {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    {X : WitnessSpace → α} (hX : Measurable X) (f : α → E) :
    MemLp (fun ω ↦ f (X ω)) 2 witnessMeasure := by
  cases nonempty_fintype α
  refine MemLp.of_bound
    (stronglyMeasurable_comp_finite hX f).aestronglyMeasurable
    (∑ a : α, ‖f a‖) (ae_of_all _ fun ω ↦ ?_)
  exact Finset.single_le_sum (fun b _ ↦ norm_nonneg (f b)) (Finset.mem_univ (X ω))

private lemma condExp_witness_ℋ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    (k : ℕ) (φ : (Fin k → WitnessStep) × (Fin 2 → Bool) → E) :
    witnessMeasure[fun ω ↦ φ (witnessPrefix k ω, witnessCoord (k, false) ω) | witnessℱ k]
      =ᵐ[witnessMeasure] fun ω ↦ ∫ y, φ (witnessPrefix k ω, y) ∂witnessCoinPairMeasure := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (witnessℱ.le k) (measurable_witnessPrefix k) (measurable_witnessCoord (k, false))
    (indep_witnessCoord_blockSigma (by simp : (k, false) ∉ {p : ℕ × Bool | p.1 < k}))
    ((measurable_of_countable φ).stronglyMeasurable)
    ((memLp_comp_fintype
      (((measurable_witnessPrefix k).mono (witnessℱ.le k) le_rfl).prodMk
        (measurable_witnessCoord (k, false))) φ).integrable one_le_two)
  refine hce.trans (ae_of_all _ fun ω ↦ ?_)
  rw [witnessMeasure_map_witnessCoord (k, false)]

private lemma condExp_witness_𝒢 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    (k : ℕ) (φ : ((Fin k → WitnessStep) × (Fin 2 → Bool)) × (Fin 2 → Bool) → E) :
    witnessMeasure[fun ω ↦ φ (witnessGPrefix k ω, witnessCoord (k, true) ω) | witness𝒢 k]
      =ᵐ[witnessMeasure] fun ω ↦ ∫ y, φ (witnessGPrefix k ω, y) ∂witnessCoinPairMeasure := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (witness𝒢.le k) (measurable_witnessGPrefix k) (measurable_witnessCoord (k, true))
    (indep_witnessCoord_blockSigma
      (by simp : (k, true) ∉ ({p : ℕ × Bool | p.1 < k} ∪ {(k, false)})))
    ((measurable_of_countable φ).stronglyMeasurable)
    ((memLp_comp_fintype
      (((measurable_witnessGPrefix k).mono (witness𝒢.le k) le_rfl).prodMk
        (measurable_witnessCoord (k, true))) φ).integrable one_le_two)
  refine hce.trans (ae_of_all _ fun ω ↦ ?_)
  rw [witnessMeasure_map_witnessCoord (k, true)]

private def witnessE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private lemma norm_witnessE0 : ‖witnessE0‖ = 1 := by simp [witnessE0]

private def witnessCenter (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then witnessE0 else -witnessE0

private def witnessObj (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖w - witnessCenter i‖ ^ 2

private def witnessGrad (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  w - witnessCenter i

private lemma hasGradientAt_half_norm_sq_sub (c x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w - c‖ ^ 2) (x - c) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const c x)).congr_fderiv (by ext v; simp)
  refine ((h1.norm_sq).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, innerSL_apply_apply ℝ]
  ring

private lemma witnessObj_quad_ident (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    witnessObj i y = witnessObj i x + ⟪witnessGrad i x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  simp only [witnessObj, witnessGrad]
  have hnorm := norm_add_sq_real (x - witnessCenter i) (y - x)
  have hsub : (x - witnessCenter i) + (y - x) = y - witnessCenter i := by abel
  rw [hsub, norm_sub_rev y x] at hnorm
  linarith

private lemma witnessObj_isStronglyConvexDiff (i : Fin 2) :
    IsStronglyConvexDiff 1 (witnessObj i) (witnessGrad i) :=
  ⟨zero_lt_one, fun x ↦ hasGradientAt_half_norm_sq_sub (witnessCenter i) x,
    fun x y ↦ by linarith [witnessObj_quad_ident i x y]⟩

private lemma witnessObj_isLSmoothDiff (i : Fin 2) :
    IsLSmoothDiff 1 (witnessObj i) (witnessGrad i) :=
  ⟨zero_lt_one, (witnessObj_isStronglyConvexDiff i).hasGradientAt,
    fun x y ↦ by linarith [witnessObj_quad_ident i x y]⟩

private lemma witnessGrad_hasBoundedDissimilarity :
    HasBoundedDissimilarity witnessGrad 1 := by
  refine ⟨zero_le_one, fun x ↦ ?_⟩
  have havg : fedAvgGrad witnessGrad x = x := by
    rw [fedAvgGrad_def, Fin.sum_univ_two]
    simp only [witnessGrad, witnessCenter, ↓reduceIte, Fin.isValue, one_ne_zero]
    have hsum : (x - witnessE0) + (x - -witnessE0) = (2 : ℝ) • x := by rw [two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  rw [Fin.sum_univ_two, havg]
  simp only [witnessGrad, witnessCenter, ↓reduceIte, Fin.isValue, one_ne_zero, sub_sub_cancel_left,
    norm_neg, norm_witnessE0]
  norm_num

private def witnessRadVec (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then witnessE0 else -witnessE0

private lemma integral_witnessRadVec_fairCoin :
    ∫ b : Bool, witnessRadVec b ∂Optimization.fairCoinMeasure = 0 := by
  rw [Optimization.integral_fairCoinMeasure]; simp [witnessRadVec]

private lemma integral_witnessRadVec_coinPair (i : Fin 2) :
    ∫ y : Fin 2 → Bool, witnessRadVec (y i) ∂witnessCoinPairMeasure = 0 := by
  rw [witnessCoinPairMeasure, integral_comp_eval (X := fun _ : Fin 2 ↦ Bool)
    (f := witnessRadVec) StronglyMeasurable.of_discrete.aestronglyMeasurable]
  exact integral_witnessRadVec_fairCoin

private lemma integral_norm_witnessRadVec_sq_coinPair (i : Fin 2) :
    ∫ y : Fin 2 → Bool, ‖witnessRadVec (y i)‖ ^ 2 ∂witnessCoinPairMeasure = 1 := by
  have h1 : ∀ y : Fin 2 → Bool, ‖witnessRadVec (y i)‖ ^ 2 = 1 := fun y ↦ by
    cases y i <;> simp [witnessRadVec, norm_witnessE0]
  simp_rw [h1]; simp [probReal_univ]

private lemma integral_inner_witnessRadVec_coinPair {i j : Fin 2} (hij : i ≠ j) :
    ∫ y : Fin 2 → Bool, ⟪witnessRadVec (y i), witnessRadVec (y j)⟫_ℝ
      ∂witnessCoinPairMeasure = 0 := by
  have hind : (fun y : Fin 2 → Bool ↦ y i) ⟂ᵢ[witnessCoinPairMeasure] (fun y ↦ y j) :=
    (iIndepFun_pi (μ := fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hij
  have hint_eval (k : Fin 2) :
      Integrable witnessRadVec (witnessCoinPairMeasure.map (Function.eval k)) := by
    dsimp only [witnessCoinPairMeasure]
    rw [(measurePreserving_eval (fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) k).map_eq]
    exact integrable_of_fintype_domain witnessRadVec
  have hbilin := hind.integral_bilin_comp_comp
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    (hint_eval i) (hint_eval j)
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  simp only [innerSL_apply_apply ℝ] at hbilin
  rw [hbilin, integral_witnessRadVec_coinPair i, inner_zero_left]

private def witnessS0 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def witnessGStep (w_cur : EuclideanSpace ℝ (Fin 2)) (s₁ : Fin 2 → Bool)
    (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  witnessGrad i w_cur + witnessRadVec (s₁ i)

private def witnessCStep (w_cur : EuclideanSpace ℝ (Fin 2))
    (h_cur : Fin 2 → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : Fin 2 → Bool)
    (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  Optimization.rademacherCompressor (s₂ i) (witnessGStep w_cur s₁ i - h_cur i)

private noncomputable def witnessBNextStep (k : ℕ)
    (B_cur : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  flecsHessianUpdate (.direct (fun _ ↦ 1)) k (flecsWorkerHessEst 0 (B_cur i) witnessS0)
    (witnessS0ᵀ * witnessS0) (B_cur i) witnessS0

private noncomputable def witnessState :
    ∀ k : ℕ, (Fin k → WitnessStep) →
      EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
        (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
  | 0, _ => (witnessE0, fun _ ↦ 0, fun _ ↦ 1)
  | k + 1, hist =>
      let prev : Fin k → WitnessStep := fun t ↦ hist t.castSucc
      let step : WitnessStep := hist ⟨k, Nat.lt_succ_self k⟩
      let st := witnessState k prev
      let c_cur : Fin 2 → EuclideanSpace ℝ (Fin 2) := witnessCStep st.1 st.2.1 step.1 step.2
      let B_next : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := witnessBNextStep k st.2.2
      (flecsIterateUpdate (1 / 4 : ℝ) st.1
        (flecsSearchDirection 1 1 (.fedSonia (fun _ ↦ 1)) k
          (flecsServerAvgMat B_next)
          (flecsServerAvgMat (fun i ↦ flecsWorkerHessEst 0 (st.2.2 i) witnessS0))
          (flecsServerAvgMat (fun _ : Fin 2 ↦ witnessS0ᵀ * witnessS0))
          (fedAvgGrad (fun i _ ↦ flecsWorkerGradEst (c_cur i) (st.2.1 i)) 0)),
        fun i ↦ flecsWorkerMemoryUpdate (1 / 4 : ℝ) (st.2.1 i) (c_cur i), B_next)

private noncomputable def witnessW (k : ℕ) (ω : WitnessSpace) : EuclideanSpace ℝ (Fin 2) :=
  (witnessState k (witnessPrefix k ω)).1

private noncomputable def witnessH (k : ℕ) (i : Fin 2) (ω : WitnessSpace) :
    EuclideanSpace ℝ (Fin 2) :=
  (witnessState k (witnessPrefix k ω)).2.1 i

private noncomputable def witnessB (k : ℕ) (i : Fin 2) (ω : WitnessSpace) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (witnessState k (witnessPrefix k ω)).2.2 i

private def witnessS (_ : ℕ) (_ : WitnessSpace) : Matrix (Fin 2) (Fin 1) ℝ := witnessS0
private def witnessY (_ : ℕ) (_ : Fin 2) (_ : WitnessSpace) : Matrix (Fin 2) (Fin 1) ℝ := witnessS0
private def witnessC (_ : ℕ) (_ : Fin 2) (_ : WitnessSpace) : Matrix (Fin 2) (Fin 1) ℝ := 0

private noncomputable def witnessG (k : ℕ) (i : Fin 2) (ω : WitnessSpace) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessGStep (witnessW k ω) (witnessCoord (k, false) ω) i

private noncomputable def witnessCGrad (k : ℕ) (i : Fin 2) (ω : WitnessSpace) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessCStep (witnessW k ω) (fun j ↦ witnessH k j ω)
    (witnessCoord (k, false) ω) (witnessCoord (k, true) ω) i

private noncomputable def witnessPrecondHist (k : ℕ) (prev : Fin k → WitnessStep) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  flecsPreconditioner 1 1 (.fedSonia (fun _ ↦ 1)) k
    (flecsServerAvgMat (witnessBNextStep k (witnessState k prev).2.2))
    (flecsServerAvgMat (fun i ↦ flecsWorkerHessEst 0 ((witnessState k prev).2.2 i) witnessS0))
    (flecsServerAvgMat (fun _ : Fin 2 ↦ witnessS0ᵀ * witnessS0))

private lemma witnessG_condExp (k : ℕ) (i : Fin 2) :
    witnessMeasure[witnessG k i | witnessℱ k] =ᵐ[witnessMeasure]
      fun ω ↦ witnessGrad i (witnessW k ω) := by
  refine (condExp_witness_ℋ k fun p ↦ witnessGStep (witnessState k p.1).1 p.2 i).trans
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  exact (integral_add (f := fun _ : Fin 2 → Bool ↦ witnessGrad i (witnessW k ω))
    (g := fun y ↦ witnessRadVec (y i))
    (integrable_const _) (integrable_of_fintype_domain _)).trans
    (by simp [probReal_univ, integral_witnessRadVec_coinPair])

private lemma witnessG_ortho (k : ℕ) {i j : Fin 2} (hij : i ≠ j) :
    witnessMeasure[fun ω ↦ ⟪witnessG k i ω - witnessGrad i (witnessW k ω),
      witnessG k j ω - witnessGrad j (witnessW k ω)⟫_ℝ | witnessℱ k] =ᵐ[witnessMeasure] 0 := by
  have hcomp : (fun ω ↦ ⟪witnessG k i ω - witnessGrad i (witnessW k ω),
      witnessG k j ω - witnessGrad j (witnessW k ω)⟫_ℝ) =
      fun ω ↦ ⟪witnessRadVec (witnessCoord (k, false) ω i),
        witnessRadVec (witnessCoord (k, false) ω j)⟫_ℝ := by
    ext ω; simp [witnessG, witnessGStep]
  rw [hcomp]
  refine (condExp_witness_ℋ k fun p ↦ ⟪witnessRadVec (p.2 i), witnessRadVec (p.2 j)⟫_ℝ).trans
    (ae_of_all _ fun _ ↦ integral_inner_witnessRadVec_coinPair hij)

private lemma witnessG_var (k : ℕ) (i : Fin 2) :
    witnessMeasure[fun ω ↦ ‖witnessG k i ω - witnessGrad i (witnessW k ω)‖ ^ 2 | witnessℱ k]
      ≤ᵐ[witnessMeasure] fun _ ↦ ((fun _ : Fin 2 ↦ (1 : ℝ)) i) ^ 2 := by
  have hcomp : (fun ω ↦ ‖witnessG k i ω - witnessGrad i (witnessW k ω)‖ ^ 2) =
      fun ω ↦ ‖witnessRadVec (witnessCoord (k, false) ω i)‖ ^ 2 := by
    ext ω; simp [witnessG, witnessGStep]
  rw [hcomp]
  refine (condExp_witness_ℋ k fun p ↦ ‖witnessRadVec (p.2 i)‖ ^ 2).le.trans
    (ae_of_all _ fun _ ↦ ?_)
  dsimp only
  rw [integral_norm_witnessRadVec_sq_coinPair]
  norm_num

private lemma witnessC_condExp (k : ℕ) (i : Fin 2) :
    witnessMeasure[witnessCGrad k i | witness𝒢 k] =ᵐ[witnessMeasure]
      fun ω ↦ witnessG k i ω - witnessH k i ω := by
  refine (condExp_witness_𝒢 k fun q ↦ Optimization.rademacherCompressor (q.2 i)
    (witnessGStep (witnessState k q.1.1).1 q.1.2 i - (witnessState k q.1.1).2.1 i)).trans
    (ae_of_all _ fun ω ↦ ?_)
  let u := witnessG k i ω - witnessH k i ω
  change ∫ y : Fin 2 → Bool, Optimization.rademacherCompressor (y i) u
    ∂witnessCoinPairMeasure = u
  rw [witnessCoinPairMeasure, integral_comp_eval (X := fun _ : Fin 2 ↦ Bool)
    (f := fun b ↦ Optimization.rademacherCompressor b u)
    (Optimization.stronglyMeasurable_rademacherCompressor u).aestronglyMeasurable]
  exact Optimization.isUnbiasedCompressor_rademacherCompressor.integral_eq u

private lemma witnessC_var (k : ℕ) (i : Fin 2) :
    witnessMeasure[fun ω ↦ ‖witnessCGrad k i ω - (witnessG k i ω - witnessH k i ω)‖ ^ 2 |
      witness𝒢 k] ≤ᵐ[witnessMeasure]
      fun ω ↦ (1 : ℝ) * ‖witnessG k i ω - witnessH k i ω‖ ^ 2 := by
  refine (condExp_witness_𝒢 k fun q ↦
    let u := witnessGStep (witnessState k q.1.1).1 q.1.2 i - (witnessState k q.1.1).2.1 i
    ‖Optimization.rademacherCompressor (q.2 i) u - u‖ ^ 2).le.trans (ae_of_all _ fun ω ↦ ?_)
  let u := witnessG k i ω - witnessH k i ω
  change ∫ y : Fin 2 → Bool, ‖Optimization.rademacherCompressor (y i) u - u‖ ^ 2
    ∂witnessCoinPairMeasure ≤ 1 * ‖u‖ ^ 2
  rw [witnessCoinPairMeasure, integral_comp_eval (X := fun _ : Fin 2 ↦ Bool)
    (f := fun b ↦ ‖Optimization.rademacherCompressor b u - u‖ ^ 2)
    (((Optimization.stronglyMeasurable_rademacherCompressor u).sub
      stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable,
    Optimization.integral_norm_rademacherCompressor_sub_sq u, one_mul]

private lemma witnessC_ortho (k : ℕ) {i j : Fin 2} (hij : i ≠ j) :
    witnessMeasure[fun ω ↦ ⟪witnessCGrad k i ω - (witnessG k i ω - witnessH k i ω),
      witnessCGrad k j ω - (witnessG k j ω - witnessH k j ω)⟫_ℝ | witness𝒢 k]
      =ᵐ[witnessMeasure] 0 := by
  refine (condExp_witness_𝒢 k fun q ↦
    let ui := witnessGStep (witnessState k q.1.1).1 q.1.2 i - (witnessState k q.1.1).2.1 i
    let uj := witnessGStep (witnessState k q.1.1).1 q.1.2 j - (witnessState k q.1.1).2.1 j
    ⟪Optimization.rademacherCompressor (q.2 i) ui - ui,
      Optimization.rademacherCompressor (q.2 j) uj - uj⟫_ℝ).trans (ae_of_all _ fun ω ↦ ?_)
  exact
    Optimization.isUnbiasedCompressor_rademacherCompressor.integral_pi_inner_worker_error_eq_zero
      hij (witnessG k i ω - witnessH k i ω) (witnessG k j ω - witnessH k j ω)

/-- Concrete non-degenerate multi-step product-measure inhabitation witness for `IsFlecsCgdProcess`
together with `HasBoundedGradVariance`, `HasBoundedDissimilarity`, `FlecsDirectionBounds`,
`IsStronglyConvexDiff`, and `IsLSmoothDiff`. -/
theorem exists_nontrivial_flecsCgdProcess :
    ∃ (Ω_prob : Type) (mΩ : MeasurableSpace Ω_prob) (P : @Measure Ω_prob mΩ)
      (_ : @IsProbabilityMeasure Ω_prob mΩ P)
      (ℱ ℋ 𝒢 : @Filtration Ω_prob ℕ _ mΩ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (h : ℕ → Fin 2 → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (B : ℕ → Fin 2 → Ω_prob → Matrix (Fin 2) (Fin 2) ℝ)
      (S : ℕ → Ω_prob → Matrix (Fin 2) (Fin 1) ℝ)
      (g : ℕ → Fin 2 → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (Y : ℕ → Fin 2 → Ω_prob → Matrix (Fin 2) (Fin 1) ℝ)
      (c : ℕ → Fin 2 → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (C : ℕ → Fin 2 → Ω_prob → Matrix (Fin 2) (Fin 1) ℝ)
      (α γ : ℕ → ℝ) (ω_comp ω_trunc Ω_trunc μ L ζ μ₁ μ₂ : ℝ) (σ : Fin 2 → ℝ),
      α = (fun _ ↦ (1 / 4 : ℝ)) ∧ γ = (fun _ ↦ (1 / 4 : ℝ)) ∧
        ω_comp = 1 ∧ ω_trunc = 1 ∧ Ω_trunc = 1 ∧ μ = 1 ∧ L = 1 ∧ ζ = 1 ∧ μ₁ = 1 ∧ μ₂ = 1 ∧
        0 < ω_comp ∧ 0 < ω_trunc ∧ ω_trunc ≤ Ω_trunc ∧
        0 < μ ∧ 0 < L ∧ 0 < ζ ∧ 0 < μ₁ ∧ μ₁ ≤ μ₂ ∧ 0 < avgVarBound σ ∧
        (∀ i : Fin 2, IsStronglyConvexDiff μ (f i) (gradF i)) ∧
        (∀ i : Fin 2, IsLSmoothDiff L (f i) (gradF i)) ∧
        IsStronglyConvexDiff μ (fedAvgObj f) (fedAvgGrad gradF) ∧
        IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF) ∧
        HasBoundedDissimilarity gradF ζ ∧
        @HasBoundedGradVariance Ω_prob (EuclideanSpace ℝ (Fin 2)) mΩ _ 2 P ℋ g gradF w σ ∧
        FlecsDirectionBounds ω_trunc Ω_trunc (.fedSonia (fun _ ↦ 1)) μ₁ μ₂ ∧
        @IsFlecsCgdProcess Ω_prob mΩ 2 2 1 P ℱ ℋ 𝒢 w h B S g Y c C α γ
          ω_comp ω_trunc Ω_trunc (.direct (fun _ ↦ 1)) (.fedSonia (fun _ ↦ 1)) gradF := by
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  have hvar_avg : 0 < avgVarBound σ := by
    rw [avgVarBound_def, Fin.sum_univ_two]; norm_num [σ]
  have hbnd : FlecsDirectionBounds 1 1 (.fedSonia (fun _ ↦ 1)) 1 1 := by
    refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩ <;> norm_num
  have hfilt : ∀ k : ℕ, witnessℱ k ≤ witnessℱ k ∧ witnessℱ k ≤ witness𝒢 k ∧
      witness𝒢 k ≤ witnessℱ (k + 1) := by
    intro k
    refine ⟨le_rfl, TauCeti.Probability.blockSigma_mono Set.subset_union_left,
      TauCeti.Probability.blockSigma_mono fun p hp ↦ ?_⟩
    rcases hp with hp | rfl
    · exact Nat.lt_succ_of_lt hp
    · exact Nat.lt_succ_self k
  have hprecond_eq : ∀ k : ℕ,
      flecsProcPrecond 1 1 (.fedSonia (fun _ ↦ 1)) witnessB witnessS witnessY witnessC k =
        fun ω ↦ witnessPrecondHist k (witnessPrefix k ω) := fun k ↦ by ext ω : 1; rfl
  refine ⟨WitnessSpace, inferInstance, witnessMeasure, inferInstance,
    witnessℱ, witnessℱ, witness𝒢, witnessObj, witnessGrad,
    witnessW, witnessH, witnessB, witnessS, witnessG, witnessY, witnessCGrad, witnessC,
    fun _ ↦ (1 / 4 : ℝ), fun _ ↦ (1 / 4 : ℝ), 1, 1, 1, 1, 1, 1, 1, 1, σ,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    zero_lt_one, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
    hvar_avg, witnessObj_isStronglyConvexDiff, witnessObj_isLSmoothDiff,
    IsStronglyConvexDiff.fedAvgObj Nat.zero_lt_two witnessObj_isStronglyConvexDiff,
    IsLSmoothDiff.fedAvgObj Nat.zero_lt_two witnessObj_isLSmoothDiff,
    witnessGrad_hasBoundedDissimilarity, witnessG_var, hbnd, ?_⟩
  refine ⟨hfilt,
    fun k ↦ ⟨stronglyMeasurable_comp_finite (measurable_witnessPrefix k)
        (fun prev ↦ (witnessState k prev).1),
      memLp_comp_fintype ((measurable_witnessPrefix k).mono (witnessℱ.le k) le_rfl)
        (fun prev ↦ (witnessState k prev).1)⟩,
    fun k i ↦ ⟨stronglyMeasurable_comp_finite (measurable_witnessPrefix k)
        (fun prev ↦ (witnessState k prev).2.1 i),
      memLp_comp_fintype ((measurable_witnessPrefix k).mono (witnessℱ.le k) le_rfl)
        (fun prev ↦ (witnessState k prev).2.1 i)⟩,
    fun k i ↦ stronglyMeasurable_comp_finite (measurable_witnessPrefix k)
      (fun prev ↦ (witnessState k prev).2.2 i),
    fun _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩,
    fun k ↦ by
      rw [hprecond_eq k]
      exact stronglyMeasurable_comp_finite (measurable_witnessPrefix k) (witnessPrecondHist k),
    ?_, ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl,
    witnessG_condExp, fun k _ _ hij ↦ witnessG_ortho k hij, zero_le_one,
    witnessC_condExp, witnessC_var, fun k _ _ hij ↦ witnessC_ortho k hij⟩
  · intro k i
    let φG : (Fin k → WitnessStep) × (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun q ↦
      witnessGStep (witnessState k q.1).1 q.2 i
    exact ⟨stronglyMeasurable_comp_finite (measurable_witnessGPrefix k) φG,
      memLp_comp_fintype ((measurable_witnessGPrefix k).mono (witness𝒢.le k) le_rfl) φG⟩
  · intro k i
    let ψ : (Fin (k + 1) → WitnessStep) → EuclideanSpace ℝ (Fin 2) := fun hist ↦
      let prev : Fin k → WitnessStep := fun t ↦ hist t.castSucc
      let step : WitnessStep := hist ⟨k, Nat.lt_succ_self k⟩
      witnessCStep (witnessState k prev).1 (witnessState k prev).2.1 step.1 step.2 i
    have hceq : witnessCGrad k i = fun ω ↦ ψ (witnessPrefix (k + 1) ω) := rfl
    rw [hceq]
    exact ⟨stronglyMeasurable_comp_finite (measurable_witnessPrefix (k + 1)) ψ,
      memLp_comp_fintype ((measurable_witnessPrefix (k + 1)).mono (witnessℱ.le (k + 1)) le_rfl) ψ⟩

end Witness

end Papers.arxiv_2210_09626

end
