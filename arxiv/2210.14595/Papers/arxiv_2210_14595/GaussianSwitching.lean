module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14595.GapBound
public import Papers.arxiv_2210_14595.GaussianTailSum

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Switching Stability, Escape Probability, and Super-Exponential Performance Gap

This module specializes the renewal-time moment and performance-gap machinery to i.i.d.
zero-mean multivariate Gaussian process noise $w_k \sim \mathcal{N}(0, W)$, proving the
closed-loop block-noise Gaussian law, distributional symmetry, the jointly Gaussian remark on
weighted sums, the transformed fourth-moment bound, the repaired and $\rho \ge 1/4$ union-bound
and Chernoff escape probabilities, the Gaussian moment-and-probability theorem, the Gaussian LQ
gap bounds, dwell-time existence for the common Lyapunov function, the super-exponential decay
and `Asymptotics.IsBigO` corollaries, and a concrete 2D intended-domain witness.

## Main declarations

- `Papers.«arxiv-2210.14595».hasLaw_blockNoise_multivariateGaussian`
- `Papers.«arxiv-2210.14595».multivariateGaussian_symm`
- `Papers.«arxiv-2210.14595».remark_exp_weight_sum_jointly_gaussian`
- `Papers.«arxiv-2210.14595».lemma_ev2_gaussian`
- `Papers.«arxiv-2210.14595».lemma_escape_prob_repaired`,
  `Papers.«arxiv-2210.14595».lemma_escape_prob_of_ge_quarter`,
  `Papers.«arxiv-2210.14595».lemma_escape_prob_chernoff`
- `Papers.«arxiv-2210.14595».thm_moment_prob_gaussian_repaired`,
  `Papers.«arxiv-2210.14595».thm_moment_prob_gaussian_chernoff`
- `Papers.«arxiv-2210.14595».thm_gap_gaussian_repaired`,
  `Papers.«arxiv-2210.14595».thm_gap_gaussian_chernoff`
- `Papers.«arxiv-2210.14595».exists_dwellTime_common_lyapunov`,
  `Papers.«arxiv-2210.14595».cor_superexponential`,
  `Papers.«arxiv-2210.14595».cor_superexponential_isBigO`
- `Papers.«arxiv-2210.14595».exists_intended_domain_gaussian_switching_witness`

## Source correspondence

- `theory.tex` (line 80, lines 98–144, lines 186–194):
  `remark_exp_weight_sum_jointly_gaussian`, `thm_moment_prob_gaussian_repaired`,
  `thm_gap_gaussian_repaired`, `exists_dwellTime_common_lyapunov`, `cor_superexponential`,
  `cor_superexponential_isBigO`.
- `proof_opt.tex` (`\label{lemma:EV2}`, lines 33–41;
  `\label{lemma:escape_prob}`, lines 94–126): `lemma_ev2_gaussian`,
  `lemma_escape_prob_repaired`, `lemma_escape_prob_of_ge_quarter`, `lemma_escape_prob_chernoff`.

## Formalization notes

In `proof_opt.tex` line 117 and `theory.tex` lines 121, 138, the literal prefactor
$4n / (\rho^{-1/2} - 1)$ omits the $\min(\rho^{-1/2} - 1, 1)$ guard when $0 < \rho < 1/4$, and
`theory.tex` lines 109 and 155 condition on a random renewal index. The repaired declarations
replace $\rho^{-1/2} - 1$ by $\min(\rho^{-1/2} - 1, 1)$ (recovering the exact literal formula for
$1/4 \le \rho < 1$ in `lemma_escape_prob_of_ge_quarter`) and use deterministic-time bounds, while
the Chernoff variants supply the dimension-free exponent $c$ of `cor_superexponential`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2210_14595

section GaussianNoiseHelpers

variable {n m : ℕ}

private lemma hasLaw_toEuclideanLin_multivariateGaussian {r c : ℕ}
    {S : Matrix (Fin c) (Fin c) ℝ} (hS : S.PosSemidef) (L : Matrix (Fin r) (Fin c) ℝ) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin c) ↦ L.toEuclideanLin x)
      (multivariateGaussian 0 (L * S * Lᵀ)) (multivariateGaussian 0 S) := by
  have hmap : (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin c) ↦
      L.toEuclideanLin x) = multivariateGaussian 0 (L * S * Lᵀ) := by
    have h0 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin c)) hS L 0
    simpa only [map_zero, zero_add, add_zero] using h0
  exact ⟨(measurable_toEuclideanLin L).aemeasurable, hmap⟩

private lemma hasLaw_add_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) {X Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 S₁) μ) (hY : HasLaw Y (multivariateGaussian 0 S₂) μ)
    (hind : IndepFun X Y μ) :
    HasLaw (fun ω ↦ X ω + Y ω) (multivariateGaussian 0 (S₁ + S₂)) μ := by
  have hXY_meas : AEMeasurable (fun ω ↦ X ω + Y ω) μ := hX.aemeasurable.add hY.aemeasurable
  have : IsFiniteMeasure (μ.map (fun ω ↦ X ω + Y ω)) := Measure.isFiniteMeasure_map μ _
  have hcf : charFun (μ.map (fun ω ↦ X ω + Y ω)) = charFun (multivariateGaussian 0 (S₁ + S₂)) := by
    ext t
    have hprod := congrFun (hind.charFun_map_add_eq_mul hX.aemeasurable hY.aemeasurable) t
    change charFun (μ.map (fun ω ↦ X ω + Y ω)) t =
      charFun (μ.map X) t * charFun (μ.map Y) t at hprod
    change charFun (μ.map (fun ω ↦ X ω + Y ω)) t =
      charFun (multivariateGaussian 0 (S₁ + S₂)) t
    rw [hprod, hX.map_eq, hY.map_eq,
      ProbabilityTheory.charFun_multivariateGaussian hS₁ t,
      ProbabilityTheory.charFun_multivariateGaussian hS₂ t,
      ProbabilityTheory.charFun_multivariateGaussian (hS₁.add hS₂) t]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [← Complex.exp_add]
    congr 1
    rw [Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
    ring
  exact ⟨hXY_meas, MeasureTheory.Measure.ext_of_charFun hcf⟩

private lemma hasLaw_zero_multivariateGaussian_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    HasLaw (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 0) μ := by
  have : IsFiniteMeasure (μ.map (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin n)))) :=
    Measure.isFiniteMeasure_map μ _
  have hcf : charFun (μ.map (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin n)))) =
      charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 0) := by
    ext t
    rw [Measure.map_const μ (0 : EuclideanSpace ℝ (Fin n)), measure_univ, one_smul,
      charFun_dirac, ProbabilityTheory.charFun_multivariateGaussian Matrix.PosSemidef.zero t]
    simp
  exact ⟨aemeasurable_const, MeasureTheory.Measure.ext_of_charFun hcf⟩

/-- Law of the truncated block disturbance `blockNoise A B K₀ w k r` under i.i.d. centered
Gaussian noise $w_s \sim \mathcal{N}(0, W)$. -/
theorem hasLaw_blockNoise_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ)
    (k r : ℕ) :
    HasLaw (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r)
      (multivariateGaussian 0 (blockNoiseCov A B K₀ W r)) μ := by
  let A₀ : Matrix (Fin n) (Fin n) ℝ := A + B * K₀
  have hsum_eq : ∀ (r : ℕ) (ω : Ω), blockNoise A B K₀ (fun s ↦ w s ω) k r =
      ∑ τ ∈ Finset.range r, (A₀ ^ (r - 1 - τ)).toEuclideanLin (w (k + τ) ω) :=
    fun r ω ↦ blockNoise_def A B K₀ _ k r
  have hcov_psd : ∀ s : ℕ, ((A₀ ^ s) * W * (A₀ ^ s)ᵀ).PosSemidef := fun s ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A₀ ^ s)]
    exact hW.mul_mul_conjTranspose_same _
  have hrev_law : HasLaw
      (fun ω ↦ ∑ τ ∈ Finset.range r, (A₀ ^ (r - 1 - τ)).toEuclideanLin (w (k + τ) ω))
      (multivariateGaussian 0 (∑ τ ∈ Finset.range r, (A₀ ^ τ) * W * (A₀ ^ τ)ᵀ)) μ := by
    have hshift : iIndepFun (fun τ : ℕ ↦ w (k + τ)) μ :=
      hw_indep.precomp (g := fun τ : ℕ ↦ k + τ) (fun _ _ h ↦ Nat.add_left_cancel h)
    have hrev_indep : ∀ s : ℕ, s ≤ r →
        HasLaw (fun ω ↦ ∑ τ ∈ Finset.range s, (A₀ ^ (r - 1 - τ)).toEuclideanLin (w (k + τ) ω))
          (multivariateGaussian 0
            (∑ τ ∈ Finset.range s, (A₀ ^ (r - 1 - τ)) * W * (A₀ ^ (r - 1 - τ))ᵀ)) μ := by
      intro s hs
      induction s with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact hasLaw_zero_multivariateGaussian_zero
      | succ s ih =>
        simp_rw [Finset.sum_range_succ]
        have hterm_law : HasLaw (fun ω ↦ (A₀ ^ (r - 1 - s)).toEuclideanLin (w (k + s) ω))
            (multivariateGaussian 0 ((A₀ ^ (r - 1 - s)) * W * (A₀ ^ (r - 1 - s))ᵀ)) μ :=
          (hasLaw_toEuclideanLin_multivariateGaussian hW (A₀ ^ (r - 1 - s))).fun_comp
            (hw_law (k + s))
        have hsum_psd : (∑ τ ∈ Finset.range s,
            (A₀ ^ (r - 1 - τ)) * W * (A₀ ^ (r - 1 - τ))ᵀ).PosSemidef :=
          Matrix.posSemidef_sum _ fun τ _ ↦ hcov_psd _
        have hind_fun : IndepFun
            (fun ω ↦ ∑ τ ∈ Finset.range s, (A₀ ^ (r - 1 - τ)).toEuclideanLin (w (k + τ) ω))
            (fun ω ↦ (A₀ ^ (r - 1 - s)).toEuclideanLin (w (k + s) ω)) μ := by
          let f : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
            fun τ ω ↦ (A₀ ^ (r - 1 - τ)).toEuclideanLin (w (k + τ) ω)
          have hf_meas : ∀ τ, Measurable (f τ) :=
            fun τ ↦ (measurable_toEuclideanLin _).comp (hw_meas (k + τ))
          have hcomp : iIndepFun f μ :=
            hshift.comp (fun τ x ↦ (A₀ ^ (r - 1 - τ)).toEuclideanLin x)
              (fun τ ↦ measurable_toEuclideanLin _)
          have hdisj : Disjoint (Finset.range s) ({s} : Finset ℕ) := by
            simp [Finset.disjoint_singleton_right]
          have hind_sets := hcomp.indepFun_finset (Finset.range s) ({s} : Finset ℕ) hdisj hf_meas
          let g₁ : (Finset.range s → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
            fun x ↦ ∑ τ : Finset.range s, x τ
          let g₂ : (({s} : Finset ℕ) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
            fun x ↦ x ⟨s, Finset.mem_singleton_self s⟩
          have hg₁ : Measurable g₁ := Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ
          have hg₂ : Measurable g₂ :=
            measurable_pi_apply (⟨s, Finset.mem_singleton_self s⟩ : ({s} : Finset ℕ))
          have hind_comp := hind_sets.comp hg₁ hg₂
          have h1 : g₁ ∘ (fun a (i : Finset.range s) ↦ f i a) =
              fun ω ↦ ∑ τ ∈ Finset.range s, f τ ω := by
            funext ω
            exact Finset.sum_coe_sort (Finset.range s) (fun τ ↦ f τ ω)
          have h2 : g₂ ∘ (fun a (i : ({s} : Finset ℕ)) ↦ f i a) = f s := by
            funext ω; rfl
          simpa only [h1, h2, f] using hind_comp
        exact hasLaw_add_multivariateGaussian hsum_psd (hcov_psd _)
          (ih (Nat.le_of_succ_le hs)) hterm_law hind_fun
    have hrefl : ∑ τ ∈ Finset.range r, (A₀ ^ (r - 1 - τ)) * W * (A₀ ^ (r - 1 - τ))ᵀ =
        ∑ τ ∈ Finset.range r, (A₀ ^ τ) * W * (A₀ ^ τ)ᵀ :=
      Finset.sum_range_reflect (fun s ↦ (A₀ ^ s) * W * (A₀ ^ s)ᵀ) r
    rw [← hrefl]
    exact hrev_indep r le_rfl
  rw [show (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r) =
      fun ω ↦ ∑ τ ∈ Finset.range r, (A₀ ^ (r - 1 - τ)).toEuclideanLin (w (k + τ) ω)
    from funext (hsum_eq r)]
  rwa [blockNoiseCov_def]

/-- Reflection symmetry of a centered multivariate Gaussian vector: $-Y \stackrel{d}{=} Y$. -/
theorem multivariateGaussian_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (multivariateGaussian 0 W) μ) :
    μ.map (fun ω ↦ -Y ω) = μ.map Y := by
  have hneg_map : (multivariateGaussian 0 W).map (fun z : EuclideanSpace ℝ (Fin n) ↦ -z) =
      multivariateGaussian 0 W := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hW 0 (-1 : ℝ)
  have hcomp : (fun ω ↦ -Y ω) = (fun z : EuclideanSpace ℝ (Fin n) ↦ -z) ∘ Y := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hY.aemeasurable,
    hY.map_eq, hneg_map]

/-- Gaussian remark on exponentially weighted sums of jointly Gaussian coordinates:
if $Z \sim \mathcal{N}(0, S)$, $c_i = \varrho^{k - i}$, and $c^\top S c \le v_{\mathrm{ub}} > 0$,
then $\mathbb{P}(\sum_{i=0}^k \varrho^{k - i} Z_i \ge a) \le \exp(-a^2 / (2 v_{\mathrm{ub}}))$
for all $a > 0$. -/
theorem remark_exp_weight_sum_jointly_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hS : S.PosSemidef) {Z : Ω → EuclideanSpace ℝ (Fin (k + 1))}
    (hZ : HasLaw Z (multivariateGaussian 0 S) μ) {ϱ v_ub a : ℝ}
    (hv_ub : 0 < v_ub) (ha : 0 < a)
    (c : EuclideanSpace ℝ (Fin (k + 1))) (hc : ∀ i : Fin (k + 1), c i = ϱ ^ (k - (i : ℕ)))
    (hcov : c.ofLp ⬝ᵥ (S *ᵥ c.ofLp) ≤ v_ub) :
    μ.real {ω | a ≤ ∑ i : Fin (k + 1), ϱ ^ (k - (i : ℕ)) * Z ω i} ≤
      Real.exp (-a ^ 2 / (2 * v_ub)) := by
  let L : Matrix (Fin 1) (Fin (k + 1)) ℝ := Matrix.of fun _ j ↦ c j
  let U : Ω → ℝ := fun ω ↦ (L.toEuclideanLin (Z ω)) 0
  have hU_eq : ∀ ω, U ω = ∑ i : Fin (k + 1), ϱ ^ (k - (i : ℕ)) * Z ω i := fun ω ↦ by
    simp [U, L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hc]
  have hLS_psd : (L * S * Lᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial L]
    exact hS.mul_mul_conjTranspose_same L
  have hLU_law : HasLaw (fun ω ↦ L.toEuclideanLin (Z ω))
      (multivariateGaussian 0 (L * S * Lᵀ)) μ :=
    (hasLaw_toEuclideanLin_multivariateGaussian hS L).fun_comp hZ
  have heval_law : HasLaw U (gaussianReal 0 ((L * S * Lᵀ) 0 0).toNNReal) μ := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hLS_psd (i := (0 : Fin 1))
    simpa [U] using hmp.fun_comp_hasLaw hLU_law
  have hvar_eq : (L * S * Lᵀ) 0 0 = c.ofLp ⬝ᵥ (S *ᵥ c.ofLp) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hvar_le : (((L * S * Lᵀ) 0 0).toNNReal : ℝ) ≤ v_ub := by
    rw [Real.coe_toNNReal _ hLS_psd.diag_nonneg, hvar_eq]; exact hcov
  set s : ℝ := a / v_ub
  have hint_exp : Integrable (fun ω ↦ Real.exp (s * U ω)) μ := by
    have hmem : s ∈ integrableExpSet id (gaussianReal 0 ((L * S * Lᵀ) 0 0).toNNReal) := by
      simp [integrableExpSet_id_gaussianReal]
    exact heval_law.integrable_fun_comp hmem
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := U) (t := s) a (div_pos ha hv_ub).le hint_exp
  rw [mgf_gaussianReal heval_law s, zero_mul, zero_add, ← Real.exp_add] at hch
  simp_rw [← hU_eq]
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hv_mul : (((L * S * Lᵀ) 0 0).toNNReal : ℝ) * s ^ 2 / 2 ≤ v_ub * s ^ 2 / 2 := by gcongr
  have heq_exp : -s * a + v_ub * s ^ 2 / 2 = -a ^ 2 / (2 * v_ub) := by
    dsimp [s]; field_simp [hv_ub.ne']; ring
  linarith

private lemma memLp_four_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 W) μ) : MemLp Y 4 μ :=
  hY.memLp (ProbabilityTheory.IsGaussian.memLp_id _ 4 (by simp))

private lemma integral_eq_zero_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 W) μ) : ∫ ω, Y ω ∂μ = 0 := by
  have hid : ∫ x : EuclideanSpace ℝ (Fin n), x ∂(μ.map Y) = ∫ ω, Y ω ∂μ :=
    integral_map hY.aemeasurable aestronglyMeasurable_id
  rw [← hid, hY.map_eq, integral_id_multivariateGaussian]

private lemma covMatrix_eq_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 W) μ) : TauCeti.covMatrix (μ.map Y) = W := by
  rw [hY.map_eq]; ext i j
  rw [TauCeti.covMatrix_apply]; exact covariance_eval_multivariateGaussian hW i j

private lemma blockNoise_one_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    blockNoise A B K₀ w k 1 = w k := by
  rw [blockNoise_def]; simp

private lemma blockNoiseCov_one_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    blockNoiseCov A B K₀ W 1 = W := by
  rw [blockNoiseCov_def]; simp

private lemma opNorm_pos_of_posDef [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    0 < ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hne : e.ofLp ≠ 0 := fun h ↦ by simpa [e] using congrArg (fun f : Fin n → ℝ ↦ f 0) h
  have hpos : 0 < e.ofLp ⬝ᵥ (M *ᵥ e.ofLp) := hM.dotProduct_mulVec_pos hne
  have hnorm1 : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 0
  have hle : e.ofLp ⬝ᵥ (M *ᵥ e.ofLp) ≤ ‖M‖ := by
    rw [← Matrix.inner_toEuclideanCLM]
    calc ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) M e⟫_ℝ
        ≤ ‖e‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M e‖ := real_inner_le_norm _ _
      _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * 1) := by
          rw [hnorm1, one_mul, mul_one]
          simpa [hnorm1] using ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) M) e
      _ = ‖M‖ := by rw [mul_one, one_mul, Matrix.l2_opNorm_toEuclideanCLM]
  exact hpos.trans_le hle

private lemma blockNoise_tail_bounds [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) (hstab : (A + B * K₀).IsSchurStable)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ)
    {r : ℕ} (hr : 1 ≤ r) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r)} ≤
      2 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * (n : ℝ) * (‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖))) ∧
    μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r)} ≤
      (2 : ℝ) ^ n * Real.exp (-b ^ 2 / (4 * (‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖))) := by
  set W_r := blockNoiseCov A B K₀ W r
  set W_tilde := steadyStateNoiseCov A B K₀ W
  have hW_r_psd : W_r.PosSemidef := posSemidef_blockNoiseCov A B K₀ hW.posSemidef r
  have hlaw_r := hasLaw_blockNoise_multivariateGaussian A B K₀ hW.posSemidef hw_meas hw_indep
    hw_law k r
  have hsub_W : (W_r - W).PosSemidef := by
    have hsplit : W_r - W =
        ∑ τ ∈ Finset.Ico 1 r, ((A + B * K₀) ^ τ) * W * ((A + B * K₀) ^ τ)ᵀ := by
      dsimp [W_r]; rw [blockNoiseCov_def, ← Finset.sum_range_add_sum_Ico _ hr]; simp
    rw [hsplit]
    refine Matrix.posSemidef_sum _ fun τ _ ↦ ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial ((A + B * K₀) ^ τ),
      show ((A + B * K₀) ^ τ) = (((A + B * K₀) ^ τ)ᴴ)ᴴ from
        (Matrix.conjTranspose_conjTranspose _).symm]
    exact hW.posSemidef.conjTranspose_mul_mul_same _
  have hWr_le_Wt : ‖W_r‖ ≤ ‖W_tilde‖ := opNorm_le_of_posSemidef_sub hW_r_psd
    (posSemidef_steadyStateNoiseCov_sub_blockNoiseCov hstab hW.posSemidef r)
  have hW_pos : 0 < ‖W‖ := opNorm_pos_of_posDef hW
  have hP_pos : 0 < ‖P‖ := opNorm_pos_of_posDef hP
  have hWr_pos : 0 < ‖W_r‖ := hW_pos.trans_le (opNorm_le_of_posSemidef_sub hW.posSemidef hsub_W)
  have hWrP_pos : 0 < ‖W_r‖ * ‖P‖ := mul_pos hWr_pos hP_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hWrP_le : ‖W_r‖ * ‖P‖ ≤ ‖W_tilde‖ * ‖P‖ := mul_le_mul_of_nonneg_right hWr_le_Wt hP_pos.le
  refine ⟨(gaussian_weighted_norm_tail_union hW_r_psd hP.posSemidef hWrP_pos hlaw_r hb).trans ?_,
    (gaussian_weighted_norm_tail_chernoff hW_r_psd hP.posSemidef hWrP_pos hlaw_r hb.le).trans ?_⟩
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) (by gcongr)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) (by gcongr)

private lemma gaussian_union_tail_hyp [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) (hstab : (A + B * K₀).IsSchurStable) {ρ : ℝ}
    {t : ℕ} (ht : 1 ≤ t)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let C₁ : ℝ := 2 * (n : ℝ)
    let C₂ : ℝ := (2 * (n : ℝ) * ‖W_tilde‖ * ‖P‖)⁻¹
    0 < C₁ ∧ 0 < C₂ ∧
    (∀ k b, 0 < b → μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ C₁ * Real.exp (-C₂ * b ^ 2)) ∧
    (∀ k b, 0 < b → μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t)} ≤
      C₁ * Real.exp (-C₂ * b ^ 2)) ∧
    2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖ * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ =
      Real.sqrt (8 * (n : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ := by
  set W_tilde := steadyStateNoiseCov A B K₀ W
  have hWt_pos : 0 < ‖W_tilde‖ := opNorm_pos_of_posDef (posDef_steadyStateNoiseCov hstab hW)
  have hP_pos : 0 < ‖P‖ := opNorm_pos_of_posDef hP
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set C₁ : ℝ := 2 * (n : ℝ)
  set C₂ : ℝ := (2 * (n : ℝ) * ‖W_tilde‖ * ‖P‖)⁻¹
  refine ⟨by positivity, by positivity, fun k b hb ↦ ?_, fun k b hb ↦ ?_, ?_⟩
  · have htb := (blockNoise_tail_bounds A B K₀ hP hW hstab hw_meas hw_indep hw_law le_rfl k hb).1
    simp_rw [blockNoise_one_eq] at htb
    exact htb.trans_eq (by congr 2; dsimp [C₂, W_tilde]; ring)
  · have htb := (blockNoise_tail_bounds A B K₀ hP hW hstab hw_meas hw_indep hw_law ht k hb).1
    exact htb.trans_eq (by congr 2; dsimp [C₂, W_tilde]; ring)
  · have hrpow : C₂ ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 * (n : ℝ) * ‖W_tilde‖ * ‖P‖) := by
      dsimp [C₂]
      rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, Real.sqrt_eq_rpow]
    have hsq : (2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖) ^ 2 =
        8 * (n : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖ := by
      rw [hrpow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _)]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖), hsq]

private lemma gaussian_chernoff_tail_hyp [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {P W : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) (hstab : (A + B * K₀).IsSchurStable) {ρ : ℝ}
    {t : ℕ} (ht : 1 ≤ t)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let C₁ : ℝ := (2 : ℝ) ^ n
    let C₂ : ℝ := (4 * ‖W_tilde‖ * ‖P‖)⁻¹
    0 < C₁ ∧ 0 < C₂ ∧
    (∀ k b, 0 < b → μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ C₁ * Real.exp (-C₂ * b ^ 2)) ∧
    (∀ k b, 0 < b → μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t)} ≤
      C₁ * Real.exp (-C₂ * b ^ 2)) ∧
    2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖ * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ =
      Real.sqrt (16 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ := by
  set W_tilde := steadyStateNoiseCov A B K₀ W
  have hWt_pos : 0 < ‖W_tilde‖ := opNorm_pos_of_posDef (posDef_steadyStateNoiseCov hstab hW)
  have hP_pos : 0 < ‖P‖ := opNorm_pos_of_posDef hP
  set C₁ : ℝ := (2 : ℝ) ^ n
  set C₂ : ℝ := (4 * ‖W_tilde‖ * ‖P‖)⁻¹
  refine ⟨by positivity, by positivity, fun k b hb ↦ ?_, fun k b hb ↦ ?_, ?_⟩
  · have htb := (blockNoise_tail_bounds A B K₀ hP hW hstab hw_meas hw_indep hw_law le_rfl k hb).2
    simp_rw [blockNoise_one_eq] at htb
    exact htb.trans_eq (by congr 2; dsimp [C₂, W_tilde]; ring)
  · have htb := (blockNoise_tail_bounds A B K₀ hP hW hstab hw_meas hw_indep hw_law ht k hb).2
    exact htb.trans_eq (by congr 2; dsimp [C₂, W_tilde]; ring)
  · have hrpow : C₂ ^ (-(1 / 2 : ℝ)) = Real.sqrt (4 * ‖W_tilde‖ * ‖P‖) := by
      dsimp [C₂]
      rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, Real.sqrt_eq_rpow]
    have hsq : (2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖) ^ 2 =
        16 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖ := by
      rw [hrpow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _)]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖), hsq]

end GaussianNoiseHelpers

section GaussianMomentsAndEscape

variable {n m : ℕ}

/-- Uniform fourth-moment bound for the transformed state sequence under i.i.d. zero-mean
Gaussian process noise $w_k \sim \mathcal{N}(0, W)$. -/
theorem lemma_ev2_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P W : Matrix (Fin n) (Fin n) ℝ) (M ρ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP : P.PosDef) (hW : W.PosDef) (hstab : (A + B * K₀).IsSchurStable)
    (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) (j : ℕ) :
    ∫ ω, posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ∂μ ≤
      (6 * ρ * (steadyStateNoiseCov A B K₀ W * P).trace ^ 2 +
          (1 - ρ) * (posDefMatNorm (steadyStateNoiseCov A B K₀ W)⁻¹ P ^ 2 *
            ((n : ℝ) ^ 2 + 2 * n))) /
        ((1 - ρ) * (1 - ρ ^ 2)) := by
  let W_tilde := steadyStateNoiseCov A B K₀ W
  have hW_tilde : W_tilde.PosDef := posDef_steadyStateNoiseCov hstab hW
  have hw_mem4 : ∀ k, MemLp (w k) 4 μ := fun k ↦ memLp_four_of_hasLaw_gaussian (hw_law k)
  have hw_mem2 : ∀ k, MemLp (w k) 2 μ := fun k ↦ (hw_mem4 k).mono_exponent (by norm_num)
  have hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0 := fun k ↦ integral_eq_zero_of_hasLaw_gaussian (hw_law k)
  have hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W := fun k ↦
    covMatrix_eq_of_hasLaw_gaussian hW.posSemidef (hw_law k)
  have hw_symm : ∀ k, μ.map (fun ω ↦ -w k ω) = μ.map (w k) := fun k ↦
    multivariateGaussian_symm hW.posSemidef (hw_law k)
  let c₂ : ℝ := (W_tilde * P).trace
  let c₄ : ℝ := posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ))
  have hw_sq : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 2 ∂μ ≤ c₂ := fun k ↦ by
    have hbn := integral_posDefVecNorm_blockNoise_sq_le A B K₀ hP.posSemidef hW.posSemidef hstab
      hw_indep hw_mem2 hw_mean hw_cov k 1
    simpa only [blockNoise_one_eq] using hbn
  have hbn_sq : ∀ k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 2 ∂μ ≤ c₂ := fun k ↦
    integral_posDefVecNorm_blockNoise_sq_le A B K₀ hP.posSemidef hW.posSemidef hstab
      hw_indep hw_mem2 hw_mean hw_cov k t
  have hw_four : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤ c₄ := fun k ↦ by
    have hsub1 : (W_tilde - W).PosSemidef := by
      simpa only [blockNoiseCov_one_eq] using
        posSemidef_steadyStateNoiseCov_sub_blockNoiseCov hstab hW.posSemidef 1
    exact gaussian_weighted_norm_pow_four_le hW.posSemidef hW_tilde hP.posSemidef hsub1 (hw_law k)
  have hbn_four : ∀ k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 4 ∂μ ≤ c₄ := fun k ↦
    gaussian_weighted_norm_pow_four_le (posSemidef_blockNoiseCov A B K₀ hW.posSemidef t)
      hW_tilde hP.posSemidef (posSemidef_steadyStateNoiseCov_sub_blockNoiseCov hstab
        hW.posSemidef t)
      (hasLaw_blockNoise_multivariateGaussian A B K₀ hW.posSemidef hw_meas hw_indep hw_law k t)
  exact transformedState_fourth_moment_bound A B K₁ K₀ P M ρ c₂ c₄ t w hP hρ ht hdec_K₁
    hdec_K₀t hw_meas hw_indep hw_mem4 hw_mean hw_symm
    ((integral_nonneg fun ω ↦ sq_nonneg _).trans (hw_sq 0)) (by positivity) hw_sq hbn_sq
    hw_four hbn_four j

private lemma transformedState_tail_le_of_aux [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {ρ C₁ C₂ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    {t : ℕ} (ht : 1 ≤ t)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (M : ℝ) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hw_tail : ∀ (k : ℕ) (b : ℝ), 0 < b →
      μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ C₁ * Real.exp (-C₂ * b ^ 2))
    (hbn_tail : ∀ (k : ℕ) (b : ℝ), 0 < b →
      μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t)} ≤
        C₁ * Real.exp (-C₂ * b ^ 2))
    (j : ℕ) {a : ℝ}
    (ha : 2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖ * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ ≤ a) :
    μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} ≤
      (2 * C₁ / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1) *
        Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * C₂ / ‖P⁻¹‖) * a ^ 2) := by
  have hPinv_pos : 0 < ‖P⁻¹‖ := opNorm_pos_of_posDef hP.inv
  have hsqrtPinv_pos : 0 < Real.sqrt ‖P⁻¹‖ := Real.sqrt_pos.mpr hPinv_pos
  have hϱ_pos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ.1 _
  have hϱ_lt : ρ ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num)
  have hϱ_half : (ρ ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = ρ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul hρ.1.le]; norm_num
  have hϱ_inv : (ρ ^ (1 / 2 : ℝ))⁻¹ = ρ ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hρ.1.le _).symm
  have h1mρ14 : 0 < 1 - ρ ^ (1 / 4 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have hmin_pos : 0 < min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 := by
    rw [← hϱ_inv]; exact lt_min (sub_pos.mpr ((one_lt_inv₀ hϱ_pos).mpr hϱ_lt)) zero_lt_one
  have ha_pos : 0 < a := (by positivity :
    0 < 2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖ * (1 - ρ ^ (1 / 4 : ℝ))⁻¹).trans_le ha
  cases j with
  | zero =>
    have hempty : {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 0‖} = ∅ := by
      ext ω; simp [transformedState_zero, not_le.mpr ha_pos]
    rw [hempty, measureReal_empty]; positivity
  | succ j =>
    set b : ℝ := a / Real.sqrt ‖P⁻¹‖
    have hb_ge : 2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - (ρ ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ))⁻¹ ≤ b := by
      rw [hϱ_half, le_div_iff₀ hsqrtPinv_pos]; linarith
    have hsub1 : {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) (j + 1)‖} ⊆
        {ω | b ≤ posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) (j + 1))} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      have hmul : a ≤ posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) (j + 1)) *
          Real.sqrt ‖P⁻¹‖ := by
        rw [mul_comm]; exact hω.trans (norm_le_sqrt_inv_opNorm_mul_posDefVecNorm hP _)
      exact (div_le_iff₀ hsqrtPinv_pos).mpr hmul
    have hsub2 :
        {ω | b ≤ posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) (j + 1))} ⊆
        {ω | b ≤ ∑ s ∈ Finset.range (j + 1), (ρ ^ (1 / 2 : ℝ)) ^ (j - s) *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      simpa only [Nat.add_sub_cancel] using hω.trans
        (transformedState_norm_le_sum A B K₁ K₀ hP.posSemidef hρ.1 hdec_K₁ hdec_K₀t M _ (j + 1))
    have hX_tail : ∀ s : ℕ, ∀ b' : ℝ, 0 < b' →
        μ.real {ω | b' ≤ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun q ↦ w q ω) s)} ≤
          C₁ * Real.exp (-C₂ * b' ^ 2) := fun s b' hb' ↦
      transformedNoise_tail_le A B K₁ K₀ P M ht hw_meas hw_indep
        (fun k ↦ hw_tail k b' hb') (fun k ↦ hbn_tail k b' hb') s
    have hsum := thm_exp_weight_sum
      (fun s ω ↦ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun q ↦ w q ω) s))
      C₁ C₂ (ρ ^ (1 / 2 : ℝ)) hC₁ hC₂ ⟨hϱ_pos, hϱ_lt⟩ hX_tail j b hb_ge
    rw [hϱ_inv, hϱ_half] at hsum
    have hb_sq : b ^ 2 = a ^ 2 / ‖P⁻¹‖ := by
      dsimp [b]; rw [div_pow, Real.sq_sqrt hPinv_pos.le]
    exact ((measureReal_mono (hsub1.trans hsub2) (measure_ne_top μ _)).trans hsum).trans_eq (by
      rw [hb_sq, div_eq_mul_inv]; congr 2; ring)

/-- Repaired coordinate-union escape probability bound for the transformed state sequence under
Gaussian noise, valid for all $0 < \rho < 1$. -/
theorem lemma_escape_prob_repaired [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P W : Matrix (Fin n) (Fin n) ℝ) (M ρ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP : P.PosDef) (hW : W.PosDef) (hstab : (A + B * K₀).IsSchurStable)
    (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ)
    (j : ℕ) {a : ℝ}
    (ha : Real.sqrt (8 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ ≤ a) :
    μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} ≤
      (4 * (n : ℝ) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1) *
        Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
          (2 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * a ^ 2) := by
  obtain ⟨hC₁, hC₂, hw_t, hbn_t, ha_eq⟩ :=
    gaussian_union_tail_hyp (ρ := ρ) A B K₀ hP hW hstab ht hw_meas hw_indep hw_law
  have hmain := transformedState_tail_le_of_aux A B K₁ K₀ hP hρ hdec_K₁ ht hdec_K₀t M hw_meas
    hw_indep hC₁ hC₂ hw_t hbn_t j (ha_eq ▸ ha)
  refine hmain.trans_eq ?_
  have h1 : 2 * (2 * (n : ℝ)) = 4 * (n : ℝ) := by ring
  have h2 : (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * (2 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖)⁻¹ /
      ‖P⁻¹‖ = (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (2 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) := by ring
  rw [h1, h2]

/-- Exact recovery of the literal escape-probability bound when $1/4 \le \rho < 1$, where
$\min(\rho^{-1/2} - 1, 1) = \rho^{-1/2} - 1$. -/
theorem lemma_escape_prob_of_ge_quarter [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P W : Matrix (Fin n) (Fin n) ℝ) (M ρ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP : P.PosDef) (hW : W.PosDef) (hstab : (A + B * K₀).IsSchurStable)
    (hρ : 1 / 4 ≤ ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ)
    (j : ℕ) {a : ℝ}
    (ha : Real.sqrt (8 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ ≤ a) :
    μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} ≤
      (4 * (n : ℝ) / (ρ ^ (-(1 / 2 : ℝ)) - 1)) *
        Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
          (2 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * a ^ 2) := by
  have hmin : min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 = ρ ^ (-(1 / 2 : ℝ)) - 1 := by
    refine min_eq_left ?_
    have hrpow : ρ ^ (-(1 / 2 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hρ.1 (by norm_num)
    have h4 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hrep := lemma_escape_prob_repaired A B K₁ K₀ P W M ρ t w hP hW hstab
    ⟨lt_of_lt_of_le (by norm_num) hρ.1, hρ.2⟩ ht hdec_K₁ hdec_K₀t hw_meas hw_indep hw_law j ha
  rwa [hmin] at hrep

/-- Dimension-free Chernoff escape-probability bound for the transformed state sequence under
Gaussian noise, eliminating the dimension factor $n$ from the exponent. -/
theorem lemma_escape_prob_chernoff [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P W : Matrix (Fin n) (Fin n) ℝ) (M ρ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP : P.PosDef) (hW : W.PosDef) (hstab : (A + B * K₀).IsSchurStable)
    (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ)
    (j : ℕ) {a : ℝ}
    (ha : Real.sqrt (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ ≤ a) :
    μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} ≤
      ((2 : ℝ) ^ (n + 1) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1) *
        Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
          (4 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * a ^ 2) := by
  obtain ⟨hC₁, hC₂, hw_t, hbn_t, ha_eq⟩ :=
    gaussian_chernoff_tail_hyp (ρ := ρ) A B K₀ hP hW hstab ht hw_meas hw_indep hw_law
  have hmain := transformedState_tail_le_of_aux A B K₁ K₀ hP hρ hdec_K₁ ht hdec_K₀t M hw_meas
    hw_indep hC₁ hC₂ hw_t hbn_t j (ha_eq ▸ ha)
  refine hmain.trans_eq ?_
  have h1 : 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by rw [pow_succ']
  have h2 : (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * (4 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖)⁻¹ / ‖P⁻¹‖ =
      (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (4 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) := by ring
  rw [h1, h2]

end GaussianMomentsAndEscape

section GaussianMomentProbAndGap

variable {n m : ℕ}

private lemma thm_moment_prob_gaussian_of_aux [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P₀ P W : Matrix (Fin n) (Fin n) ℝ) (M ρ₀ ρ C₁ C₂ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hstab₀ : (A + B * K₀).IsSchurStable)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hw_tail : ∀ k b, 0 < b →
      μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ C₁ * Real.exp (-C₂ * b ^ 2))
    (hbn_tail : ∀ k b, 0 < b →
      μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t)} ≤
        C₁ * Real.exp (-C₂ * b ^ 2))
    (hK_ne : K₁ ≠ K₀)
    (hM_ge : 2 * C₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt ‖P⁻¹‖ * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ *
      ‖K₁ - K₀‖ ≤ M) :
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let B₄ := 16 * posDefMatNorm P P₀ ^ 2 *
        (posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) /
        ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
      8 * (posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n))
    (∀ k, ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄) ∧
    (∀ k, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤
      (t : ℝ) * ((8 * C₁ / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
        Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * C₂ / ‖P⁻¹‖) * (M / ‖K₁ - K₀‖) ^ 2))) := by
  let W_tilde := steadyStateNoiseCov A B K₀ W
  have hW_tilde : W_tilde.PosDef := posDef_steadyStateNoiseCov hstab₀ hW
  have hmom : ∀ k, ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤
      16 * posDefMatNorm P P₀ ^ 2 *
          (posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) /
          ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
        8 * (posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) := fun k ↦ by
    refine switchedState_fourth_moment_bound_of_aux A B K₁ K₀ P₀ P M ρ₀ ρ
      (posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ)))
      (posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * (n : ℝ))) ht w
      hP₀ hP hρ₀ hρ hdec₀ hdec_K₁ hdec_K₀t hw_meas hw_indep
      (fun s ↦ memLp_four_of_hasLaw_gaussian (hw_law s)) (by positivity) (by positivity) ?_ ?_ ?_ k
    · intro s
      have hsub1 : (W_tilde - W).PosSemidef := by
        simpa only [blockNoiseCov_one_eq] using
          posSemidef_steadyStateNoiseCov_sub_blockNoiseCov hstab₀ hW.posSemidef 1
      exact gaussian_weighted_norm_pow_four_le hW.posSemidef hW_tilde hP.posSemidef hsub1 (hw_law s)
    · intro s
      exact gaussian_weighted_norm_pow_four_le (posSemidef_blockNoiseCov A B K₀ hW.posSemidef t)
        hW_tilde hP.posSemidef (posSemidef_steadyStateNoiseCov_sub_blockNoiseCov hstab₀
          hW.posSemidef t)
        (hasLaw_blockNoise_multivariateGaussian A B K₀ hW.posSemidef hw_meas hw_indep hw_law s t)
    · intro s τ _
      exact gaussian_weighted_norm_pow_four_le (posSemidef_blockNoiseCov A B K₀ hW.posSemidef τ)
        hW_tilde hP₀.posSemidef (posSemidef_steadyStateNoiseCov_sub_blockNoiseCov hstab₀
          hW.posSemidef τ)
        (hasLaw_blockNoise_multivariateGaussian A B K₀ hW.posSemidef hw_meas hw_indep hw_law s τ)
  refine ⟨hmom, fun k ↦ ?_⟩
  have hK_pos : 0 < ‖K₁ - K₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hK_ne)
  have hPinv_pos : 0 < ‖P⁻¹‖ := opNorm_pos_of_posDef hP.inv
  have hdenom_pos : 0 < ‖K₁ - K₀‖ * Real.sqrt ‖P⁻¹‖ :=
    mul_pos hK_pos (Real.sqrt_pos.mpr hPinv_pos)
  set a : ℝ := M / (‖K₁ - K₀‖ * Real.sqrt ‖P⁻¹‖)
  have ha_ge : 2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ ≤ a := by
    rw [le_div_iff₀ hdenom_pos]; linarith
  let B_esc : ℝ := (8 * C₁ / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
    Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * C₂ / ‖P⁻¹‖) * (M / ‖K₁ - K₀‖) ^ 2)
  refine measureReal_switchedInput_ne_K₁_le (μ := μ) (B_esc := B_esc) A B K₁ K₀ M ht ?_ k
  intro r
  have hsub : {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
        M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖} ⊆
      {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
        a ≤ posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)} := by
    intro ω ⟨hex, hM⟩
    refine ⟨hex, ?_⟩
    set x := switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r
    have hle : M ≤ posDefVecNorm P x * (‖K₁ - K₀‖ * Real.sqrt ‖P⁻¹‖) :=
      calc M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀) x‖ := hM
        _ ≤ ‖K₁ - K₀‖ * ‖x‖ := (K₁ - K₀).l2_opNorm_mulVec x
        _ ≤ ‖K₁ - K₀‖ * (Real.sqrt ‖P⁻¹‖ * posDefVecNorm P x) :=
            mul_le_mul_of_nonneg_left (norm_le_sqrt_inv_opNorm_mul_posDefVecNorm hP x) hK_pos.le
        _ = posDefVecNorm P x * (‖K₁ - K₀‖ * Real.sqrt ‖P⁻¹‖) := by ring
    exact (div_le_iff₀ hdenom_pos).mpr hle
  have htail := renewal_state_tail_le_of_aux A B K₁ K₀ hP.posSemidef hρ hdec_K₁ ht hdec_K₀t M
    hw_meas hw_indep hC₁ hC₂ hw_tail hbn_tail r ha_ge
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans (htail.trans_eq ?_)
  rw [show a ^ 2 = (M / ‖K₁ - K₀‖) ^ 2 / ‖P⁻¹‖ by
    dsimp [a]; rw [div_pow, mul_pow, Real.sq_sqrt hPinv_pos.le, div_pow]; ring]
  congr 2; ring

/-- Repaired Gaussian state fourth-moment and fallback-probability theorem. -/
theorem thm_moment_prob_gaussian_repaired [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P₀ P W : Matrix (Fin n) (Fin n) ℝ) (M ρ₀ ρ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hstab₀ : (A + B * K₀).IsSchurStable)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hK_ne : K₁ ≠ K₀)
    (hM_ge : Real.sqrt (8 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖ ≤ M)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let c₄ := posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let C_bn := posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
      8 * C_bn
    let E_rep := (16 * (n : ℝ) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (2 * (n : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) *
        (M / ‖K₁ - K₀‖) ^ 2)
    (∀ k, ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄) ∧
    (∀ k, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤
      (t : ℝ) * E_rep) := by
  obtain ⟨hC₁, hC₂, hw_t, hbn_t, hM_eq⟩ :=
    gaussian_union_tail_hyp (ρ := ρ) A B K₀ hP hW hstab₀ ht hw_meas hw_indep hw_law
  have hmain := thm_moment_prob_gaussian_of_aux A B K₁ K₀ P₀ P W M ρ₀ ρ _ _ t w
    hP₀ hP hW hρ₀ hρ ht hstab₀ hdec₀ hdec_K₁ hdec_K₀t hw_meas hw_indep hw_law hC₁ hC₂
    hw_t hbn_t hK_ne ((congrArg (· * ‖K₁ - K₀‖) hM_eq).symm ▸ hM_ge)
  refine ⟨hmain.1, fun k ↦ (hmain.2 k).trans_eq ?_⟩
  have h1 : 8 * (2 * (n : ℝ)) = 16 * (n : ℝ) := by ring
  have h2 : (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * (2 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖)⁻¹ /
      ‖P⁻¹‖ = (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (2 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) := by ring
  rw [h1, h2]

/-- Dimension-free Chernoff Gaussian state fourth-moment and fallback-probability theorem. -/
theorem thm_moment_prob_gaussian_chernoff [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P₀ P W : Matrix (Fin n) (Fin n) ℝ) (M ρ₀ ρ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hstab₀ : (A + B * K₀).IsSchurStable)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hK_ne : K₁ ≠ K₀)
    (hM_ge : Real.sqrt (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖ ≤ M)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let c₄ := posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let C_bn := posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
      8 * C_bn
    let E_ch := ((2 : ℝ) ^ (n + 3) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (4 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) *
        (M / ‖K₁ - K₀‖) ^ 2)
    (∀ k, ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄) ∧
    (∀ k, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤
      (t : ℝ) * E_ch) := by
  obtain ⟨hC₁, hC₂, hw_t, hbn_t, hM_eq⟩ :=
    gaussian_chernoff_tail_hyp (ρ := ρ) A B K₀ hP hW hstab₀ ht hw_meas hw_indep hw_law
  have hmain := thm_moment_prob_gaussian_of_aux A B K₁ K₀ P₀ P W M ρ₀ ρ _ _ t w
    hP₀ hP hW hρ₀ hρ ht hstab₀ hdec₀ hdec_K₁ hdec_K₀t hw_meas hw_indep hw_law hC₁ hC₂
    hw_t hbn_t hK_ne ((congrArg (· * ‖K₁ - K₀‖) hM_eq).symm ▸ hM_ge)
  refine ⟨hmain.1, fun k ↦ (hmain.2 k).trans_eq ?_⟩
  have h1 : 8 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 3) := by ring
  have h2 : (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * (4 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖)⁻¹ / ‖P⁻¹‖ =
      (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (4 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) := by ring
  rw [h1, h2]

private noncomputable abbrev switchedCostDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  lqCost μ Q R (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
      (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
    lqCost μ Q R (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
      (fun k ω ↦ Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k))

private lemma lq_abs_gap_of_gaussian_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ B₄ B_esc : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ : 0 < ρ ∧ ρ < 1) (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hM : 0 ≤ M) (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ)
    (hB₄_nn : 0 ≤ B₄) (hB_esc_nn : 0 ≤ B_esc)
    (hx_four : ∀ k,
      ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 4 ∂μ ≤ B₄)
    (hF_prob : ∀ k, μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤ B_esc) :
    let Q₁ := Q + K₁ᵀ * R * K₁
    let A₁ := A + B * K₁
    let Δ₁ := B * (K₀ - K₁)
    let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
    let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
    let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
      ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
    let G := B₄ ^ (1 / 4 : ℝ) * B_esc ^ (1 / 4 : ℝ)
    |switchedCostDiff μ A B K₁ K₀ Q R M t w| ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 := by
  simpa only [Real.mul_rpow hB₄_nn hB_esc_nn] using
    lq_abs_gap_bound A B K₁ K₀ Q P₀ P W R M ρ B₄ B_esc t w
      hQ hR hP₀ hP hρ hdec_K₁ hM hw_meas hw_indep
      (fun k ↦ memLp_four_of_hasLaw_gaussian (hw_law k))
      (fun k ↦ integral_eq_zero_of_hasLaw_gaussian (hw_law k))
      (fun k ↦ covMatrix_eq_of_hasLaw_gaussian hW.posSemidef (hw_law k))
      hB₄_nn hB_esc_nn hx_four hF_prob

private noncomputable abbrev chernoffB₄ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P₀ P W : Matrix (Fin n) (Fin n) ℝ) (ρ₀ ρ : ℝ) : ℝ :=
  16 * posDefMatNorm P P₀ ^ 2 *
      (posDefMatNorm (steadyStateNoiseCov A B K₀ W)⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) /
      ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
    8 * (posDefMatNorm (steadyStateNoiseCov A B K₀ W)⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n))

private noncomputable abbrev chernoffE (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P W : Matrix (Fin n) (Fin n) ℝ) (M ρ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (n + 3) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
    Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
      (4 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * (M / ‖K₁ - K₀‖) ^ 2)

private lemma lq_abs_gap_gaussian_chernoff [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ₀ ρ : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hstab₀ : (A + B * K₀).IsSchurStable)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hK_ne : K₁ ≠ K₀)
    (hM_ge : Real.sqrt (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖ ≤ M)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    let Q₁ := Q + K₁ᵀ * R * K₁
    let A₁ := A + B * K₁
    let Δ₁ := B * (K₀ - K₁)
    let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
    let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
    let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
      ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
    let G := chernoffB₄ A B K₀ P₀ P W ρ₀ ρ ^ (1 / 4 : ℝ) *
      ((t : ℝ) * chernoffE A B K₁ K₀ P W M ρ) ^ (1 / 4 : ℝ)
    |switchedCostDiff μ A B K₁ K₀ Q R M t w| ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 := by
  have hmp := thm_moment_prob_gaussian_chernoff A B K₁ K₀ P₀ P W M ρ₀ ρ t w
    hP₀ hP hW hρ₀ hρ ht hstab₀ hdec₀ hdec_K₁ hdec_K₀t hK_ne hM_ge hw_meas hw_indep hw_law
  have h1mρ₀ : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  have h1mρ12 : 0 < 1 - ρ ^ (1 / 2 : ℝ) := sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have h1mρ14 : 0 < 1 - ρ ^ (1 / 4 : ℝ) := sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have hM_nn : 0 ≤ M :=
    (by positivity : 0 ≤ Real.sqrt (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖).trans hM_ge
  have hB₄_nn : 0 ≤ 16 * posDefMatNorm P P₀ ^ 2 *
      (posDefMatNorm (steadyStateNoiseCov A B K₀ W)⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) /
      ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
      8 * (posDefMatNorm (steadyStateNoiseCov A B K₀ W)⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) := by
    positivity
  have hB_esc_nn : 0 ≤ (t : ℝ) * (((2 : ℝ) ^ (n + 3) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (4 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * (M / ‖K₁ - K₀‖) ^ 2)) := by
    positivity
  exact lq_abs_gap_of_gaussian_bounds A B K₁ K₀ Q P₀ P W R M ρ _ _ t w hQ hR hP₀ hP hW
    hρ hdec_K₁ hM_nn hw_meas hw_indep hw_law hB₄_nn hB_esc_nn hmp.1 hmp.2

/-- Repaired infinite-horizon LQ cost performance gap bound under i.i.d. Gaussian noise. -/
theorem thm_gap_gaussian_repaired [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ₀ ρ : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hstab₀ : (A + B * K₀).IsSchurStable)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hK_ne : K₁ ≠ K₀)
    (hM_ge : Real.sqrt (8 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖ ≤ M)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    let Q₁ := Q + K₁ᵀ * R * K₁
    let A₁ := A + B * K₁
    let Δ₁ := B * (K₀ - K₁)
    let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let c₄ := posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let C_bn := posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
      8 * C_bn
    let E_rep := (16 * (n : ℝ) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (2 * (n : ℝ) * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) *
        (M / ‖K₁ - K₀‖) ^ 2)
    let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
    let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
      ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
    let C₄ := B₄ ^ (1 / 4 : ℝ)
    let G := C₄ * ((t : ℝ) * E_rep) ^ (1 / 4 : ℝ)
    lqCost μ Q R (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
      lqCost μ Q R (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 := by
  have hmp := thm_moment_prob_gaussian_repaired A B K₁ K₀ P₀ P W M ρ₀ ρ t w
    hP₀ hP hW hρ₀ hρ ht hstab₀ hdec₀ hdec_K₁ hdec_K₀t hK_ne hM_ge hw_meas hw_indep hw_law
  have h1mρ₀ : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  have h1mρ12 : 0 < 1 - ρ ^ (1 / 2 : ℝ) := sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have h1mρ14 : 0 < 1 - ρ ^ (1 / 4 : ℝ) := sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have hM_nn : 0 ≤ M :=
    (by positivity : 0 ≤ Real.sqrt (8 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖).trans hM_ge
  have hB₄_nn : 0 ≤ 16 * posDefMatNorm P P₀ ^ 2 *
      (posDefMatNorm (steadyStateNoiseCov A B K₀ W)⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) /
      ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
      8 * (posDefMatNorm (steadyStateNoiseCov A B K₀ W)⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) := by
    positivity
  have hB_esc_nn : 0 ≤ (t : ℝ) * ((16 * (n : ℝ) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (2 * (n : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖)) * (M / ‖K₁ - K₀‖) ^ 2)) := by
    positivity
  exact (le_abs_self _).trans (lq_abs_gap_of_gaussian_bounds A B K₁ K₀ Q P₀ P W R M ρ _ _ t w
    hQ hR hP₀ hP hW hρ hdec_K₁ hM_nn hw_meas hw_indep hw_law hB₄_nn hB_esc_nn hmp.1 hmp.2)

/-- Dimension-free Chernoff infinite-horizon LQ cost performance gap bound under i.i.d. Gaussian
noise. -/
theorem thm_gap_gaussian_chernoff [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ₀ ρ : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hstab₀ : (A + B * K₀).IsSchurStable)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hK_ne : K₁ ≠ K₀)
    (hM_ge : Real.sqrt (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
      (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖ ≤ M)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    let Q₁ := Q + K₁ᵀ * R * K₁
    let A₁ := A + B * K₁
    let Δ₁ := B * (K₀ - K₁)
    let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let c₄ := posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let C_bn := posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n)
    let B₄ := 16 * posDefMatNorm P P₀ ^ 2 * c₄ / ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
      8 * C_bn
    let E_ch := ((2 : ℝ) ^ (n + 3) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (4 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) *
        (M / ‖K₁ - K₀‖) ^ 2)
    let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
    let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
      ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
    let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
    let C₄ := B₄ ^ (1 / 4 : ℝ)
    let G := C₄ * ((t : ℝ) * E_ch) ^ (1 / 4 : ℝ)
    lqCost μ Q R (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
        (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
      lqCost μ Q R (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
        (fun k ω ↦ Matrix.toEuclideanLin K₁ (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
      2 * C₁ * C₂ * G + (C₂ ^ 2 + C₃) * G ^ 2 :=
  (le_abs_self _).trans (lq_abs_gap_gaussian_chernoff A B K₁ K₀ Q P₀ P W R M ρ₀ ρ t w hQ hR hP₀
    hP hW hρ₀ hρ ht hstab₀ hdec₀ hdec_K₁ hdec_K₀t hK_ne hM_ge hw_meas hw_indep hw_law)

end GaussianMomentProbAndGap

section SuperexponentialDecay

variable {n m : ℕ}

/-- Existence of a sufficiently large dwell time $t_0 \ge 1$ guaranteeing the common quadratic
Lyapunov decrease condition `((A + B K₀)^t)^T P (A + B K₀)^t ≺ ρ P` for every $t \ge t_0$. -/
theorem exists_dwellTime_common_lyapunov (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (hstab₀ : (A + B * K₀).IsSchurStable) (hP : P.PosDef) (hρ : 0 < ρ) :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef := by
  have hPt : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hsymm_fn : ∀ t : ℕ,
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).IsHermitian := fun t ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, hPt, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPt, Matrix.mul_assoc]
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, le_rfl, fun t _ ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (hsymm_fn t) fun x hx ↦
        (hx (Subsingleton.elim x 0)).elim⟩
  · have : NeZero n := ⟨hn⟩
    set A₀ : Matrix (Fin n) (Fin n) ℝ := A + B * K₀
    have hPinv_pos : 0 < ‖P⁻¹‖ := opNorm_pos_of_posDef hP.inv
    have htend : Tendsto (fun t : ℕ ↦ ‖P‖ * ‖A₀ ^ t‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℕ ↦ ‖A₀ ^ t‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (Matrix.isSchurStable_iff.mp hstab₀)
      simpa using tendsto_const_nhds.mul (h0.pow 2)
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds
      (mul_pos hρ (inv_pos.mpr hPinv_pos))))
    refine ⟨max 1 t₁, le_max_left 1 t₁, fun t ht ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (hsymm_fn t) fun x hx ↦ ?_⟩
    have hlt_t : ‖P‖ * ‖A₀ ^ t‖ ^ 2 < ρ * ‖P⁻¹‖⁻¹ := ht₁ t ((le_max_right 1 t₁).trans ht)
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hv_pos : 0 < ‖v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h))
    have h1 : ‖P⁻¹‖⁻¹ * ‖v‖ ^ 2 ≤ posDefVecNorm P v ^ 2 := by
      have hsq := norm_sq_le_inv_opNorm_mul_posDefVecNorm_sq hP v
      rwa [inv_mul_le_iff₀ hPinv_pos]
    have h2 : posDefVecNorm P (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2 ≤
        ‖P‖ * ‖A₀ ^ t‖ ^ 2 * ‖v‖ ^ 2 := by
      calc posDefVecNorm P (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2
          ≤ ‖P‖ * ‖Matrix.toEuclideanLin (A₀ ^ t) v‖ ^ 2 :=
            posDefVecNorm_sq_le_opNorm_mul_sq hP.posSemidef _
        _ ≤ ‖P‖ * (‖A₀ ^ t‖ * ‖v‖) ^ 2 := by gcongr; exact (A₀ ^ t).l2_opNorm_mulVec v
        _ = ‖P‖ * ‖A₀ ^ t‖ ^ 2 * ‖v‖ ^ 2 := by ring
    have heq_quad : star x ⬝ᵥ ((ρ • P - (A₀ ^ t)ᵀ * P * A₀ ^ t) *ᵥ x) =
        ρ * posDefVecNorm P v ^ 2 - posDefVecNorm P (Matrix.toEuclideanLin (A₀ ^ t) v) ^ 2 := by
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, ← posDefVecNorm_sq_eq_dotProduct hP.posSemidef v]
      congr 1
      have hAv : (A₀ ^ t) *ᵥ x = (Matrix.toEuclideanLin (A₀ ^ t) v).ofLp := rfl
      rw [posDefVecNorm_sq_eq_dotProduct hP.posSemidef, ← hAv,
        ← Matrix.mulVec_mulVec x ((A₀ ^ t)ᵀ * P) (A₀ ^ t),
        ← Matrix.mulVec_mulVec (A₀ ^ t *ᵥ x) ((A₀ ^ t)ᵀ) P,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [heq_quad]
    nlinarith [mul_pos (sub_pos.mpr hlt_t) hv_pos]

private lemma cor_superexponential_abs_helper [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ ρ : ℝ) (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hstab₀ : (A + B * K₀).IsSchurStable) (hK_ne : K₁ ≠ K₀) :
    let W_tilde := steadyStateNoiseCov A B K₀ W
    let c := (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (16 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖ * ‖K₁ - K₀‖ ^ 2)
    0 < c ∧
    ∃ C ≥ 0, ∃ M₀ > 0, ∃ t₀ ≥ 1,
      ∀ (M : ℝ) (t : ℕ), M₀ ≤ M → t₀ ≤ t →
        (t : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * M ^ 2) ≤ 1 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)),
          (∀ k, Measurable (w k)) → iIndepFun w μ →
          (∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) →
          |switchedCostDiff μ A B K₁ K₀ Q R M t w| ≤
            C * (t : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * M ^ 2) := by
  set W_tilde := steadyStateNoiseCov A B K₀ W
  have hWt_pos : 0 < ‖W_tilde‖ := opNorm_pos_of_posDef (posDef_steadyStateNoiseCov hstab₀ hW)
  have hP_pos : 0 < ‖P‖ := opNorm_pos_of_posDef hP
  have hPinv_pos : 0 < ‖P⁻¹‖ := opNorm_pos_of_posDef hP.inv
  have hK_pos : 0 < ‖K₁ - K₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hK_ne)
  have h1mρ14 : 0 < 1 - ρ ^ (1 / 4 : ℝ) := sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have h1mρ12 : 0 < 1 - ρ ^ (1 / 2 : ℝ) := sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  have h1mρ₀2 : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  have hmin_pos : 0 < min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 := by
    rw [Real.rpow_neg hρ.1.le]
    exact lt_min (sub_pos.mpr ((one_lt_inv₀ (Real.rpow_pos_of_pos hρ.1 _)).mpr
      (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num)))) zero_lt_one
  set c : ℝ := (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (16 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖ * ‖K₁ - K₀‖ ^ 2)
  let Q₁ := Q + K₁ᵀ * R * K₁
  let A₁ := A + B * K₁
  let Δ₁ := B * (K₀ - K₁)
  let Δ₂ := K₀ᵀ * R * K₀ - K₁ᵀ * R * K₁
  let B₄ := 16 * posDefMatNorm P P₀ ^ 2 *
      (posDefMatNorm W_tilde⁻¹ P ^ 2 * ((n : ℝ) ^ 2 + 2 * n)) /
      ((1 - ρ₀ ^ 2) * (1 - ρ ^ (1 / 2 : ℝ)) ^ 7) +
    8 * (posDefMatNorm W_tilde⁻¹ P₀ ^ 2 * ((n : ℝ) ^ 2 + 2 * n))
  let K_ch := ((2 : ℝ) ^ (n + 3) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) ^ (1 / 4 : ℝ)
  let C₁ := Real.sqrt ((W * P).trace * posDefMatNorm P Q₁ / (1 - ρ))
  let C₂ := inducedMatNorm Q₁ Δ₁ * Real.sqrt (posDefMatNorm P₀ Q₁) *
    ∑' s : ℕ, inducedMatNorm Q₁ (A₁ ^ s)
  let C₃ := ‖Δ₂‖ * ‖P₀⁻¹‖
  let C_pre := B₄ ^ (1 / 4 : ℝ) * K_ch
  let C := 2 * C₁ * C₂ * C_pre + (C₂ ^ 2 + C₃) * C_pre ^ 2
  let M₀ := Real.sqrt (16 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖
  have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (mul_nonneg (inducedMatNorm_nonneg _ _)
    (Real.sqrt_nonneg _)) (tsum_nonneg fun s ↦ inducedMatNorm_nonneg _ _)
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC_pre_nn : 0 ≤ C_pre := by positivity
  obtain ⟨t₀, ht₀_ge, ht₀⟩ := exists_dwellTime_common_lyapunov A B K₀ P ρ hstab₀ hP hρ.1
  refine ⟨by positivity, C, by positivity, M₀, by positivity, t₀, ht₀_ge, ?_⟩
  intro M t hM_ge ht_ge hu_le Ω _ μ _ w hw_meas hw_indep hw_law
  have habs := lq_abs_gap_gaussian_chernoff A B K₁ K₀ Q P₀ P W R M ρ₀ ρ t w hQ hR hP₀ hP hW
    hρ₀ hρ (ht₀_ge.trans ht_ge) hstab₀ hdec₀ hdec_K₁ (ht₀ t ht_ge) hK_ne hM_ge
    hw_meas hw_indep hw_law
  set E_ch := ((2 : ℝ) ^ (n + 3) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
    Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (4 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) *
      (M / ‖K₁ - K₀‖) ^ 2)
  set u : ℝ := (t : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * M ^ 2)
  have hexp_rpow : (Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
      (4 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) * (M / ‖K₁ - K₀‖) ^ 2)) ^ (1 / 4 : ℝ) =
      Real.exp (-c * M ^ 2) := by
    rw [← Real.exp_mul]; congr 1; dsimp [c]
    field_simp [hWt_pos.ne', hP_pos.ne', hPinv_pos.ne', hK_pos.ne']; ring
  have hG_eq : B₄ ^ (1 / 4 : ℝ) * ((t : ℝ) * E_ch) ^ (1 / 4 : ℝ) = C_pre * u := by
    have h1 : (t : ℝ) * E_ch = ((2 : ℝ) ^ (n + 3) / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
        ((t : ℝ) * Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 / (4 * ‖W_tilde‖ * ‖P‖ * ‖P⁻¹‖)) *
          (M / ‖K₁ - K₀‖) ^ 2)) := by dsimp [E_ch]; ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (Nat.cast_nonneg t) (Real.exp_pos _).le, hexp_rpow]
    dsimp [C_pre, K_ch, u]; ring
  have hu_sq : u ^ 2 ≤ u := by nlinarith [(by positivity : 0 ≤ u)]
  refine habs.trans ?_
  rw [hG_eq]
  calc 2 * C₁ * C₂ * (C_pre * u) + (C₂ ^ 2 + C₃) * (C_pre * u) ^ 2
      = 2 * C₁ * C₂ * C_pre * u + (C₂ ^ 2 + C₃) * C_pre ^ 2 * u ^ 2 := by ring
    _ ≤ 2 * C₁ * C₂ * C_pre * u + (C₂ ^ 2 + C₃) * C_pre ^ 2 * u := by gcongr
    _ = C * (t : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * M ^ 2) := by dsimp [C, u]; ring

/-- Super-exponential decay of the switching performance loss: with
$c = (1 - \rho^{1/4})^2 / (16 \|\tilde{W}\| \|P\| \|P^{-1}\| \|K_1 - K_0\|^2) > 0$,
$J^{K_1, M, t} - J^{K_1} \le C t^{1/4} \exp(-c M^2)$ for all sufficiently large $M, t$ satisfying
$t^{1/4} \exp(-c M^2) \le 1$, uniformly over all probability spaces and i.i.d. Gaussian noise
sequences. -/
theorem cor_superexponential [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ ρ : ℝ) (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hstab₀ : (A + B * K₀).IsSchurStable) (hK_ne : K₁ ≠ K₀) :
    let c := (1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
      (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖ * ‖K₁ - K₀‖ ^ 2)
    0 < c ∧
    ∃ C ≥ 0, ∃ M₀ > 0, ∃ t₀ ≥ 1,
      ∀ (M : ℝ) (t : ℕ), M₀ ≤ M → t₀ ≤ t →
        (t : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * M ^ 2) ≤ 1 →
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)),
          (∀ k, Measurable (w k)) → iIndepFun w μ →
          (∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) →
          lqCost μ Q R
              (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
              (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) -
            lqCost μ Q R
              (fun k ω ↦ linearFeedbackState A B K₁ (fun s ↦ w s ω) k)
              (fun k ω ↦ Matrix.toEuclideanLin K₁
                (linearFeedbackState A B K₁ (fun s ↦ w s ω) k)) ≤
            C * (t : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * M ^ 2) := by
  obtain ⟨hc, C, hC, M₀, hM₀, t₀, ht₀, hbound⟩ :=
    cor_superexponential_abs_helper A B K₁ K₀ Q P₀ P W R ρ₀ ρ hQ hR hP₀ hP hW hρ₀ hρ hdec₀
      hdec_K₁ hstab₀ hK_ne
  exact ⟨hc, C, hC, M₀, hM₀, t₀, ht₀, fun M t hM ht hu Ω _ μ _ w hw_m hw_i hw_l ↦
    (le_abs_self _).trans (hbound M t hM ht hu w hw_m hw_i hw_l)⟩

/-- Asymptotic big-O form of `cor_superexponential`: as $M_k \to \infty$, $t_k \to \infty$, and
$t_k^{1/4} \exp(-c M_k^2) \to 0$,
$$J^{K_1, M_k, t_k} - J^{K_1} = O\left(t_k^{1/4} \exp(-c M_k^2)\right).$$ -/
theorem cor_superexponential_isBigO [NeZero n]
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (μ k)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ P W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ ρ : ℝ) (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hP : P.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hstab₀ : (A + B * K₀).IsSchurStable) (hK_ne : K₁ ≠ K₀)
    (M : ℕ → ℝ) (t : ℕ → ℕ)
    (hM_tendsto : Tendsto M atTop atTop) (ht_tendsto : Tendsto t atTop atTop)
    (htM_tendsto : Tendsto (fun k ↦ (t k : ℝ) ^ (1 / 4 : ℝ) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖ * ‖K₁ - K₀‖ ^ 2)) *
        (M k) ^ 2)) atTop (𝓝 0))
    (w : ∀ k, ℕ → Ω k → EuclideanSpace ℝ (Fin n))
    (hw_meas : ∀ k s, Measurable (w k s)) (hw_indep : ∀ k, iIndepFun (w k) (μ k))
    (hw_law : ∀ k s, HasLaw (w k s) (multivariateGaussian 0 W) (μ k)) :
    (fun k ↦
      lqCost (μ k) Q R
        (fun s ω ↦ switchedState A B K₁ K₀ (M k) (t k) (fun r ↦ w k r ω) s)
        (fun s ω ↦ switchedInput A B K₁ K₀ (M k) (t k) (fun r ↦ w k r ω) s) -
      lqCost (μ k) Q R
        (fun s ω ↦ linearFeedbackState A B K₁ (fun r ↦ w k r ω) s)
        (fun s ω ↦ Matrix.toEuclideanLin K₁
          (linearFeedbackState A B K₁ (fun r ↦ w k r ω) s))) =O[atTop]
      (fun k ↦ (t k : ℝ) ^ (1 / 4 : ℝ) *
        Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
          (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖ * ‖K₁ - K₀‖ ^ 2)) *
          (M k) ^ 2)) := by
  obtain ⟨_, C, _, M₀, _, t₀, _, hbound⟩ :=
    cor_superexponential_abs_helper A B K₁ K₀ Q P₀ P W R ρ₀ ρ hQ hR hP₀ hP hW hρ₀ hρ hdec₀
      hdec_K₁ hstab₀ hK_ne
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  have hev_M : ∀ᶠ k in atTop, M₀ ≤ M k := hM_tendsto.eventually (eventually_ge_atTop M₀)
  have hev_t : ∀ᶠ k in atTop, t₀ ≤ t k := ht_tendsto.eventually (eventually_ge_atTop t₀)
  have hev_u : ∀ᶠ k in atTop, (t k : ℝ) ^ (1 / 4 : ℝ) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖ * ‖K₁ - K₀‖ ^ 2)) *
        (M k) ^ 2) ≤ 1 :=
    (htM_tendsto.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [hev_M, hev_t, hev_u] with k hMk htk huk
  have habs := hbound (M k) (t k) hMk htk huk (w k) (hw_meas k) (hw_indep k) (hw_law k)
  have hu_nn : 0 ≤ (t k : ℝ) ^ (1 / 4 : ℝ) *
      Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 /
        (16 * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖ * ‖K₁ - K₀‖ ^ 2)) *
        (M k) ^ 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu_nn]
  exact habs.trans_eq (by ring)

end SuperexponentialDecay

section Witness

/-- Intended-domain 2D controllable witness jointly satisfying all hypotheses of
`thm_moment_prob_gaussian_repaired`, `thm_gap_gaussian_repaired`, and `cor_superexponential` with
unstable open-loop plant $A$, distinct stabilizing gains $K_1 \neq K_0$, positive-definite
$Q, R, P_0, P, W$, dwell time $t = 2$, large threshold $M$, and an i.i.d. Gaussian noise sequence
on an infinite product probability space. -/
theorem exists_intended_domain_gaussian_switching_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (K₁ K₀ : Matrix (Fin 1) (Fin 2) ℝ)
      (Q P₀ P W : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (ρ₀ ρ : ℝ) (t : ℕ) (M : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      ¬ A.IsSchurStable ∧
      (A + B * K₀).IsSchurStable ∧
      K₁ ≠ K₀ ∧
      Q.PosDef ∧ R.PosDef ∧ P₀.PosDef ∧ P.PosDef ∧ W.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ t ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef ∧
      (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef ∧
      (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef ∧
      Real.sqrt (8 * (2 : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
        (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖ ≤ M ∧
      (∀ k, Measurable (w k)) ∧
      iIndepFun w μ ∧
      (∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ match i with | 0 => 0 | 1 => 1
  let K₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with | 0 => 0 | 1 => -2
  let K₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with | 0 => 0 | 1 => -3 / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 6]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 5]
  let ρ₀ : ℝ := 1 / 2
  let ρ : ℝ := 1 / 2
  let t : ℕ := 2
  let M : ℝ := Real.sqrt (8 * (2 : ℝ) * ‖steadyStateNoiseCov A B K₀ W‖ * ‖P‖ * ‖P⁻¹‖) *
    (1 - ρ ^ (1 / 4 : ℝ))⁻¹ * ‖K₁ - K₀‖
  have hA_unstab : ¬ A.IsSchurStable := by
    intro hstab
    have hpow : ∀ k : ℕ, (A ^ k) 1 0 = 0 ∧ (A ^ k) 1 1 = (2 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : A 1 0 = 0 := rfl
        have h11 : A 1 1 = 2 := rfl
        rw [ih.1, ih.2, h10, h11]; constructor <;> ring
    have hlim := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
      (Matrix.isSchurStable_iff.mp hstab)) 1)) 1)
    have h0 : (1 : ℝ) ≤ (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := ge_of_tendsto' hlim fun k ↦ by
      rw [(hpow k).2]; exact one_le_pow₀ (by norm_num)
    exact absurd h0 (by norm_num)
  have hA0 : A + B * K₀ = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K₀, Matrix.mul_apply]
  have hA0_sq : (A + B * K₀) ^ 2 = 0 := by
    rw [sq, hA0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hK_ne : K₁ ≠ K₀ := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [K₁, K₀] at h01
  have hP₀ : P₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlyap₀ : (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 := by
    rw [hA0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀, Q, R, K₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef := by
    have heq : ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀) = Matrix.diagonal ![1 / 2, 2] := by
      rw [hA0]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [ρ₀, P₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [heq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA1 : A + B * K₁ = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 / 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K₁, Matrix.mul_apply]; norm_num
  have hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef := by
    have heq : ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁) = Matrix.diagonal ![1 / 2, 1 / 4] := by
      rw [hA1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [ρ, P, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
    rw [heq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef := by
    have heq : ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t =
        Matrix.diagonal ![1 / 2, 5 / 2] := by
      dsimp [t]; rw [hA0_sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, P]; norm_num
    rw [heq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let Ω : Type := ℕ → EuclideanSpace ℝ (Fin 2)
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ multivariateGaussian 0 W)
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply k
  have hw_indep : iIndepFun w μ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
  have hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ := fun k ↦
    ⟨(hw_meas k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ multivariateGaussian 0 W) k⟩
  exact ⟨A, B, K₁, K₀, Q, P₀, P, W, R, ρ₀, ρ, t, M, Ω, inferInstance, μ, inferInstance, w,
    hA_unstab, IsNilpotent.isSchurStable ⟨2, hA0_sq⟩, hK_ne, Matrix.PosDef.one, Matrix.PosDef.one,
    hP₀, hP, Matrix.PosDef.one, by norm_num, by norm_num, by norm_num, by norm_num, by omega,
    hlyap₀, hdec₀, hdec_K₁, hdec_K₀t, le_rfl, hw_meas, hw_indep, hw_law⟩

end Witness

end Papers.arxiv_2210_14595
