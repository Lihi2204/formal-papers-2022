module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03582.ChannelModel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import PaperLib.Analysis.Bochner.CramerWold
import Papers.arxiv_2208_03582.FourierChiSquared

/-!
# Channel Moments, Chi-Squared Characteristic Function, and CLT Asymptotics

This module formalizes the first- and second-order moments, Central Limit Theorem (CLT)
asymptotics as `M, N → ∞`, exact complex Gaussian laws of `E_m` and `F`, and central chi-squared
characteristic function of `∑ m, ‖E_m‖^2` for the hybrid RIS over-the-air uplink NOMA system of
Arslan et al. (`arXiv:2208.03582v1`) under standard Lean axioms.

## Main declarations

* `InfChannelIndex`, `InfChannelOmega`, `infChannelMeasure`, `toChannelRealizationInf`: countable
  product probability space `Measure.infinitePi` for asymptotic `M, N → ∞` limits.
* `memLp_rvA`, `integral_rvA`, `variance_rvA`, `tendstoInDistribution_rvA`: exact moments and CLT
  convergence of `A`.
* `memLp_rvB`, `integral_rvB`, `integral_norm_sq_rvB`, `variance_re_rvB`, `variance_im_rvB`,
  `covariance_re_im_rvB`, `tendstoInDistribution_re_rvB`, `tendstoInDistribution_im_rvB`,
  `tendstoInDistribution_rvB`: exact moments, real/imaginary variances, zero real-imaginary
  covariance, marginal CLTs, and full `ℂ`-valued complex Gaussian CLT convergence of `B`.
* `memLp_rvC`, `integral_rvC`, `integral_norm_sq_rvC`, `variance_re_rvC`, `variance_im_rvC`,
  `covariance_re_im_rvC`, `tendstoInDistribution_re_rvC`, `tendstoInDistribution_im_rvC`,
  `tendstoInDistribution_rvC`: exact moments, marginal CLTs, and full `ℂ`-valued complex Gaussian
  CLT convergence of `C`.
* `memLp_rvD`, `integral_rvD`, `variance_rvD`, `tendstoInDistribution_rvD`: exact moments and CLT
  convergence of `D`.
* `hasLaw_rvE`, `iIndepFun_rvE`, `integral_rvE`, `integral_norm_sq_rvE`,
  `integral_sum_norm_sq_rvE`, `memLp_sum_norm_sq_rvE`,
  `charFun_sum_norm_sq_of_iIndepFun_complexGaussianLaw`, `charFun_sum_norm_sq_rvE`,
  `hasLaw_rvF`, `integral_rvF`, `integral_norm_sq_rvF`, `variance_re_rvF`, `variance_im_rvF`:
  exact laws, moments, and central chi-squared characteristic function of `E_m` and `F`.

## Source correspondence

Corresponds to `main.tex`, Section III and Appendices A–C:
Lemma 1, Lemma 2, Lemma 3,
Table I, and Eq..

## Formalization Notes

* In `arXiv:2208.03582v1`, Section III (`main.tex:210`), `F` is written as `F = W_0` after
  Eqs., whereas Lemma 3, Table I,
  and Appendix C treat `F ~ CN(0, W_0)` (`hasLaw_rvF`, `integral_norm_sq_rvF`).
* In Lemma 3 and Table I, the variance of `E` is
  written `\sigma_{BS}^2` for `\sigma_{h_{BS}}^2` (`v.sigmaSqHBS`), and Table I heads its
  variance column `\sigma^2` while Lemmas 1–3 write `\sigma_A, \dots, \sigma_F` for the same
  variances.
-/

namespace Papers.arxiv_2208_03582

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder RealInnerProductSpace

/-! ### Infinite Product Channel Space and CLT Helpers -/

/-- Countable channel index type for asymptotic `M, N → ∞` Central Limit Theorem limits. -/
inductive InfChannelIndex where
  /-- User-1 to active-RIS element `m` channel coordinate. -/
  | h1 (m : ℕ)
  /-- User-2 to active-RIS element `m` channel coordinate. -/
  | h2 (m : ℕ)
  /-- Active-RIS element `m` to BS channel coordinate. -/
  | hBS (m : ℕ)
  /-- User-1 to passive-RIS element `n` channel coordinate. -/
  | g1 (n : ℕ)
  /-- User-2 to passive-RIS element `n` channel coordinate. -/
  | g2 (n : ℕ)
  /-- Passive-RIS element `n` to BS channel coordinate. -/
  | gBS (n : ℕ)
  /-- Active-RIS element `m` amplifier noise coordinate. -/
  | z (m : ℕ)
  /-- Base-station AWGN coordinate. -/
  | w0
  deriving DecidableEq

/-- Countable product sample space `InfChannelIndex → ℂ`. -/
abbrev InfChannelOmega := InfChannelIndex → ℂ

/-- Coordinate variance assignment on `InfChannelIndex`. -/
def ChannelVariances.infCoordVariance (v : ChannelVariances) : InfChannelIndex → ℝ
  | .h1 _ => v.sigmaSqH1 | .h2 _ => v.sigmaSqH2 | .hBS _ => v.sigmaSqHBS
  | .g1 _ => v.sigmaSqG1 | .g2 _ => v.sigmaSqG2 | .gBS _ => v.sigmaSqGBS
  | .z _ => v.sigmaSqZ | .w0 => v.W0

/-- Infinite product probability measure on `InfChannelOmega` via `Measure.infinitePi`. -/
def infChannelMeasure (v : ChannelVariances) : Measure InfChannelOmega :=
  Measure.infinitePi fun idx ↦ complexGaussianLaw (v.infCoordVariance idx)

/-- Definitional unfolding lemma for `infChannelMeasure`. -/
theorem infChannelMeasure_def (v : ChannelVariances) :
    infChannelMeasure v =
      Measure.infinitePi fun idx ↦ complexGaussianLaw (v.infCoordVariance idx) := rfl

/-- `infChannelMeasure v` is a probability measure. -/
instance isProbabilityMeasure_infChannelMeasure (v : ChannelVariances) :
    IsProbabilityMeasure (infChannelMeasure v) := by
  rw [infChannelMeasure_def]; infer_instance

/-- Truncate an infinite channel sample `ω : InfChannelOmega` to `ChannelRealization M N`. -/
def toChannelRealizationInf (M N : ℕ) (ω : InfChannelOmega) : ChannelRealization M N where
  h1 m := ω (.h1 m.val); h2 m := ω (.h2 m.val); hBS m := ω (.hBS m.val)
  g1 n := ω (.g1 n.val); g2 n := ω (.g2 n.val); gBS n := ω (.gBS n.val)
  z m := ω (.z m.val); w0 := ω .w0

private lemma tendstoInDistribution_infBlockCLT {k : ℕ} (v : ChannelVariances)
    (u : ℕ → Fin k → InfChannelIndex) (uFin : Fin k → ChannelIndex 1 1)
    (hu_inj : ∀ m, Function.Injective (u m)) (huFin_inj : Function.Injective uFin)
    (hu_disj : Pairwise fun m₁ m₂ ↦ Disjoint (Set.range (u m₁)) (Set.range (u m₂)))
    (hu_var : ∀ m j, v.infCoordVariance (u m j) = v.coordVariance (uFin j))
    (g : (Fin k → ℂ) → ℝ) (hg : Measurable g) {μVal σSqVal : ℝ}
    (hMean : ∫ ω : ChannelOmega 1 1, g (fun j ↦ ω (uFin j)) ∂channelMeasure 1 1 v = μVal)
    (hVar : variance (fun ω : ChannelOmega 1 1 ↦ g (fun j ↦ ω (uFin j)))
      (channelMeasure 1 1 v) = σSqVal)
    (hLp : MemLp (fun ω : ChannelOmega 1 1 ↦ g (fun j ↦ ω (uFin j))) 2 (channelMeasure 1 1 v))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 σSqVal.toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt n)⁻¹ * (∑ m ∈ Finset.range n, g (fun j ↦ ω (u m j)) - n * μVal))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  let P := infChannelMeasure v
  let X : ℕ → InfChannelOmega → ℝ := fun m ω ↦ g (fun j ↦ ω (u m j))
  let XFin : ChannelOmega 1 1 → ℝ := fun ω ↦ g (fun j ↦ ω (uFin j))
  have hindep : iIndepFun X P :=
    iIndepFun_of_support (fun (idx : InfChannelIndex) (ω : InfChannelOmega) ↦ ω idx)
      (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun idx ↦ complexGaussianLaw (v.infCoordVariance idx)))
      measurable_pi_apply (fun m ↦ Set.range (u m)) hu_disj (fun m x ↦ g (fun j ↦ x (u m j)))
      (fun _ ↦ hg.comp (by fun_prop)) (fun m x₁ x₂ hx ↦ by congr 1 with j; exact hx _ ⟨j, rfl⟩)
  have hmap_inf : ∀ m : ℕ, P.map (fun ω (j : Fin k) ↦ ω (u m j)) =
      Measure.pi (fun j : Fin k ↦ complexGaussianLaw (v.coordVariance (uFin j))) := fun m ↦ by
    dsimp only [P]
    rw [infChannelMeasure_def, Measure.map_infinitePi_infinitePi_of_inj (hu_inj m),
      Measure.infinitePi_eq_pi]
    congr 1 with j; rw [hu_var m j]
  have hmap_fin : (channelMeasure 1 1 v).map (fun ω (j : Fin k) ↦ ω (uFin j)) =
      Measure.pi (fun j : Fin k ↦ complexGaussianLaw (v.coordVariance (uFin j))) := by
    rw [channelMeasure_def, ← Measure.infinitePi_eq_pi,
      Measure.map_infinitePi_infinitePi_of_inj huFin_inj, Measure.infinitePi_eq_pi]
  have hident0 : IdentDistrib XFin (X 0) (channelMeasure 1 1 v) P := by
    refine ⟨(hg.comp (by fun_prop)).aemeasurable, (hg.comp (by fun_prop)).aemeasurable, ?_⟩
    change (channelMeasure 1 1 v).map (g ∘ fun ω (j : Fin k) ↦ ω (uFin j)) =
      P.map (g ∘ fun ω (j : Fin k) ↦ ω (u 0 j))
    rw [← Measure.map_map hg (by fun_prop), ← Measure.map_map hg (by fun_prop),
      hmap_fin, hmap_inf 0]
  have hident : ∀ m : ℕ, IdentDistrib (X m) (X 0) P P := fun m ↦ by
    refine ⟨(hg.comp (by fun_prop)).aemeasurable, (hg.comp (by fun_prop)).aemeasurable, ?_⟩
    change P.map (g ∘ fun ω (j : Fin k) ↦ ω (u m j)) =
      P.map (g ∘ fun ω (j : Fin k) ↦ ω (u 0 j))
    rw [← Measure.map_map hg (by fun_prop), ← Measure.map_map hg (by fun_prop),
      hmap_inf m, hmap_inf 0]
  have hVar0 : Var[X 0; P] = σSqVal := by rw [← hident0.variance_eq, hVar]
  have hY' : HasLaw Y (gaussianReal 0 Var[X 0; P].toNNReal) P' := by simpa [hVar0] using hY
  simpa only [X, XFin, P, ← hident0.integral_eq, hMean] using
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub hY'
      (hident0.memLp_iff.mp hLp) hindep hident

private lemma tendstoInDistribution_rayleighCLT (v : ChannelVariances) (c : ℝ)
    (idxU idxV : ℕ → InfChannelIndex) (idxUFin idxVFin : ChannelIndex 1 1)
    (hUV : ∀ m, idxU m ≠ idxV m) (hUVFin : idxUFin ≠ idxVFin)
    (hDisj : Pairwise fun m₁ m₂ ↦
      Disjoint ({idxU m₁, idxV m₁} : Set InfChannelIndex) {idxU m₂, idxV m₂})
    (hVarU : ∀ m, v.infCoordVariance (idxU m) = v.coordVariance idxUFin)
    (hVarV : ∀ m, v.infCoordVariance (idxV m) = v.coordVariance idxVFin)
    {μVal σSqVal : ℝ}
    (hMean : ∫ ω : ChannelOmega 1 1, c * (‖ω idxUFin‖ * ‖ω idxVFin‖)
      ∂channelMeasure 1 1 v = μVal)
    (hVar : variance (fun ω : ChannelOmega 1 1 ↦ c * (‖ω idxUFin‖ * ‖ω idxVFin‖))
      (channelMeasure 1 1 v) = σSqVal)
    (hLp : MemLp (fun ω : ChannelOmega 1 1 ↦ c * (‖ω idxUFin‖ * ‖ω idxVFin‖)) 2
      (channelMeasure 1 1 v))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 σSqVal.toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt n)⁻¹ * (c * ∑ m ∈ Finset.range n, ‖ω (idxU m)‖ * ‖ω (idxV m)‖ - n * μVal))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  let u : ℕ → Fin 2 → InfChannelIndex := fun m ↦ ![idxU m, idxV m]
  let uFin : Fin 2 → ChannelIndex 1 1 := ![idxUFin, idxVFin]
  let g : (Fin 2 → ℂ) → ℝ := fun z ↦ c * (‖z 0‖ * ‖z 1‖)
  have hclt := tendstoInDistribution_infBlockCLT v u uFin
    (fun m i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u, (hUV m).symm])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [uFin, hUVFin.symm])
    (fun m₁ m₂ hm ↦ by
      dsimp only; rw [Set.disjoint_left]; rintro x ⟨i, rfl⟩ ⟨j, hij⟩
      have hm1 : u m₁ i ∈ ({idxU m₁, idxV m₁} : Set InfChannelIndex) := by
        fin_cases i <;> simp [u]
      have hm2 : u m₁ i ∈ ({idxU m₂, idxV m₂} : Set InfChannelIndex) := by
        rw [← hij]; fin_cases j <;> simp [u]
      exact Set.disjoint_left.mp (hDisj hm) hm1 hm2)
    (fun m j ↦ by fin_cases j <;> simp [u, uFin, hVarU, hVarV])
    g (by fun_prop) (by simpa [g, uFin] using hMean) (by simpa [g, uFin] using hVar)
    (by simpa [g, uFin] using hLp) hY
  have hseq :
      (fun (n : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt n)⁻¹ * (c * ∑ m ∈ Finset.range n, ‖ω (idxU m)‖ * ‖ω (idxV m)‖ - n * μVal)) =
      fun (n : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt n)⁻¹ * (∑ m ∈ Finset.range n, g (fun j ↦ ω (u m j)) - n * μVal) := by
    ext n ω; simp [g, u, Finset.mul_sum]
  rwa [hseq]

private lemma tendstoInDistribution_cascadeCLT (v : ChannelVariances) (c : ℂ) (proj : ℂ →L[ℝ] ℝ)
    (idxU idxP idxV : ℕ → InfChannelIndex) (idxUFin idxPFin idxVFin : ChannelIndex 1 1)
    (hUP : ∀ n, idxU n ≠ idxP n) (hUV : ∀ n, idxU n ≠ idxV n) (hPV : ∀ n, idxP n ≠ idxV n)
    (hUPFin : idxUFin ≠ idxPFin) (hUVFin : idxUFin ≠ idxVFin) (hPVFin : idxPFin ≠ idxVFin)
    (hDisj : Pairwise fun n₁ n₂ ↦
      Disjoint ({idxU n₁, idxP n₁, idxV n₁} : Set InfChannelIndex)
        {idxU n₂, idxP n₂, idxV n₂})
    (hVarU : ∀ n, v.infCoordVariance (idxU n) = v.coordVariance idxUFin)
    (hVarP : ∀ n, v.infCoordVariance (idxP n) = v.coordVariance idxPFin)
    (hVarV : ∀ n, v.infCoordVariance (idxV n) = v.coordVariance idxVFin)
    {σSqVal : ℝ}
    (hMean : ∫ ω : ChannelOmega 1 1,
      proj (c * (ω idxUFin * (coherentPhase (ω idxPFin * ω idxVFin) * ω idxVFin)))
      ∂channelMeasure 1 1 v = 0)
    (hVar : variance (fun ω : ChannelOmega 1 1 ↦
      proj (c * (ω idxUFin * (coherentPhase (ω idxPFin * ω idxVFin) * ω idxVFin))))
      (channelMeasure 1 1 v) = σSqVal)
    (hLp : MemLp (fun ω : ChannelOmega 1 1 ↦
      proj (c * (ω idxUFin * (coherentPhase (ω idxPFin * ω idxVFin) * ω idxVFin))))
      2 (channelMeasure 1 1 v))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 σSqVal.toNNReal) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * proj (c * ∑ n ∈ Finset.range N,
          ω (idxU n) * coherentPhase (ω (idxP n) * ω (idxV n)) * ω (idxV n)))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  let u : ℕ → Fin 3 → InfChannelIndex := fun n ↦ ![idxU n, idxP n, idxV n]
  let uFin : Fin 3 → ChannelIndex 1 1 := ![idxUFin, idxPFin, idxVFin]
  let g : (Fin 3 → ℂ) → ℝ := fun z ↦ proj (c * (z 0 * (coherentPhase (z 1 * z 2) * z 2)))
  have hclt := tendstoInDistribution_infBlockCLT v u uFin
    (fun n i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [u, (hUP n).symm, (hUV n).symm, (hPV n).symm])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [uFin, hUPFin.symm, hUVFin.symm, hPVFin.symm])
    (fun n₁ n₂ hn ↦ by
      dsimp only; rw [Set.disjoint_left]; rintro x ⟨i, rfl⟩ ⟨j, hij⟩
      have hm1 : u n₁ i ∈ ({idxU n₁, idxP n₁, idxV n₁} : Set InfChannelIndex) := by
        fin_cases i <;> simp [u]
      have hm2 : u n₁ i ∈ ({idxU n₂, idxP n₂, idxV n₂} : Set InfChannelIndex) := by
        rw [← hij]; fin_cases j <;> simp [u]
      exact Set.disjoint_left.mp (hDisj hn) hm1 hm2)
    (fun n j ↦ by fin_cases j <;> simp [u, uFin, hVarU, hVarP, hVarV])
    g (by fun_prop) (by simpa [g, uFin] using hMean) (by simpa [g, uFin] using hVar)
    (by simpa [g, uFin] using hLp) hY
  have hseq :
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * proj (c * ∑ n ∈ Finset.range N,
          ω (idxU n) * coherentPhase (ω (idxP n) * ω (idxV n)) * ω (idxV n))) =
      fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * (∑ n ∈ Finset.range N, g (fun j ↦ ω (u n j)) - N * (0 : ℝ)) := by
    ext N ω; rw [Finset.mul_sum, map_sum, mul_zero, sub_zero]
    congr 2; ext n; simp [g, u, mul_assoc]
  rwa [hseq]

private lemma directionalMarginal_complexGaussianLaw {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) (w : ℂ) :
    (complexGaussianLaw sigmaSq).directionalMarginal w =
      gaussianReal 0 (‖w‖ ^ 2 * sigmaSq / 2).toNNReal := by
  refine Measure.ext_of_charFun (funext fun s ↦ ?_)
  rw [charFun_directionalMarginal, MeasureTheory.charFun_eq_charFunDual_toDualMap,
    ← InnerProductSpace.toDual_apply_eq_toDualMap_apply,
    charFunDual_complexGaussianLaw hσ (s • w), ProbabilityTheory.charFun_gaussianReal,
    Real.coe_toNNReal _ (by positivity)]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1; push_cast; ring

private lemma hasLaw_innerSL_of_hasLaw_complexGaussianLaw {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Y : Ω' → ℂ} {sigmaSq : ℝ}
    (hY : HasLaw Y (complexGaussianLaw sigmaSq) P') (hσ : 0 ≤ sigmaSq) (w : ℂ) :
    HasLaw (fun ω' ↦ (innerSL ℝ w) (Y ω'))
      (gaussianReal 0 (‖w‖ ^ 2 * sigmaSq / 2).toNNReal) P' := by
  have _ := hY.isProbabilityMeasure
  refine ⟨(innerSL ℝ w).continuous.measurable.aemeasurable.comp_aemeasurable hY.aemeasurable, ?_⟩
  have hcomp : (fun ω' ↦ (innerSL ℝ w) (Y ω')) = (fun z : ℂ ↦ ⟪z, w⟫) ∘ Y := by
    ext ω'; change ⟪w, Y ω'⟫ = ⟪Y ω', w⟫; exact real_inner_comm (Y ω') w
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable, hY.map_eq,
    ← Measure.directionalMarginal_def]
  exact directionalMarginal_complexGaussianLaw hσ w

private lemma variance_innerSL_of_re_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℂ} (hS : MemLp S 2 P) {V : ℝ}
    (hVarRe : variance (fun ω ↦ (S ω).re) P = V / 2)
    (hVarIm : variance (fun ω ↦ (S ω).im) P = V / 2)
    (hCov : cov[fun ω ↦ (S ω).re, fun ω ↦ (S ω).im; P] = 0) (w : ℂ) :
    variance (fun ω ↦ (innerSL ℝ w) (S ω)) P = ‖w‖ ^ 2 * V / 2 := by
  have hRe : MemLp (fun ω ↦ (S ω).re) 2 P := hS.continuousLinearMap_comp Complex.reCLM
  have hIm : MemLp (fun ω ↦ (S ω).im) 2 P := hS.continuousLinearMap_comp Complex.imCLM
  have hsplit : (fun ω ↦ (innerSL ℝ w) (S ω)) =
      (fun ω ↦ w.re * (S ω).re) + (fun ω ↦ w.im * (S ω).im) := by
    ext ω; change ⟪w, S ω⟫ = _; rw [Complex.inner]; simp; ring
  rw [hsplit, ProbabilityTheory.variance_add (hRe.const_mul w.re) (hIm.const_mul w.im),
    ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
    hVarRe, hVarIm, hCov, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma tendstoInDistribution_of_forall_innerSL {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℕ → Ω → ℂ} {Z : Ω' → ℂ} {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (hX : ∀ n, Measurable (X n)) (hZ : AEMeasurable Z μ')
    (h : ∀ w : ℂ, TendstoInDistribution (fun n ω ↦ (innerSL ℝ w) (X n ω)) Filter.atTop
      (fun ω' ↦ (innerSL ℝ w) (Z ω')) μ μ') :
    TendstoInDistribution X Filter.atTop Z μ μ' := by
  refine ⟨fun n ↦ (hX n).aemeasurable, hZ, ?_⟩
  let pn : ℕ → ProbabilityMeasure ℂ := fun n ↦ ⟨(μ n).map (X n), inferInstance⟩
  let p0 : ProbabilityMeasure ℂ := ⟨μ'.map Z, inferInstance⟩
  change Filter.Tendsto pn Filter.atTop (nhds p0)
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto]
  intro w
  have htn : (fun n ↦ (pn n).directionalMarginal w) =
      fun n ↦ (⟨(μ n).map (fun ω ↦ (innerSL ℝ w) (X n ω)), inferInstance⟩ :
        ProbabilityMeasure ℝ) := by
    funext n; refine ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_directionalMarginal, Measure.directionalMarginal_def]
    change Measure.map (fun x : ℂ ↦ ⟪x, w⟫) ((μ n).map (X n)) =
      (μ n).map (fun ω ↦ (innerSL ℝ w) (X n ω))
    rw [Measure.map_map (by fun_prop) (hX n)]
    congr 1 with ω; change ⟪X n ω, w⟫ = ⟪w, X n ω⟫; exact real_inner_comm w (X n ω)
  have ht0 : p0.directionalMarginal w =
      (⟨μ'.map (fun ω' ↦ (innerSL ℝ w) (Z ω')), inferInstance⟩ : ProbabilityMeasure ℝ) := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_directionalMarginal, Measure.directionalMarginal_def]
    change Measure.map (fun x : ℂ ↦ ⟪x, w⟫) (μ'.map Z) =
      μ'.map (fun ω' ↦ (innerSL ℝ w) (Z ω'))
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ]
    congr 1 with ω'; change ⟪Z ω', w⟫ = ⟪w, Z ω'⟫; exact real_inner_comm w (Z ω')
  rw [htn, ht0]
  exact (h w).tendsto

/-! ### Lemma 1: Mean, Variance, and CLT Convergence of `A` -/

private lemma rvA_data (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    (∀ p : ℝ≥0∞, p ≠ ⊤ →
      MemLp (fun ω ↦ rvA alpha (toChannelRealization ω)) p (channelMeasure M N v)) ∧
    (∫ ω, rvA alpha (toChannelRealization ω) ∂channelMeasure M N v =
      Real.sqrt alpha * M * Real.pi * Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqHBS / 4) ∧
    (0 ≤ alpha →
      variance (fun ω ↦ rvA alpha (toChannelRealization ω)) (channelMeasure M N v) =
        alpha * M * v.sigmaSqH1 * v.sigmaSqHBS * (1 - Real.pi ^ 2 / 16)) := by
  have h := rayleighPair_moments (M := M) (N := N) (K := M) v (Real.sqrt alpha)
    v.sigmaSqH1 v.sigmaSqHBS v.hH1 v.hHBS
    ChannelIndex.h1 ChannelIndex.hBS (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (pairwise_disjoint_pair (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ ↦ by simp))
  simp only [rvA_def, toChannelRealization_h1, toChannelRealization_hBS]
  exact ⟨h.1, h.2.1, fun halpha ↦ by rw [h.2.2, Real.sq_sqrt halpha]⟩

/-- Finite `L^p` moments (`p ≠ ∞`) for `rvA alpha (toChannelRealization ω)`. -/
theorem memLp_rvA (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ rvA alpha (toChannelRealization ω)) p (channelMeasure M N v) :=
  (rvA_data M N v alpha).1 p hp

/-- Exact mean of `A` under `channelMeasure M N v`. -/
theorem integral_rvA (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    ∫ ω, rvA alpha (toChannelRealization ω) ∂channelMeasure M N v =
      Real.sqrt alpha * M * Real.pi * Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqHBS / 4 :=
  (rvA_data M N v alpha).2.1

/-- Exact variance of `A` under `channelMeasure M N v` (`0 ≤ alpha`). -/
theorem variance_rvA (M N : ℕ) (v : ChannelVariances) {alpha : ℝ} (halpha : 0 ≤ alpha) :
    variance (fun ω ↦ rvA alpha (toChannelRealization ω)) (channelMeasure M N v) =
      alpha * M * v.sigmaSqH1 * v.sigmaSqHBS * (1 - Real.pi ^ 2 / 16) :=
  (rvA_data M N v alpha).2.2 halpha

/-- Central Limit Theorem convergence for `A` as the active-RIS size `M → ∞`. -/
theorem tendstoInDistribution_rvA (v : ChannelVariances) (N : ℕ)
    {alpha : ℝ} (halpha : 0 ≤ alpha)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0
        (alpha * v.sigmaSqH1 * v.sigmaSqHBS * (1 - Real.pi ^ 2 / 16)).toNNReal) P') :
    TendstoInDistribution
      (fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ *
          (rvA alpha (toChannelRealizationInf M N ω) -
            Real.sqrt alpha * M * Real.pi * Real.sqrt v.sigmaSqH1 *
              Real.sqrt v.sigmaSqHBS / 4))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  have h1_eq : (fun ω : ChannelOmega 1 1 ↦ Real.sqrt alpha * (‖ω (.h1 0)‖ * ‖ω (.hBS 0)‖)) =
      fun ω ↦ rvA alpha (toChannelRealization ω) := by ext ω; simp [rvA_def]
  have hseq :
      (fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ *
          (rvA alpha (toChannelRealizationInf M N ω) -
            Real.sqrt alpha * M * Real.pi * Real.sqrt v.sigmaSqH1 *
              Real.sqrt v.sigmaSqHBS / 4)) =
      fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ *
          (Real.sqrt alpha * ∑ m ∈ Finset.range M, ‖ω (.h1 m)‖ * ‖ω (.hBS m)‖ -
            M * (Real.sqrt alpha * Real.pi * Real.sqrt v.sigmaSqH1 *
              Real.sqrt v.sigmaSqHBS / 4)) := by
    ext M ω
    simp only [rvA_def, toChannelRealizationInf]
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ ‖ω (InfChannelIndex.h1 m)‖ * ‖ω (InfChannelIndex.hBS m)‖)]
    ring
  rw [hseq]
  exact tendstoInDistribution_rayleighCLT v (Real.sqrt alpha)
    InfChannelIndex.h1 InfChannelIndex.hBS (.h1 0) (.hBS 0) (fun _ ↦ by simp) (by simp)
    (pairwise_disjoint_pair (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ ↦ by simp))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by rw [h1_eq, integral_rvA 1 1 v alpha]; simp)
    (by rw [h1_eq, variance_rvA 1 1 v halpha]; simp)
    (h1_eq ▸ memLp_rvA 1 1 v alpha 2 (by simp)) hY

/-! ### Lemma 2: Mean, Variance, Covariance, and CLT Convergence of `B` -/

private lemma rvB_data (M N : ℕ) (v : ChannelVariances) :
    (∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp (fun ω ↦ rvB (toChannelRealization ω)) p (channelMeasure M N v)) ∧
      (∫ ω, rvB (toChannelRealization ω) ∂channelMeasure M N v = 0) ∧
      (∫ ω, ‖rvB (toChannelRealization ω)‖ ^ 2 ∂channelMeasure M N v =
        N * v.sigmaSqG1 * v.sigmaSqGBS) ∧
      (variance (fun ω ↦ (rvB (toChannelRealization ω)).re) (channelMeasure M N v) =
        N * v.sigmaSqG1 * v.sigmaSqGBS / 2) ∧
      (variance (fun ω ↦ (rvB (toChannelRealization ω)).im) (channelMeasure M N v) =
        N * v.sigmaSqG1 * v.sigmaSqGBS / 2) ∧
      (cov[fun ω ↦ (rvB (toChannelRealization ω)).re,
        fun ω ↦ (rvB (toChannelRealization ω)).im; channelMeasure M N v] = 0) := by
  have h := cascadeTriple_moments (M := M) (N := N) (K := N) v (1 : ℂ)
    v.sigmaSqG1 v.sigmaSqG2 v.sigmaSqGBS
    v.hG1 v.hG2 v.hGBS ChannelIndex.g1 ChannelIndex.g2 ChannelIndex.gBS
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (pairwise_disjoint_triple (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp))
  have hS : ∀ ω : ChannelOmega M N,
      (∑ n : Fin N,
        (1 : ℂ) * (ω (.g1 n) * (coherentPhase (ω (.g2 n) * ω (.gBS n)) * ω (.gBS n)))) =
      rvB (toChannelRealization ω) := fun ω ↦ by
    rw [rvB_def, passiveCascadeSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [coherentPassiveBeta_def, mul_assoc]
  dsimp only at h
  simp_rw [hS] at h
  simpa only [norm_one, one_pow, one_mul] using h

/-- Finite `L^p` moments (`p ≠ ∞`) for `rvB (toChannelRealization ω)`. -/
theorem memLp_rvB (M N : ℕ) (v : ChannelVariances) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ rvB (toChannelRealization ω)) p (channelMeasure M N v) :=
  (rvB_data M N v).1 p hp

/-- Exact complex mean `0` of `B` under `channelMeasure M N v`. -/
theorem integral_rvB (M N : ℕ) (v : ChannelVariances) :
    ∫ ω, rvB (toChannelRealization ω) ∂channelMeasure M N v = 0 :=
  (rvB_data M N v).2.1

/-- Exact second modulus moment `N * v.sigmaSqG1 * v.sigmaSqGBS` of `B`. -/
theorem integral_norm_sq_rvB (M N : ℕ) (v : ChannelVariances) :
    ∫ ω, ‖rvB (toChannelRealization ω)‖ ^ 2 ∂channelMeasure M N v =
      N * v.sigmaSqG1 * v.sigmaSqGBS :=
  (rvB_data M N v).2.2.1

/-- Exact variance `N * v.sigmaSqG1 * v.sigmaSqGBS / 2` of `(rvB ...).re`. -/
theorem variance_re_rvB (M N : ℕ) (v : ChannelVariances) :
    variance (fun ω ↦ (rvB (toChannelRealization ω)).re) (channelMeasure M N v) =
      N * v.sigmaSqG1 * v.sigmaSqGBS / 2 :=
  (rvB_data M N v).2.2.2.1

/-- Exact variance `N * v.sigmaSqG1 * v.sigmaSqGBS / 2` of `(rvB ...).im`. -/
theorem variance_im_rvB (M N : ℕ) (v : ChannelVariances) :
    variance (fun ω ↦ (rvB (toChannelRealization ω)).im) (channelMeasure M N v) =
      N * v.sigmaSqG1 * v.sigmaSqGBS / 2 :=
  (rvB_data M N v).2.2.2.2.1

/-- Zero covariance between `(rvB ...).re` and `(rvB ...).im`. -/
theorem covariance_re_im_rvB (M N : ℕ) (v : ChannelVariances) :
    cov[fun ω ↦ (rvB (toChannelRealization ω)).re,
      fun ω ↦ (rvB (toChannelRealization ω)).im; channelMeasure M N v] = 0 :=
  (rvB_data M N v).2.2.2.2.2

private lemma tendstoInDistribution_rvB_clm (v : ChannelVariances) (M : ℕ) (proj : ℂ →L[ℝ] ℝ)
    {s : ℝ}
    (hVar1 : variance (fun ω : ChannelOmega 1 1 ↦ proj (rvB (toChannelRealization ω)))
      (channelMeasure 1 1 v) = s)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 s.toNNReal) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * proj (rvB (toChannelRealizationInf M N ω)))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  have h1_eq : (fun ω : ChannelOmega 1 1 ↦
      proj ((1 : ℂ) * (ω (.g1 0) * (coherentPhase (ω (.g2 0) * ω (.gBS 0)) * ω (.gBS 0))))) =
      fun ω ↦ proj (rvB (toChannelRealization ω)) := by
    ext ω; simp [rvB_def, passiveCascadeSum_def, coherentPassiveBeta_def, mul_assoc]
  have hMean1 : ∫ ω : ChannelOmega 1 1, proj (rvB (toChannelRealization ω))
      ∂channelMeasure 1 1 v = 0 := by
    rw [proj.integral_comp_comm ((memLp_rvB 1 1 v 1 (by simp)).integrable le_rfl),
      integral_rvB, map_zero]
  have hseq :
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * proj (rvB (toChannelRealizationInf M N ω))) =
      fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * proj ((1 : ℂ) * ∑ n ∈ Finset.range N,
          ω (.g1 n) * coherentPhase (ω (.g2 n) * ω (.gBS n)) * ω (.gBS n)) := by
    ext N ω
    simp only [rvB_def, passiveCascadeSum_def, coherentPassiveBeta_def, toChannelRealizationInf,
      one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
      ω (InfChannelIndex.g1 n) * coherentPhase (ω (InfChannelIndex.g2 n) *
        ω (InfChannelIndex.gBS n)) * ω (InfChannelIndex.gBS n))]
  rw [hseq]
  exact tendstoInDistribution_cascadeCLT v 1 proj
    InfChannelIndex.g1 InfChannelIndex.g2 InfChannelIndex.gBS (.g1 0) (.g2 0) (.gBS 0)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp) (by simp) (by simp)
    (pairwise_disjoint_triple (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (h1_eq ▸ hMean1) (h1_eq ▸ hVar1)
    (h1_eq ▸ (memLp_rvB 1 1 v 2 (by simp)).continuousLinearMap_comp proj) hY

/-- Central Limit Theorem convergence for `Re(B)` as `N → ∞`. -/
theorem tendstoInDistribution_re_rvB (v : ChannelVariances) (M : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (v.sigmaSqG1 * v.sigmaSqGBS / 2).toNNReal) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * (rvB (toChannelRealizationInf M N ω)).re)
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' :=
  tendstoInDistribution_rvB_clm v M Complex.reCLM (by simpa using variance_re_rvB 1 1 v) hY

/-- Central Limit Theorem convergence for `Im(B)` as `N → ∞`. -/
theorem tendstoInDistribution_im_rvB (v : ChannelVariances) (M : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (v.sigmaSqG1 * v.sigmaSqGBS / 2).toNNReal) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * (rvB (toChannelRealizationInf M N ω)).im)
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' :=
  tendstoInDistribution_rvB_clm v M Complex.imCLM (by simpa using variance_im_rvB 1 1 v) hY

/-- Full `ℂ`-valued Central Limit Theorem convergence for `B` to `CN(0, σ_{g_1}^2 σ_{g_{BS}}^2)`
as the passive-RIS size `N → ∞`. -/
theorem tendstoInDistribution_rvB (v : ChannelVariances) (M : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℂ} (hY : HasLaw Y (complexGaussianLaw (v.sigmaSqG1 * v.sigmaSqGBS)) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        ((Real.sqrt N)⁻¹ : ℂ) * rvB (toChannelRealizationInf M N ω))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  have hmeas : ∀ N : ℕ, Measurable (fun ω : InfChannelOmega ↦
      ((Real.sqrt N)⁻¹ : ℂ) * rvB (toChannelRealizationInf M N ω)) := fun N ↦ by
    simp only [rvB_def, passiveCascadeSum_def, coherentPassiveBeta_def, toChannelRealizationInf]
    fun_prop
  refine tendstoInDistribution_of_forall_innerSL hmeas hY.aemeasurable fun w ↦ ?_
  have hscale : (fun (N : ℕ) (ω : InfChannelOmega) ↦
      (innerSL ℝ w) (((Real.sqrt N)⁻¹ : ℂ) * rvB (toChannelRealizationInf M N ω))) =
      fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ * (innerSL ℝ w) (rvB (toChannelRealizationInf M N ω)) := by
    ext N ω; rw [← Complex.ofReal_inv, ← Complex.real_smul, map_smul, smul_eq_mul]
  rw [hscale]
  have hVar1 : variance (fun ω : ChannelOmega 1 1 ↦
      (innerSL ℝ w) (rvB (toChannelRealization ω))) (channelMeasure 1 1 v) =
      ‖w‖ ^ 2 * (v.sigmaSqG1 * v.sigmaSqGBS) / 2 :=
    variance_innerSL_of_re_im (memLp_rvB 1 1 v 2 (by simp))
      (by simpa using variance_re_rvB 1 1 v) (by simpa using variance_im_rvB 1 1 v)
      (covariance_re_im_rvB 1 1 v) w
  have hYw : HasLaw (fun ω' ↦ (innerSL ℝ w) (Y ω'))
      (gaussianReal 0 (‖w‖ ^ 2 * (v.sigmaSqG1 * v.sigmaSqGBS) / 2).toNNReal) P' :=
    hasLaw_innerSL_of_hasLaw_complexGaussianLaw hY (mul_nonneg v.hG1 v.hGBS) w
  exact tendstoInDistribution_rvB_clm v M (innerSL ℝ w) hVar1 hYw

/-! ### Lemma 3: Laws, Moments, Variances, Chi-Squared CF, and CLT Limits of `C`, `D`, `E`, `F` -/

private lemma rvC_data (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    (∀ p : ℝ≥0∞, p ≠ ⊤ →
      MemLp (fun ω ↦ rvC alpha (toChannelRealization ω)) p (channelMeasure M N v)) ∧
      (∫ ω, rvC alpha (toChannelRealization ω) ∂channelMeasure M N v = 0) ∧
      (0 ≤ alpha →
        ∫ ω, ‖rvC alpha (toChannelRealization ω)‖ ^ 2 ∂channelMeasure M N v =
          alpha * M * v.sigmaSqH2 * v.sigmaSqHBS) ∧
      (0 ≤ alpha →
        variance (fun ω ↦ (rvC alpha (toChannelRealization ω)).re) (channelMeasure M N v) =
          alpha * M * v.sigmaSqH2 * v.sigmaSqHBS / 2) ∧
      (0 ≤ alpha →
        variance (fun ω ↦ (rvC alpha (toChannelRealization ω)).im) (channelMeasure M N v) =
          alpha * M * v.sigmaSqH2 * v.sigmaSqHBS / 2) ∧
      (cov[fun ω ↦ (rvC alpha (toChannelRealization ω)).re,
        fun ω ↦ (rvC alpha (toChannelRealization ω)).im; channelMeasure M N v] = 0) := by
  have h := cascadeTriple_moments (M := M) (N := N) (K := M) v (Real.sqrt alpha : ℂ)
    v.sigmaSqH2 v.sigmaSqH1 v.sigmaSqHBS
    v.hH2 v.hH1 v.hHBS ChannelIndex.h2 ChannelIndex.h1 ChannelIndex.hBS
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (pairwise_disjoint_triple (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp))
  have hS : ∀ ω : ChannelOmega M N,
      (∑ m : Fin M, (Real.sqrt alpha : ℂ) *
        (ω (.h2 m) * (coherentPhase (ω (.h1 m) * ω (.hBS m)) * ω (.hBS m)))) =
      rvC alpha (toChannelRealization ω) := fun ω ↦ by
    rw [rvC_def, activeCascadeSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; simp [coherentActiveTheta_def, mul_assoc]
  dsimp only at h
  simp_rw [hS] at h
  have hnorm : ∀ halpha : 0 ≤ alpha, ‖(Real.sqrt alpha : ℂ)‖ ^ 2 = alpha := fun halpha ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg alpha),
      Real.sq_sqrt halpha]
  exact ⟨h.1, h.2.1,
    fun hα ↦ h.2.2.1.trans (by rw [hnorm hα]),
    fun hα ↦ h.2.2.2.1.trans (by rw [hnorm hα]),
    fun hα ↦ h.2.2.2.2.1.trans (by rw [hnorm hα]),
    h.2.2.2.2.2⟩

/-- Finite `L^p` moments (`p ≠ ∞`) for `rvC alpha (toChannelRealization ω)`. -/
theorem memLp_rvC (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ rvC alpha (toChannelRealization ω)) p (channelMeasure M N v) :=
  (rvC_data M N v alpha).1 p hp

/-- Exact complex mean `0` of `C` under `channelMeasure M N v`. -/
theorem integral_rvC (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    ∫ ω, rvC alpha (toChannelRealization ω) ∂channelMeasure M N v = 0 :=
  (rvC_data M N v alpha).2.1

/-- Exact second modulus moment `alpha * M * v.sigmaSqH2 * v.sigmaSqHBS` of `C` (`0 ≤ alpha`). -/
theorem integral_norm_sq_rvC (M N : ℕ) (v : ChannelVariances) {alpha : ℝ} (halpha : 0 ≤ alpha) :
    ∫ ω, ‖rvC alpha (toChannelRealization ω)‖ ^ 2 ∂channelMeasure M N v =
      alpha * M * v.sigmaSqH2 * v.sigmaSqHBS :=
  (rvC_data M N v alpha).2.2.1 halpha

/-- Exact variance `alpha * M * v.sigmaSqH2 * v.sigmaSqHBS / 2` of `(rvC ...).re`. -/
theorem variance_re_rvC (M N : ℕ) (v : ChannelVariances) {alpha : ℝ} (halpha : 0 ≤ alpha) :
    variance (fun ω ↦ (rvC alpha (toChannelRealization ω)).re) (channelMeasure M N v) =
      alpha * M * v.sigmaSqH2 * v.sigmaSqHBS / 2 :=
  (rvC_data M N v alpha).2.2.2.1 halpha

/-- Exact variance `alpha * M * v.sigmaSqH2 * v.sigmaSqHBS / 2` of `(rvC ...).im`. -/
theorem variance_im_rvC (M N : ℕ) (v : ChannelVariances) {alpha : ℝ} (halpha : 0 ≤ alpha) :
    variance (fun ω ↦ (rvC alpha (toChannelRealization ω)).im) (channelMeasure M N v) =
      alpha * M * v.sigmaSqH2 * v.sigmaSqHBS / 2 :=
  (rvC_data M N v alpha).2.2.2.2.1 halpha

/-- Zero covariance between `(rvC ...).re` and `(rvC ...).im`. -/
theorem covariance_re_im_rvC (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    cov[fun ω ↦ (rvC alpha (toChannelRealization ω)).re,
      fun ω ↦ (rvC alpha (toChannelRealization ω)).im; channelMeasure M N v] = 0 :=
  (rvC_data M N v alpha).2.2.2.2.2

private lemma tendstoInDistribution_rvC_clm (v : ChannelVariances) (N : ℕ)
    (alpha : ℝ) (proj : ℂ →L[ℝ] ℝ) {s : ℝ}
    (hVar1 : variance (fun ω : ChannelOmega 1 1 ↦ proj (rvC alpha (toChannelRealization ω)))
      (channelMeasure 1 1 v) = s)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 s.toNNReal) P') :
    TendstoInDistribution
      (fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ * proj (rvC alpha (toChannelRealizationInf M N ω)))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  have h1_eq : (fun ω : ChannelOmega 1 1 ↦
      proj ((Real.sqrt alpha : ℂ) *
        (ω (.h2 0) * (coherentPhase (ω (.h1 0) * ω (.hBS 0)) * ω (.hBS 0))))) =
      fun ω ↦ proj (rvC alpha (toChannelRealization ω)) := by
    ext ω; simp [rvC_def, activeCascadeSum_def, coherentActiveTheta_def, mul_assoc]
  have hMean1 : ∫ ω : ChannelOmega 1 1, proj (rvC alpha (toChannelRealization ω))
      ∂channelMeasure 1 1 v = 0 := by
    rw [proj.integral_comp_comm ((memLp_rvC 1 1 v alpha 1 (by simp)).integrable le_rfl),
      integral_rvC, map_zero]
  have hseq :
      (fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ * proj (rvC alpha (toChannelRealizationInf M N ω))) =
      fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ * proj ((Real.sqrt alpha : ℂ) * ∑ m ∈ Finset.range M,
          ω (.h2 m) * coherentPhase (ω (.h1 m) * ω (.hBS m)) * ω (.hBS m)) := by
    ext M ω
    simp only [rvC_def, activeCascadeSum_def, coherentActiveTheta_def, toChannelRealizationInf]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      ω (InfChannelIndex.h2 m) * coherentPhase (ω (InfChannelIndex.h1 m) *
        ω (InfChannelIndex.hBS m)) * ω (InfChannelIndex.hBS m))]
  rw [hseq]
  exact tendstoInDistribution_cascadeCLT v (Real.sqrt alpha : ℂ) proj
    InfChannelIndex.h2 InfChannelIndex.h1 InfChannelIndex.hBS (.h2 0) (.h1 0) (.hBS 0)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp) (by simp) (by simp)
    (pairwise_disjoint_triple (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (h1_eq ▸ hMean1) (h1_eq ▸ hVar1)
    (h1_eq ▸ (memLp_rvC 1 1 v alpha 2 (by simp)).continuousLinearMap_comp proj) hY

/-- Central Limit Theorem convergence for `Re(C)` as `M → ∞`. -/
theorem tendstoInDistribution_re_rvC (v : ChannelVariances) (N : ℕ)
    {alpha : ℝ} (halpha : 0 ≤ alpha)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0 (alpha * v.sigmaSqH2 * v.sigmaSqHBS / 2).toNNReal) P') :
    TendstoInDistribution
      (fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ * (rvC alpha (toChannelRealizationInf M N ω)).re)
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' :=
  tendstoInDistribution_rvC_clm v N alpha Complex.reCLM
    (by simpa using variance_re_rvC 1 1 v halpha) hY

/-- Central Limit Theorem convergence for `Im(C)` as `M → ∞`. -/
theorem tendstoInDistribution_im_rvC (v : ChannelVariances) (N : ℕ)
    {alpha : ℝ} (halpha : 0 ≤ alpha)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0 (alpha * v.sigmaSqH2 * v.sigmaSqHBS / 2).toNNReal) P') :
    TendstoInDistribution
      (fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ * (rvC alpha (toChannelRealizationInf M N ω)).im)
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' :=
  tendstoInDistribution_rvC_clm v N alpha Complex.imCLM
    (by simpa using variance_im_rvC 1 1 v halpha) hY

/-- Full `ℂ`-valued Central Limit Theorem convergence for `C` to
`CN(0, α σ_{h_2}^2 σ_{h_{BS}}^2)` as the active-RIS size `M → ∞` (`0 ≤ alpha`). -/
theorem tendstoInDistribution_rvC (v : ChannelVariances) (N : ℕ)
    {alpha : ℝ} (halpha : 0 ≤ alpha)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℂ}
    (hY : HasLaw Y (complexGaussianLaw (alpha * v.sigmaSqH2 * v.sigmaSqHBS)) P') :
    TendstoInDistribution
      (fun (M : ℕ) (ω : InfChannelOmega) ↦
        ((Real.sqrt M)⁻¹ : ℂ) * rvC alpha (toChannelRealizationInf M N ω))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  have hmeas : ∀ M : ℕ, Measurable (fun ω : InfChannelOmega ↦
      ((Real.sqrt M)⁻¹ : ℂ) * rvC alpha (toChannelRealizationInf M N ω)) := fun M ↦ by
    simp only [rvC_def, activeCascadeSum_def, coherentActiveTheta_def, toChannelRealizationInf]
    fun_prop
  refine tendstoInDistribution_of_forall_innerSL hmeas hY.aemeasurable fun w ↦ ?_
  have hscale : (fun (M : ℕ) (ω : InfChannelOmega) ↦
      (innerSL ℝ w) (((Real.sqrt M)⁻¹ : ℂ) * rvC alpha (toChannelRealizationInf M N ω))) =
      fun (M : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt M)⁻¹ * (innerSL ℝ w) (rvC alpha (toChannelRealizationInf M N ω)) := by
    ext M ω; rw [← Complex.ofReal_inv, ← Complex.real_smul, map_smul, smul_eq_mul]
  rw [hscale]
  have hVar1 : variance (fun ω : ChannelOmega 1 1 ↦
      (innerSL ℝ w) (rvC alpha (toChannelRealization ω))) (channelMeasure 1 1 v) =
      ‖w‖ ^ 2 * (alpha * v.sigmaSqH2 * v.sigmaSqHBS) / 2 :=
    variance_innerSL_of_re_im (memLp_rvC 1 1 v alpha 2 (by simp))
      (by simpa using variance_re_rvC 1 1 v halpha)
      (by simpa using variance_im_rvC 1 1 v halpha)
      (covariance_re_im_rvC 1 1 v alpha) w
  have hYw : HasLaw (fun ω' ↦ (innerSL ℝ w) (Y ω'))
      (gaussianReal 0 (‖w‖ ^ 2 * (alpha * v.sigmaSqH2 * v.sigmaSqHBS) / 2).toNNReal) P' :=
    hasLaw_innerSL_of_hasLaw_complexGaussianLaw hY
      (mul_nonneg (mul_nonneg halpha v.hH2) v.hHBS) w
  exact tendstoInDistribution_rvC_clm v N alpha (innerSL ℝ w) hVar1 hYw

private lemma rvD_data (M N : ℕ) (v : ChannelVariances) :
    (∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp (fun ω ↦ rvD (toChannelRealization ω)) p (channelMeasure M N v)) ∧
    (∫ ω, rvD (toChannelRealization ω) ∂channelMeasure M N v =
      N * Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4) ∧
    (variance (fun ω ↦ rvD (toChannelRealization ω)) (channelMeasure M N v) =
      N * v.sigmaSqG2 * v.sigmaSqGBS * (1 - Real.pi ^ 2 / 16)) := by
  have h := rayleighPair_moments (M := M) (N := N) (K := N) v 1
    v.sigmaSqG2 v.sigmaSqGBS v.hG2 v.hGBS
    ChannelIndex.g2 ChannelIndex.gBS (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (pairwise_disjoint_pair (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ ↦ by simp))
  simpa only [rvD_def, toChannelRealization_g2, toChannelRealization_gBS, one_mul, one_pow] using h

/-- Finite `L^p` moments (`p ≠ ∞`) for `rvD (toChannelRealization ω)`. -/
theorem memLp_rvD (M N : ℕ) (v : ChannelVariances) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ rvD (toChannelRealization ω)) p (channelMeasure M N v) :=
  (rvD_data M N v).1 p hp

/-- Exact mean `N * Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4` of `D`. -/
theorem integral_rvD (M N : ℕ) (v : ChannelVariances) :
    ∫ ω, rvD (toChannelRealization ω) ∂channelMeasure M N v =
      N * Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4 :=
  (rvD_data M N v).2.1

/-- Exact variance `N * v.sigmaSqG2 * v.sigmaSqGBS * (1 - Real.pi ^ 2 / 16)` of `D`. -/
theorem variance_rvD (M N : ℕ) (v : ChannelVariances) :
    variance (fun ω ↦ rvD (toChannelRealization ω)) (channelMeasure M N v) =
      N * v.sigmaSqG2 * v.sigmaSqGBS * (1 - Real.pi ^ 2 / 16) :=
  (rvD_data M N v).2.2

/-- Central Limit Theorem convergence for `D` as the passive-RIS size `N → ∞`. -/
theorem tendstoInDistribution_rvD (v : ChannelVariances) (M : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0
        (v.sigmaSqG2 * v.sigmaSqGBS * (1 - Real.pi ^ 2 / 16)).toNNReal) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ *
          (rvD (toChannelRealizationInf M N ω) -
            N * Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4))
      Filter.atTop Y (fun _ ↦ infChannelMeasure v) P' := by
  have h1_eq : (fun ω : ChannelOmega 1 1 ↦ (1 : ℝ) * (‖ω (.g2 0)‖ * ‖ω (.gBS 0)‖)) =
      fun ω ↦ rvD (toChannelRealization ω) := by ext ω; simp [rvD_def]
  have hseq :
      (fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ *
          (rvD (toChannelRealizationInf M N ω) -
            N * Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4)) =
      fun (N : ℕ) (ω : InfChannelOmega) ↦
        (Real.sqrt N)⁻¹ *
          ((1 : ℝ) * ∑ n ∈ Finset.range N, ‖ω (.g2 n)‖ * ‖ω (.gBS n)‖ -
            N * (Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4)) := by
    ext N ω
    simp only [rvD_def, toChannelRealizationInf, one_mul]
    rw [Fin.sum_univ_eq_sum_range
      (fun n ↦ ‖ω (InfChannelIndex.g2 n)‖ * ‖ω (InfChannelIndex.gBS n)‖)]
    ring
  rw [hseq]
  exact tendstoInDistribution_rayleighCLT v 1
    InfChannelIndex.g2 InfChannelIndex.gBS (.g2 0) (.gBS 0) (fun _ ↦ by simp) (by simp)
    (pairwise_disjoint_pair (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
      (fun _ _ ↦ by simp))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by rw [h1_eq, integral_rvD 1 1 v]; simp)
    (by rw [h1_eq, variance_rvD 1 1 v]; simp)
    (h1_eq ▸ memLp_rvD 1 1 v 2 (by simp)) hY

/-- Exact circularly symmetric complex Gaussian law `CN(0, v.sigmaSqHBS)` of `E_m`. -/
theorem hasLaw_rvE (M N : ℕ) (v : ChannelVariances) (m : Fin M) :
    HasLaw (fun ω ↦ rvE (toChannelRealization ω) m)
      (complexGaussianLaw v.sigmaSqHBS) (channelMeasure M N v) := by
  simpa only [rvE_def, coherentActiveTheta_def, toChannelRealization_h1,
    toChannelRealization_hBS, coherentPhase_def, ChannelVariances.coordVariance_hBS] using
    hasLaw_phaseCancel_mul_right (hasLaw_coord_channelMeasure M N v (.h1 m)) v.hH1
      (hasLaw_coord_channelMeasure M N v (.hBS m)) v.hHBS
      (indepFun_coord_channelMeasure M N v (by simp))

/-- Mutual independence of `(rvE (toChannelRealization ω) m)` across `m : Fin M`. -/
theorem iIndepFun_rvE (M N : ℕ) (v : ChannelVariances) :
    iIndepFun (fun (m : Fin M) (ω : ChannelOmega M N) ↦ rvE (toChannelRealization ω) m)
      (channelMeasure M N v) := by
  have h := iIndepFun_of_support (γ := fun _ : Fin M ↦ ℂ)
    (fun (idx : ChannelIndex M N) (ω : ChannelOmega M N) ↦ ω idx)
    (iIndepFun_channelMeasure M N v) measurable_pi_apply
    (fun m : Fin M ↦ ({ChannelIndex.h1 (N := N) m, ChannelIndex.hBS m} : Set (ChannelIndex M N)))
    (pairwise_disjoint_pair
      (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ nomatch h))
    (fun (m : Fin M) (x : ChannelIndex M N → ℂ) ↦
      coherentPhase (x (.h1 m) * x (.hBS m)) * x (.hBS m))
    (fun _ ↦ by fun_prop)
    (fun m x₁ x₂ hx ↦ by
      rw [hx (.h1 m) (Set.mem_insert _ _),
        hx (.hBS m) (Set.mem_insert_of_mem _ (Set.mem_singleton _))])
  simpa only [rvE_def, coherentActiveTheta_def, toChannelRealization_h1,
    toChannelRealization_hBS] using h

/-- Zero mean of `E_m` under `channelMeasure M N v`. -/
theorem integral_rvE (M N : ℕ) (v : ChannelVariances) (m : Fin M) :
    ∫ ω, rvE (toChannelRealization ω) m ∂channelMeasure M N v = 0 :=
  integral_of_hasLaw_complexGaussianLaw (hasLaw_rvE M N v m)

/-- Second modulus moment `v.sigmaSqHBS` of `E_m` under `channelMeasure M N v`. -/
theorem integral_norm_sq_rvE (M N : ℕ) (v : ChannelVariances) (m : Fin M) :
    ∫ ω, ‖rvE (toChannelRealization ω) m‖ ^ 2 ∂channelMeasure M N v = v.sigmaSqHBS :=
  integral_norm_sq_of_hasLaw_complexGaussianLaw (hasLaw_rvE M N v m) v.hHBS

/-- Mean `M * v.sigmaSqHBS` of `∑ m : Fin M, ‖E_m‖ ^ 2`. -/
theorem integral_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances) :
    ∫ ω, ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2 ∂channelMeasure M N v =
      M * v.sigmaSqHBS := by
  rw [integral_finsetSum _ fun m _ ↦
    (memLp_norm_of_hasLaw_complexGaussianLaw (hasLaw_rvE M N v m) 2 (by simp)).integrable_sq]
  simp only [integral_norm_sq_rvE, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]


/-- Finite `L^p` moments (`p ≠ ∞`) of `∑ m : Fin M, ‖rvE ... m‖ ^ 2`. -/
theorem memLp_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω : ChannelOmega M N ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2) p
      (channelMeasure M N v) := by
  have hpt : (fun ω : ChannelOmega M N ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2) =
      ∑ m : Fin M, fun ω : ChannelOmega M N ↦ ‖ω (.hBS m)‖ ^ 2 := by
    ext ω; simp
  rw [hpt]
  exact memLp_finsetSum' Finset.univ fun m _ ↦
    memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.hBS m) q hq).norm) 2 p hp

private lemma iIndepFun_bool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Bool → Ω → ℝ}
    (hInd : IndepFun (X true) (X false) P) : iIndepFun X P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hS : S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = {true, false} := by
    clear hsets; revert S; decide
  rcases hS with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · have ht : MeasurableSet (sets true) := hsets true (by simp)
    have hf : MeasurableSet (sets false) := hsets false (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left]
    rw [Finset.prod_pair (by decide : true ≠ false)]
    exact hInd.measure_inter_preimage_eq_mul (sets true) (sets false) ht hf

/-- Exact central chi-squared characteristic function `(1 - I * t * sigmaSq) ^ (-M)` of
`∑ m : Fin M, ‖E m‖ ^ 2` for an i.i.d. family `E m ~ CN(0, sigmaSq)` (`0 < sigmaSq`). -/
theorem charFun_sum_norm_sq_of_iIndepFun_complexGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ) {sigmaSq : ℝ} (hpos : 0 < sigmaSq)
    {E : Fin M → Ω → ℂ} (hEm : ∀ m, Measurable (E m)) (hindepE : iIndepFun E P)
    (hlawE : ∀ m, HasLaw (E m) (complexGaussianLaw sigmaSq) P) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ m : Fin M, ‖E m ω‖ ^ 2)) t =
      (1 - Complex.I * (t : ℂ) * (sigmaSq : ℂ)) ^ (-(M : ℂ)) := by
  let Y : Fin M → Bool → Ω → ℝ := fun m b ω ↦ if b then (E m ω).re else (E m ω).im
  let σ : ℝ := Real.sqrt (sigmaSq / 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσSq : σ ^ 2 = sigmaSq / 2 := Real.sq_sqrt (by positivity)
  have hY_meas : ∀ m b, Measurable (Y m b) := fun m b ↦ by
    cases b
    · exact Complex.continuous_im.measurable.comp (hEm m)
    · exact Complex.continuous_re.measurable.comp (hEm m)
  have hindep : iIndepFun (fun (p : (_ : Fin M) × Bool) ω ↦ Y p.1 p.2 ω) P := by
    refine iIndepFun_uncurry hY_meas ?_ fun m ↦ ?_
    · exact hindepE.comp
        (fun (_ : Fin M) (z : ℂ) (b : Bool) ↦ if b then z.re else z.im)
        (fun _ ↦ measurable_pi_iff.mpr fun b ↦ by cases b <;> fun_prop)
    · exact iIndepFun_bool
        (indepFun_re_im_of_hasLaw_complexGaussianLaw (hlawE m) hpos.le)
  have hlaw : ∀ p : (_ : Fin M) × Bool,
      HasLaw (fun ω ↦ Y p.1 p.2 ω) (gaussianReal 0 (σ ^ 2).toNNReal) P := by
    rintro ⟨m, b⟩; rw [hσSq]; cases b
    · exact hasLaw_im_of_hasLaw_complexGaussianLaw (hlawE m) hpos.le
    · exact hasLaw_re_of_hasLaw_complexGaussianLaw (hlawE m) hpos.le
  have hsum : (fun ω ↦ ∑ p : (_ : Fin M) × Bool, Y p.1 p.2 ω ^ 2) =
      fun ω ↦ ∑ m : Fin M, ‖E m ω‖ ^ 2 := by
    ext ω; rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Y]; ring
  have hcf := charFun_sum_sq_gaussianReal (μ := fun _ : (_ : Fin M) × Bool ↦ (0 : ℝ))
    hσ hindep hlaw t
  rw [hsum] at hcf; rw [hcf]
  have hcard : (((Fintype.card ((_ : Fin M) × Bool) : ℕ) : ℂ) / 2) = (M : ℂ) := by
    simp only [Fintype.card_sigma, Fintype.card_bool, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hbase : (1 - 2 * Complex.I * (t : ℂ) * (σ ^ 2 : ℂ)) =
      (1 - Complex.I * (t : ℂ) * (sigmaSq : ℂ)) := by
    have hσSqC : (σ : ℂ) ^ 2 = ((sigmaSq / 2 : ℝ) : ℂ) := by exact_mod_cast hσSq
    rw [hσSqC]; push_cast; ring
  rw [neg_div, hcard, hbase]; simp

/-- Exact central chi-squared characteristic function of `∑ m : Fin M, ‖rvE ... m‖ ^ 2` on
`channelMeasure M N v` (`0 < v.sigmaSqHBS`). -/
theorem charFun_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances)
    (hHBS : 0 < v.sigmaSqHBS) (t : ℝ) :
    charFun
        ((channelMeasure M N v).map
          (fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2)) t =
      (1 - Complex.I * (t : ℂ) * (v.sigmaSqHBS : ℂ)) ^ (-(M : ℂ)) :=
  charFun_sum_norm_sq_of_iIndepFun_complexGaussianLaw M hHBS measurable_rvE_omega
    (iIndepFun_rvE M N v) (hasLaw_rvE M N v) t

/-- Circularly symmetric complex Gaussian law `CN(0, v.W0)` of `F = w0`. -/
theorem hasLaw_rvF (M N : ℕ) (v : ChannelVariances) :
    HasLaw (fun ω ↦ rvF (toChannelRealization ω))
      (complexGaussianLaw v.W0) (channelMeasure M N v) :=
  hasLaw_coord_channelMeasure M N v .w0

/-- Zero mean of `F = w0` under `channelMeasure M N v`. -/
theorem integral_rvF (M N : ℕ) (v : ChannelVariances) :
    ∫ ω, rvF (toChannelRealization ω) ∂channelMeasure M N v = 0 :=
  integral_of_hasLaw_complexGaussianLaw (hasLaw_rvF M N v)

/-- Second modulus moment `v.W0` of `F = w0`. -/
theorem integral_norm_sq_rvF (M N : ℕ) (v : ChannelVariances) :
    ∫ ω, ‖rvF (toChannelRealization ω)‖ ^ 2 ∂channelMeasure M N v = v.W0 :=
  integral_norm_sq_of_hasLaw_complexGaussianLaw (hasLaw_rvF M N v) v.hW0

/-- Variance `v.W0 / 2` of `Re(F)`. -/
theorem variance_re_rvF (M N : ℕ) (v : ChannelVariances) :
    variance (fun ω ↦ (rvF (toChannelRealization ω)).re) (channelMeasure M N v) = v.W0 / 2 :=
  variance_re_of_hasLaw_complexGaussianLaw (hasLaw_rvF M N v) v.hW0

/-- Variance `v.W0 / 2` of `Im(F)`. -/
theorem variance_im_rvF (M N : ℕ) (v : ChannelVariances) :
    variance (fun ω ↦ (rvF (toChannelRealization ω)).im) (channelMeasure M N v) = v.W0 / 2 :=
  variance_im_of_hasLaw_complexGaussianLaw (hasLaw_rvF M N v) v.hW0


end

end

end Papers.arxiv_2208_03582
