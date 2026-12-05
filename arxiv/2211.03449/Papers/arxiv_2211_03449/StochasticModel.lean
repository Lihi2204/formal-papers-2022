module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ali Bereyhi, Saba
   Asaad, Ralf R. Mueller, "How to Coordinate Edge Devices for Over-the-Air Federated
   Learning?", arXiv:2211.03449 (v1), https://arxiv.org/abs/2211.03449. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2211_03449.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic OTA-FL Signal Model and Aggregation MSE Identity

Stochastic signal model and mean-squared error (MSE) derivation for over-the-air federated
learning (OTA-FL) over a fading Gaussian multiple-access channel.

## Main declarations

* `Papers.«arxiv-2211.03449».txSignal`, `Papers.«arxiv-2211.03449».rxSignal`,
  `Papers.«arxiv-2211.03449».desiredAgg`, `Papers.«arxiv-2211.03449».estAgg`: transmitted device
  signals `x_ℓ = b_ℓ s_ℓ`, received signal `y = ∑ ℓ, x_ℓ • h_ℓ + n`, desired global model
  `θ = ∑ ℓ, φ_ℓ s_ℓ`, and linear estimate `θ̂ = mᵀ y`.
* `Papers.«arxiv-2211.03449».integral_norm_sq_txSignal`: average transmit power
  `𝔼[|x_ℓ|²] = |b_ℓ|²` for unit-variance local model parameters.
* `Papers.«arxiv-2211.03449».integral_noise_coord_mul_conj`,
  `Papers.«arxiv-2211.03449».integral_norm_sq_bilinearPair_noise`,
  `Papers.«arxiv-2211.03449».integral_norm_sq_noise`: second-moment and quadratic-form identities
  for proper complex Gaussian noise `n ~ 𝒞𝒩(0, σ² I_N)`.
* `Papers.«arxiv-2211.03449».integral_norm_sq_estAgg_sub_desiredAgg_eq_aggrError`,
  `Papers.«arxiv-2211.03449».integral_norm_sq_estAgg_sub_desiredAgg_eq_matrix_norm_sq`,
  `Papers.«arxiv-2211.03449».integral_norm_sq_estAgg_sub_desiredAgg_of_indepFun`: derivation of
  the aggregation MSE `ε(m, {b_ℓ}) = 𝔼[|θ̂ - θ|²]` under uncorrelated second-moment assumptions
  and from pairwise independence of `(s, n)`.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v1`),
Section I-C (Notation) and Section II-A & II-B (`eq:155`, `eq:159`, `eq:FL_Strategy`,
`eq:hat_theta`, `eq:Aggr_Err1`, `eq:Aggr_error`).
-/

public section

namespace Papers.arxiv_2211_03449

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

section SignalModel

variable {Ω : Type*} {N L : ℕ}

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  rfl

/-- Transmitted signal `x_ℓ(ω) = b_ℓ * s_ℓ(ω)` of edge device `ℓ`. -/
def txSignal (b : Fin L → ℂ) (s : Fin L → Ω → ℂ) (ℓ : Fin L) (ω : Ω) : ℂ :=
  b ℓ * s ℓ ω

lemma txSignal_def (b : Fin L → ℂ) (s : Fin L → Ω → ℂ) :
    txSignal b s = fun ℓ ω ↦ b ℓ * s ℓ ω := by
  rfl

@[simp]
lemma txSignal_apply (b : Fin L → ℂ) (s : Fin L → Ω → ℂ) (ℓ : Fin L) (ω : Ω) :
    txSignal b s ℓ ω = b ℓ * s ℓ ω := by
  rfl

/-- Received vector `y(ω) = ∑ ℓ, (b_ℓ s_ℓ(ω)) • h_ℓ + n(ω)` at the parameter server. -/
def rxSignal (h : Fin L → EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) (s : Fin L → Ω → ℂ)
    (n : Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) : EuclideanSpace ℂ (Fin N) :=
  ∑ ℓ : Fin L, txSignal b s ℓ ω • h ℓ + n ω

lemma rxSignal_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ)
    (s : Fin L → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) :
    rxSignal h b s n = fun ω ↦ ∑ ℓ : Fin L, txSignal b s ℓ ω • h ℓ + n ω := by
  rfl

@[simp]
lemma rxSignal_apply (h : Fin L → EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ)
    (s : Fin L → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    rxSignal h b s n ω = ∑ ℓ : Fin L, txSignal b s ℓ ω • h ℓ + n ω := by
  rfl

/-- Desired global aggregation `θ(ω) = ∑ ℓ, φ_ℓ * s_ℓ(ω)`. -/
def desiredAgg (phi : Fin L → ℂ) (s : Fin L → Ω → ℂ) (ω : Ω) : ℂ :=
  ∑ ℓ : Fin L, phi ℓ * s ℓ ω

lemma desiredAgg_def (phi : Fin L → ℂ) (s : Fin L → Ω → ℂ) :
    desiredAgg phi s = fun ω ↦ ∑ ℓ : Fin L, phi ℓ * s ℓ ω := by
  rfl

@[simp]
lemma desiredAgg_apply (phi : Fin L → ℂ) (s : Fin L → Ω → ℂ) (ω : Ω) :
    desiredAgg phi s ω = ∑ ℓ : Fin L, phi ℓ * s ℓ ω := by
  rfl

/-- Linear over-the-air estimate `θ̂(ω) = mᵀ y(ω)`. -/
def estAgg (m : EuclideanSpace ℂ (Fin N)) (h : Fin L → EuclideanSpace ℂ (Fin N))
    (b : Fin L → ℂ) (s : Fin L → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) : ℂ :=
  bilinearPair m (rxSignal h b s n ω)

lemma estAgg_def (m : EuclideanSpace ℂ (Fin N)) (h : Fin L → EuclideanSpace ℂ (Fin N))
    (b : Fin L → ℂ) (s : Fin L → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) :
    estAgg m h b s n = fun ω ↦ bilinearPair m (rxSignal h b s n ω) := by
  rfl

@[simp]
lemma estAgg_apply (m : EuclideanSpace ℂ (Fin N)) (h : Fin L → EuclideanSpace ℂ (Fin N))
    (b : Fin L → ℂ) (s : Fin L → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    estAgg m h b s n ω = bilinearPair m (rxSignal h b s n ω) := by
  rfl

lemma estAgg_eq_sum_add_noise (m : EuclideanSpace ℂ (Fin N))
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) (s : Fin L → Ω → ℂ)
    (n : Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    estAgg m h b s n ω =
      ∑ ℓ : Fin L, (bilinearPair m (h ℓ) * b ℓ) * s ℓ ω + bilinearPair m (n ω) := by
  rw [estAgg_apply, rxSignal_apply, bilinearPair_add_right, bilinearPair_sum_right]
  refine congrArg (· + bilinearPair m (n ω)) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [txSignal_apply, bilinearPair_smul_right]
  ring

lemma estAgg_sub_desiredAgg (m : EuclideanSpace ℂ (Fin N))
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) (b : Fin L → ℂ)
    (s : Fin L → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    estAgg m h b s n ω - desiredAgg phi s ω =
      ∑ ℓ : Fin L, (bilinearPair m (h ℓ) * b ℓ - phi ℓ) * s ℓ ω + bilinearPair m (n ω) := by
  rw [estAgg_eq_sum_add_noise, desiredAgg_apply]
  have hsub :
      ∑ ℓ : Fin L, (bilinearPair m (h ℓ) * b ℓ) * s ℓ ω - ∑ ℓ : Fin L, phi ℓ * s ℓ ω =
        ∑ ℓ : Fin L, (bilinearPair m (h ℓ) * b ℓ - phi ℓ) * s ℓ ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [add_sub_right_comm, hsub]

end SignalModel

section TransmitPower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℕ}

/-- Average transmit power `𝔼[|x_ℓ|²] = |b_ℓ|²` for a unit-variance local model `s_ℓ`. -/
theorem integral_norm_sq_txSignal {b : Fin L → ℂ} {s : Fin L → Ω → ℂ} {ℓ : Fin L}
    (hs_var : ∫ ω, ‖s ℓ ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖txSignal b s ℓ ω‖ ^ 2 ∂μ = ‖b ℓ‖ ^ 2 := by
  simp_rw [txSignal_apply, norm_mul, mul_pow, integral_const_mul, hs_var, mul_one]

end TransmitPower

section NoiseMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}

private lemma posSemidef_smul_one_complex {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  have hσC : (0 : ℂ) ≤ (σSq : ℂ) := by
    rw [RCLike.nonneg_iff]
    exact ⟨by simpa using hσ, rfl⟩
  exact Matrix.PosSemidef.one.smul hσC

private lemma memLp_noise_coord {n : Ω → EuclideanSpace ℂ (Fin N)} {σSq : ℝ}
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) (i : Fin N) :
    MemLp (fun ω ↦ n ω i) 2 μ := by
  have hgauss : MemLp (fun z : Fin N → ℂ ↦ z i) 2
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ i 2 (by simp)
  exact hn.memLp_comp hgauss

private lemma integrable_noise_coord_mul_conj {n : Ω → EuclideanSpace ℂ (Fin N)} {σSq : ℝ}
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) (i j : Fin N) :
    Integrable (fun ω ↦ n ω i * star (n ω j)) μ :=
  (memLp_noise_coord hn i).integrable_mul (memLp_noise_coord hn j).star

/-- Covariance of proper complex Gaussian noise `n ~ 𝒞𝒩(0, σ² I_N)`:
`𝔼[n_i n_j*] = σ² δ_{ij}`. -/
theorem integral_noise_coord_mul_conj {n : Ω → EuclideanSpace ℂ (Fin N)} {σSq : ℝ}
    (hσ : 0 ≤ σSq)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) (i j : Fin N) :
    ∫ ω, n ω i * star (n ω j) ∂μ = if i = j then (σSq : ℂ) else 0 := by
  let f : (Fin N → ℂ) → ℂ := fun z ↦ z i * star (z j)
  have hf_meas : AEStronglyMeasurable f
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) :=
    (Continuous.mul (continuous_apply i)
      (continuous_star.comp (continuous_apply j))).aestronglyMeasurable
  have hcomp : (fun ω ↦ n ω i * star (n ω j)) =
      f ∘ fun ω ↦ WithLp.ofLp (n ω) := by
    rfl
  rw [hcomp, hn.integral_comp hf_meas]
  have hmom := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin N → ℂ) (posSemidef_smul_one_complex (N := N) hσ) i j
  simpa [f, Matrix.smul_apply, Matrix.one_apply] using hmom

/-- Noise energy after linear combining: `𝔼[|mᵀ n|²] = σ² ‖m‖²`. -/
theorem integral_norm_sq_bilinearPair_noise {n : Ω → EuclideanSpace ℂ (Fin N)} {σSq : ℝ}
    (hσ : 0 ≤ σSq)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ)
    (m : EuclideanSpace ℂ (Fin N)) :
    ∫ ω, ‖bilinearPair m (n ω)‖ ^ 2 ∂μ = σSq * ‖m‖ ^ 2 := by
  have hint (i j : Fin N) : Integrable (fun ω ↦ (m i * star (m j)) * (n ω i * star (n ω j))) μ :=
    (integrable_noise_coord_mul_conj hn i j).const_mul (m i * star (m j))
  have hexpand : ∀ ω, ((‖bilinearPair m (n ω)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N, (m i * star (m j)) * (n ω i * star (n ω j)) := by
    intro ω
    rw [ofReal_norm_sq_eq_mul_star, bilinearPair_def]
    calc
      (∑ i : Fin N, m i * n ω i) * star (∑ j : Fin N, m j * n ω j)
        = ∑ i : Fin N, (m i * n ω i) * ∑ j : Fin N, star (m j) * star (n ω j) := by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [star_mul, mul_comm]
      _ = ∑ i : Fin N, ∑ j : Fin N, (m i * star (m j)) * (n ω i * star (n ω j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hC : ∫ ω, ((‖bilinearPair m (n ω)‖ ^ 2 : ℝ) : ℂ) ∂μ = ((σSq * ‖m‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    calc
      ∑ i : Fin N, ∫ ω, ∑ j : Fin N, (m i * star (m j)) * (n ω i * star (n ω j)) ∂μ
        = ∑ i : Fin N, ∑ j : Fin N,
            (m i * star (m j)) * ∫ ω, n ω i * star (n ω j) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ hint i j]
          refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∑ i : Fin N, (m i * star (m i)) * (σSq : ℂ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · rw [integral_noise_coord_mul_conj hσ hn i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · intro j _ hji
            rw [integral_noise_coord_mul_conj hσ hn i j,
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, mul_zero]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
      _ = (σSq : ℂ) * ∑ i : Fin N, ((‖m i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← ofReal_norm_sq_eq_mul_star, mul_comm]
      _ = ((σSq * ‖m‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [integral_complex_ofReal] at hC
  exact Complex.ofReal_injective hC

/-- Total expected squared norm of proper complex Gaussian noise: `𝔼[‖n‖²] = N σ²`. -/
theorem integral_norm_sq_noise {n : Ω → EuclideanSpace ℂ (Fin N)} {σSq : ℝ}
    (hσ : 0 ≤ σSq)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    ∫ ω, ‖n ω‖ ^ 2 ∂μ = (N : ℝ) * σSq := by
  have hint (i : Fin N) : Integrable (fun ω ↦ ‖n ω i‖ ^ 2) μ := by
    have hm := memLp_noise_coord hn i
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have heq : (fun ω ↦ ‖n ω‖ ^ 2) = fun ω ↦ ∑ i : Fin N, ‖n ω i‖ ^ 2 := by
    funext ω
    exact EuclideanSpace.norm_sq_eq (n ω)
  rw [heq, integral_finsetSum _ fun i _ ↦ hint i]
  have hcoord : ∀ i : Fin N, ∫ ω, ‖n ω i‖ ^ 2 ∂μ = σSq := by
    intro i
    have hC : ∫ ω, ((‖n ω i‖ ^ 2 : ℝ) : ℂ) ∂μ = (σSq : ℂ) := by
      have hmul := integral_noise_coord_mul_conj hσ hn i i
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hmul
      rw [← hmul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      exact ofReal_norm_sq_eq_mul_star (n ω i)
    rw [integral_complex_ofReal] at hC
    exact Complex.ofReal_injective hC
  simp [hcoord]

end NoiseMoments

section AggregationMSE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N L : ℕ}

private lemma integrable_linear_noise_prod {s : Fin L → Ω → ℂ}
    {n : Ω → EuclideanSpace ℂ (Fin N)} {σSq : ℝ}
    (hs_mem : ∀ ℓ, MemLp (s ℓ) 2 μ)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ)
    (c : Fin L → ℂ) (m : EuclideanSpace ℂ (Fin N)) (ℓ : Fin L) (i : Fin N) :
    Integrable (fun ω ↦ (c ℓ * star (m i)) * (s ℓ ω * star (n ω i))) μ :=
  ((hs_mem ℓ).integrable_mul (memLp_noise_coord hn i).star).const_mul _

private lemma memLp_bilinearPair_noise {n : Ω → EuclideanSpace ℂ (Fin N)} {σSq : ℝ}
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ)
    (m : EuclideanSpace ℂ (Fin N)) :
    MemLp (fun ω ↦ bilinearPair m (n ω)) 2 μ := by
  classical
  have hsum : (fun ω ↦ bilinearPair m (n ω)) =
      fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)), m i * n ω i := by
    funext ω
    exact bilinearPair_def m (n ω)
  rw [hsum]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((memLp_noise_coord hn i).const_smul (m i)).add ih

/-- MSE aggregation identity (`eq:Aggr_Err1`): for unit-variance, pairwise uncorrelated
local models `s_ℓ` uncorrelated with proper complex Gaussian noise `n ~ 𝒞𝒩(0, σ² I_N)`,
`𝔼[|θ̂ - θ|²] = aggrError h phi σSq m b`. -/
theorem integral_norm_sq_estAgg_sub_desiredAgg_eq_aggrError
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) {s : Fin L → Ω → ℂ}
    {n : Ω → EuclideanSpace ℂ (Fin N)}
    (hs_mem : ∀ ℓ, MemLp (s ℓ) 2 μ)
    (hs_var : ∀ ℓ, ∫ ω, ‖s ℓ ω‖ ^ 2 ∂μ = 1)
    (hs_uncorr : Pairwise fun ℓ₁ ℓ₂ ↦ ∫ ω, s ℓ₁ ω * star (s ℓ₂ ω) ∂μ = 0)
    (hsn_uncorr : ∀ ℓ i, ∫ ω, s ℓ ω * star (n ω i) ∂μ = 0)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    ∫ ω, ‖estAgg m h b s n ω - desiredAgg phi s ω‖ ^ 2 ∂μ =
      aggrError h phi σSq m b := by
  let c : Fin L → ℂ := fun ℓ ↦ bilinearPair m (h ℓ) * b ℓ - phi ℓ
  let t1 : Ω → ℂ := fun ω ↦
    ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L, (c ℓ₁ * star (c ℓ₂)) * (s ℓ₁ ω * star (s ℓ₂ ω))
  let t2 : Ω → ℂ := fun ω ↦
    ∑ ℓ : Fin L, ∑ i : Fin N, (c ℓ * star (m i)) * (s ℓ ω * star (n ω i))
  let t3 : Ω → ℂ := fun ω ↦
    ∑ ℓ : Fin L, ∑ i : Fin N, (star (c ℓ) * m i) * (star (s ℓ ω) * n ω i)
  let t4 : Ω → ℂ := fun ω ↦ ((‖bilinearPair m (n ω)‖ ^ 2 : ℝ) : ℂ)
  have hint1_entry (ℓ₁ ℓ₂ : Fin L) :
      Integrable (fun ω ↦ (c ℓ₁ * star (c ℓ₂)) * (s ℓ₁ ω * star (s ℓ₂ ω))) μ :=
    ((hs_mem ℓ₁).integrable_mul (hs_mem ℓ₂).star).const_mul _
  have hint3_entry (ℓ : Fin L) (i : Fin N) :
      Integrable (fun ω ↦ (star (c ℓ) * m i) * (star (s ℓ ω) * n ω i)) μ :=
    ((hs_mem ℓ).star.integrable_mul (memLp_noise_coord hn i)).const_mul _
  have hint1 : Integrable t1 μ :=
    integrable_finsetSum _ fun ℓ₁ _ ↦ integrable_finsetSum _ fun ℓ₂ _ ↦ hint1_entry ℓ₁ ℓ₂
  have hint2 : Integrable t2 μ :=
    integrable_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_linear_noise_prod hs_mem hn c m ℓ i
  have hint3 : Integrable t3 μ :=
    integrable_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun i _ ↦ hint3_entry ℓ i
  have hint4 : Integrable t4 μ := by
    have hm := memLp_bilinearPair_noise hn m
    exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm).ofReal
  have hdecomp : ∀ ω, ((‖estAgg m h b s n ω - desiredAgg phi s ω‖ ^ 2 : ℝ) : ℂ) =
      t1 ω + t2 ω + t3 ω + t4 ω := by
    intro ω
    dsimp only [t1, t2, t3, t4]
    rw [estAgg_sub_desiredAgg, ofReal_norm_sq_eq_mul_star, ofReal_norm_sq_eq_mul_star]
    let sig : ℂ := ∑ ℓ : Fin L, c ℓ * s ℓ ω
    let noi : ℂ := bilinearPair m (n ω)
    have hsplit : (sig + noi) * star (sig + noi) =
        sig * star sig + sig * star noi + noi * star sig + noi * star noi := by
      rw [star_add]
      ring
    change (sig + noi) * star (sig + noi) = _
    rw [hsplit]
    have h0 : sig * star sig =
        ∑ ℓ₁ : Fin L, ∑ ℓ₂ : Fin L, (c ℓ₁ * star (c ℓ₂)) * (s ℓ₁ ω * star (s ℓ₂ ω)) := by
      dsimp only [sig]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
      rw [star_mul]
      ring
    have h1 : sig * star noi =
        ∑ ℓ : Fin L, ∑ i : Fin N, (c ℓ * star (m i)) * (s ℓ ω * star (n ω i)) := by
      dsimp only [sig, noi]
      rw [bilinearPair_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_mul]
      ring
    have h2 : noi * star sig =
        ∑ ℓ : Fin L, ∑ i : Fin N, (star (c ℓ) * m i) * (star (s ℓ ω) * n ω i) := by
      dsimp only [sig, noi]
      rw [bilinearPair_def, star_sum, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_mul]
      ring
    rw [h0, h1, h2]
  have hC : ∫ ω, ((‖estAgg m h b s n ω - desiredAgg phi s ω‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ((aggrError h phi σSq m b : ℝ) : ℂ) := by
    simp_rw [hdecomp]
    have hint12 : Integrable (fun ω ↦ t1 ω + t2 ω) μ := hint1.add hint2
    have hint123 : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω) μ := hint12.add hint3
    rw [integral_add hint123 hint4, integral_add hint12 hint3, integral_add hint1 hint2]
    have hT1 : ∫ ω, t1 ω ∂μ = ∑ ℓ : Fin L, ((‖c ℓ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [t1]
      rw [integral_finsetSum _ fun ℓ₁ _ ↦ integrable_finsetSum _ fun ℓ₂ _ ↦ hint1_entry ℓ₁ ℓ₂]
      refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
      rw [integral_finsetSum _ fun ℓ₂ _ ↦ hint1_entry ℓ₁ ℓ₂, Finset.sum_eq_single ℓ₁]
      · rw [integral_const_mul]
        have hsq : ∫ ω, s ℓ₁ ω * star (s ℓ₁ ω) ∂μ = (1 : ℂ) := by
          have hR : ∫ ω, ((‖s ℓ₁ ω‖ ^ 2 : ℝ) : ℂ) ∂μ = (1 : ℂ) := by
            rw [integral_complex_ofReal, hs_var ℓ₁, Complex.ofReal_one]
          rw [← hR]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          exact (ofReal_norm_sq_eq_mul_star (s ℓ₁ ω)).symm
        rw [hsq, mul_one, ← ofReal_norm_sq_eq_mul_star]
      · intro ℓ₂ _ hne
        rw [integral_const_mul, hs_uncorr hne.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ ℓ₁) hi
    have hT2 : ∫ ω, t2 ω ∂μ = 0 := by
      dsimp only [t2]
      rw [integral_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun i _ ↦
        integrable_linear_noise_prod hs_mem hn c m ℓ i]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [integral_finsetSum _ fun i _ ↦ integrable_linear_noise_prod hs_mem hn c m ℓ i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul, hsn_uncorr ℓ i, mul_zero]
    have hT3 : ∫ ω, t3 ω ∂μ = 0 := by
      dsimp only [t3]
      rw [integral_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun i _ ↦ hint3_entry ℓ i]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [integral_finsetSum _ fun i _ ↦ hint3_entry ℓ i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul]
      have hconj : ∫ ω, star (s ℓ ω) * n ω i ∂μ = 0 := by
        have h0 : ∫ ω, star (s ℓ ω * star (n ω i)) ∂μ =
            star (∫ ω, s ℓ ω * star (n ω i) ∂μ) := integral_conj
        rw [hsn_uncorr ℓ i, star_zero] at h0
        simpa only [star_mul, star_star, mul_comm] using h0
      rw [hconj, mul_zero]
    have hT4 : ∫ ω, t4 ω ∂μ = ((σSq * ‖m‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [t4]
      rw [integral_complex_ofReal, integral_norm_sq_bilinearPair_noise hσ hn m]
    rw [hT1, hT2, hT3, hT4, add_zero, add_zero, aggrError_def, Complex.ofReal_add,
      Complex.ofReal_sum]
  rw [integral_complex_ofReal] at hC
  exact Complex.ofReal_injective hC

/-- Matrix-norm MSE aggregation identity (`eq:Aggr_error`). -/
theorem integral_norm_sq_estAgg_sub_desiredAgg_eq_matrix_norm_sq
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) {s : Fin L → Ω → ℂ}
    {n : Ω → EuclideanSpace ℂ (Fin N)}
    (hs_mem : ∀ ℓ, MemLp (s ℓ) 2 μ)
    (hs_var : ∀ ℓ, ∫ ω, ‖s ℓ ω‖ ^ 2 ∂μ = 1)
    (hs_uncorr : Pairwise fun ℓ₁ ℓ₂ ↦ ∫ ω, s ℓ₁ ω * star (s ℓ₂ ω) ∂μ = 0)
    (hsn_uncorr : ∀ ℓ i, ∫ ω, s ℓ ω * star (n ω i) ∂μ = 0)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    ∫ ω, ‖estAgg m h b s n ω - desiredAgg phi s ω‖ ^ 2 ∂μ =
      ‖(WithLp.toLp 2 ((Matrix.diagonal b * (channelMatrix h)ᵀ) *ᵥ WithLp.ofLp m - phi) :
        EuclideanSpace ℂ (Fin L))‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  rw [integral_norm_sq_estAgg_sub_desiredAgg_eq_aggrError h phi hσ m b hs_mem hs_var hs_uncorr
      hsn_uncorr hn,
    aggrError_eq_matrix_norm_sq]

/-- MSE aggregation identity (`eq:Aggr_Err1`) derived from zero-mean, unit-variance, pairwise
independent local models `s_ℓ` independent of proper complex Gaussian noise
`n ~ 𝒞𝒩(0, σ² I_N)`. -/
theorem integral_norm_sq_estAgg_sub_desiredAgg_of_indepFun
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) {s : Fin L → Ω → ℂ}
    {n : Ω → EuclideanSpace ℂ (Fin N)}
    (hs_mem : ∀ ℓ, MemLp (s ℓ) 2 μ)
    (hs_mean : ∀ ℓ, ∫ ω, s ℓ ω ∂μ = 0)
    (hs_var : ∀ ℓ, ∫ ω, ‖s ℓ ω‖ ^ 2 ∂μ = 1)
    (hs_indep : Pairwise fun ℓ₁ ℓ₂ ↦ IndepFun (s ℓ₁) (s ℓ₂) μ)
    (hsn_indep : ∀ ℓ, IndepFun (s ℓ) n μ)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    ∫ ω, ‖estAgg m h b s n ω - desiredAgg phi s ω‖ ^ 2 ∂μ =
      aggrError h phi σSq m b := by
  have hs_uncorr : Pairwise fun ℓ₁ ℓ₂ ↦ ∫ ω, s ℓ₁ ω * star (s ℓ₂ ω) ∂μ = 0 := by
    intro ℓ₁ ℓ₂ hne
    have hind : IndepFun (s ℓ₁) (fun ω ↦ star (s ℓ₂ ω)) μ :=
      (hs_indep hne).comp measurable_id continuous_star.measurable
    rw [hind.integral_fun_mul_eq_mul_integral (hs_mem ℓ₁).aestronglyMeasurable
      (hs_mem ℓ₂).star.aestronglyMeasurable, hs_mean ℓ₁, zero_mul]
  have hsn_uncorr : ∀ ℓ i, ∫ ω, s ℓ ω * star (n ω i) ∂μ = 0 := by
    intro ℓ i
    have hmeas : Measurable (fun x : EuclideanSpace ℂ (Fin N) ↦ star (x i)) :=
      continuous_star.measurable.comp ((PiLp.continuous_apply 2 _ i).measurable)
    have hind : IndepFun (s ℓ) (fun ω ↦ star (n ω i)) μ :=
      (hsn_indep ℓ).comp measurable_id hmeas
    rw [hind.integral_fun_mul_eq_mul_integral (hs_mem ℓ).aestronglyMeasurable
      (memLp_noise_coord hn i).star.aestronglyMeasurable, hs_mean ℓ, zero_mul]
  exact integral_norm_sq_estAgg_sub_desiredAgg_eq_aggrError h phi hσ m b hs_mem hs_var
    hs_uncorr hsn_uncorr hn

/-- Matrix-norm MSE aggregation identity (`eq:Aggr_error`) derived from pairwise
independence of `(s, n)`. -/
theorem integral_norm_sq_estAgg_sub_desiredAgg_eq_matrix_norm_sq_of_indepFun
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) {s : Fin L → Ω → ℂ}
    {n : Ω → EuclideanSpace ℂ (Fin N)}
    (hs_mem : ∀ ℓ, MemLp (s ℓ) 2 μ)
    (hs_mean : ∀ ℓ, ∫ ω, s ℓ ω ∂μ = 0)
    (hs_var : ∀ ℓ, ∫ ω, ‖s ℓ ω‖ ^ 2 ∂μ = 1)
    (hs_indep : Pairwise fun ℓ₁ ℓ₂ ↦ IndepFun (s ℓ₁) (s ℓ₂) μ)
    (hsn_indep : ∀ ℓ, IndepFun (s ℓ) n μ)
    (hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    ∫ ω, ‖estAgg m h b s n ω - desiredAgg phi s ω‖ ^ 2 ∂μ =
      ‖(WithLp.toLp 2 ((Matrix.diagonal b * (channelMatrix h)ᵀ) *ᵥ WithLp.ofLp m - phi) :
        EuclideanSpace ℂ (Fin L))‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  rw [integral_norm_sq_estAgg_sub_desiredAgg_of_indepFun h phi hσ m b hs_mem hs_mean hs_var
      hs_indep hsn_indep hn,
    aggrError_eq_matrix_norm_sq]

end AggregationMSE

end Papers.arxiv_2211_03449
