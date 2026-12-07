module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Lee, Guanding Yu, Huaiyu Dai,
   "Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks",
   arXiv:2208.06963 (v2), https://arxiv.org/abs/2208.06963. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06963.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism
import PaperLib.Probability.Distributions.GaussianSum
import Papers.arxiv_2208_06963.GaussianLDP
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Privacy-Preserving AirComp Signaling and Client-Level Differential Privacy

This module formalizes the AirComp wireless signaling equations and client-level local
differential privacy analysis of Lee, Yu, and Dai, *Privacy-Preserving Decentralized Inference
with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v2`):

1. **Subsequent Iterations (`k ≥ 2`)**: phase shift cancellation via `phaseFactor`, range and
   amplitude alignment of `aircompOptimalGamma`, maximality of the aligned amplitude
   `Real.sqrt (minNeighborPower net v hv)` and optimality of `aircompOptimalGamma`, and unbiased
   recovery of the sum-aggregated neighborhood message in the noiseless component.
2. **First Iteration Gaussian Law**: multivariate Gaussian distribution of the received signal
   under independent standard normal artificial noise vectors and isotropic Gaussian receiver
   noise, with mean `aircompReceivedFirstMean` and covariance matrix
   `aircompNoiseVariance net β v • 1`.
3. **Sensitivity and Client-Level Differential Privacy**: sharp $\ell_2$-sensitivity bound $2 C$
   under `ClientAdjacent` node-feature perturbations, together with the $(\varepsilon_v, \delta)$
   and $(\varepsilon_v^*, \delta)$ approximate indistinguishability guarantees of the AirComp
   first-iteration received signal law.

## Main declarations

- `Papers.arxiv_2208_06963.mul_phaseFactor_eq_norm`: phase-shift cancellation identity
  $z e^{-j \arg z} = |z|$ for $z \in \mathbb{C}$.
- `Papers.arxiv_2208_06963.aircompOptimalGamma_mem_Ioc`,
  `Papers.arxiv_2208_06963.aircompOptimalGamma_align`,
  `Papers.arxiv_2208_06963.aircompOptimalGamma_optimal`,
  `Papers.arxiv_2208_06963.aircompSubsequent_unbiased`: feasibility, amplitude alignment,
  maximality, and unbiased message aggregation for iterations $k \ge 2$.
- `Papers.arxiv_2208_06963.hasLaw_aircompReceivedFirst`: exact multivariate Gaussian law of
  the first-iteration AirComp received vector $\tilde{\bm{R}}_v^{(1)}$.
- `Papers.arxiv_2208_06963.aircompFirstSensitivity_le`,
  `Papers.arxiv_2208_06963.aircompFirstSensitivity_sharp`: upper bound $2 C$ and sharpness of
  the $\ell_2$-sensitivity under `ClientAdjacent` feature assignments.
- `Papers.arxiv_2208_06963.theorem1_aircomp_clientLDP`,
  `Papers.arxiv_2208_06963.theorem1_aircomp_targetBudget`: client-level
  $(\varepsilon_v, \delta)$ and $(\varepsilon_v^*, \delta)$ differential privacy guarantees for
  $\tilde{\bm{R}}_v^{(1)}$.

## Source correspondence

From `main.tex` (`arXiv:2208.06963v2`):

- `Section 4.1.1` (`(4)`, `(5)`, `(6)`):
  `mul_phaseFactor_eq_norm`, `aircompOptimalGamma_mem_Ioc`, `aircompOptimalGamma_align`,
  `aircompOptimalGamma_optimal`, `aircompSubsequent_unbiased`.
- `Section 4.1.2` (`(7)`, `(8)`): `hasLaw_aircompReceivedFirst`.
- `Section 4.1.2`, `Appendix A` (`Theorem 1`): `aircompFirstSensitivity_le`,
  `aircompFirstSensitivity_sharp`, `theorem1_aircomp_clientLDP`,
  `theorem1_aircomp_targetBudget`, `theorem1_aircomp_receivedFirst_clientLDP`,
  `not_theorem1_aircomp_clientLDP_of_gt_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2208_06963

/-! ### 1. Subsequent Iterations (`k ≥ 2`): Phase Cancellation and Optimal Amplitude Alignment -/

/-- Multiplying a complex channel gain $z \in \mathbb{C}$ by its inverse phase factor
$e^{-j \arg z}$ cancels its phase and recovers its real magnitude $\|z\|$. -/
theorem mul_phaseFactor_eq_norm (z : ℂ) :
    z * phaseFactor z = (‖z‖ : ℂ) := by
  rw [phaseFactor_def, neg_mul]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  calc
    z * Complex.exp (-(↑(Complex.arg z) * Complex.I))
      = (↑‖z‖ * Complex.exp (↑(Complex.arg z) * Complex.I)) *
          Complex.exp (-(↑(Complex.arg z) * Complex.I)) := by
            nth_rw 1 [← hpolar]
    _ = ↑‖z‖ * (Complex.exp (↑(Complex.arg z) * Complex.I) *
          Complex.exp (-(↑(Complex.arg z) * Complex.I))) := by ring
    _ = ↑‖z‖ * Complex.exp (↑(Complex.arg z) * Complex.I +
          -(↑(Complex.arg z) * Complex.I)) := by rw [← Complex.exp_add]
    _ = (‖z‖ : ℂ) := by simp

section SubsequentSignaling

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- For every neighbor $u \in N(v)$, the optimal amplitude-aligning power factor
$\gamma_{uv} = \frac{\min_{w \in N(v)} |g_{wv}|^2 P_w}{|g_{uv}|^2 P_u}$ lies in $(0, 1]$. -/
theorem aircompOptimalGamma_mem_Ioc (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {u : V} (hu : u ∈ inNeighborFinset G v) :
    0 < aircompOptimalGamma net v hv u ∧ aircompOptimalGamma net v hv u ≤ 1 := by
  have huv : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
  have hrp : 0 < receivedPower net u v := receivedPower_pos net huv
  have hmin : 0 < minNeighborPower net v hv := minNeighborPower_pos net v hv
  have hle : minNeighborPower net v hv ≤ receivedPower net u v := minNeighborPower_le net hv hu
  rw [aircompOptimalGamma_def]
  exact ⟨div_pos hmin hrp, (div_le_one hrp).mpr hle⟩

/-- Under `aircompOptimalGamma`, every neighbor $u \in N(v)$ achieves the aligned received
amplitude $|g_{uv}| \sqrt{\gamma_{uv} P_u} = \sqrt{\min_{w \in N(v)} |g_{wv}|^2 P_w}$. -/
theorem aircompOptimalGamma_align (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {u : V} (hu : u ∈ inNeighborFinset G v) :
    ‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u) =
      Real.sqrt (minNeighborPower net v hv) := by
  have huv : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
  have hg_pos : 0 < ‖net.g u v‖ := norm_pos_iff.mpr (net.hg u v huv)
  have hP_pos : 0 < net.P u := net.hP u
  have hrp_pos : 0 < receivedPower net u v := receivedPower_pos net huv
  have hsq : (‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u)) ^ 2 =
      minNeighborPower net v hv := by
    have hγ : 0 ≤ aircompOptimalGamma net v hv u * net.P u :=
      mul_nonneg (aircompOptimalGamma_mem_Ioc net v hv hu).1.le hP_pos.le
    rw [mul_pow, Real.sq_sqrt hγ, aircompOptimalGamma_def, receivedPower_def]
    have hne : ‖net.g u v‖ ^ 2 * net.P u ≠ 0 := hrp_pos.ne'
    field_simp [hne]
  have hnonneg : 0 ≤ ‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u) :=
    mul_nonneg hg_pos.le (Real.sqrt_nonneg _)
  rw [← hsq, Real.sqrt_sq hnonneg]

/-- Any feasible amplitude-aligned power factor $\gamma' : V \to \mathbb{R}$ with $\gamma'_u \in
(0, 1]$ and aligned amplitude $A > 0$ satisfies $A \le \sqrt{\min_{w \in N(v)} |g_{wv}|^2 P_w}$
and $\gamma'_u \le \gamma_{uv}$ for all $u \in N(v)$. -/
theorem aircompOptimalGamma_optimal (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {γ' : V → ℝ} {A : ℝ} (hA : 0 < A)
    (hγ' : ∀ u ∈ inNeighborFinset G v,
      0 < γ' u ∧ γ' u ≤ 1 ∧ ‖net.g u v‖ * Real.sqrt (γ' u * net.P u) = A) :
    A ≤ Real.sqrt (minNeighborPower net v hv) ∧
      ∀ u ∈ inNeighborFinset G v, γ' u ≤ aircompOptimalGamma net v hv u := by
  have hA2_le_all : ∀ w ∈ inNeighborFinset G v, A ^ 2 ≤ receivedPower net w v := by
    intro w hw
    obtain ⟨hw0, hw1, halign⟩ := hγ' w hw
    have hP : 0 ≤ net.P w := (net.hP w).le
    have hsq : A ^ 2 = receivedPower net w v * γ' w := by
      rw [← halign, mul_pow, Real.sq_sqrt (mul_nonneg hw0.le hP), receivedPower_def]
      ring
    rw [hsq]
    exact mul_le_of_le_one_right (receivedPower_nonneg net w v) hw1
  have hA2_le_min : A ^ 2 ≤ minNeighborPower net v hv := by
    rw [minNeighborPower_def, Finset.le_inf'_iff]
    exact hA2_le_all
  have hAle : A ≤ Real.sqrt (minNeighborPower net v hv) := by
    rw [← Real.sqrt_sq hA.le]
    exact Real.sqrt_le_sqrt hA2_le_min
  refine ⟨hAle, fun u hu ↦ ?_⟩
  obtain ⟨hu0, _, halign⟩ := hγ' u hu
  have huv : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
  have hrp : 0 < receivedPower net u v := receivedPower_pos net huv
  have hsq : A ^ 2 = receivedPower net u v * γ' u := by
    rw [← halign, mul_pow, Real.sq_sqrt (mul_nonneg hu0.le (net.hP u).le), receivedPower_def]
    ring
  rw [aircompOptimalGamma_def, le_div_iff₀ hrp, mul_comm]
  linarith

/-- Rescaling the noiseless aligned AirComp sum at iteration $k \ge 2$ by
$(\sqrt{\min_{w \in N(v)} |g_{wv}|^2 P_w})^{-1}$ recovers the exact sum-aggregated neighborhood
message $\sum_{u \in N(v)} \mathrm{msg}(u)$. -/
theorem aircompSubsequent_unbiased {dHidden : ℕ} (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (msg : V → EuclideanSpace ℝ (Fin dHidden)) :
    (Real.sqrt (minNeighborPower net v hv))⁻¹ •
      (∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u)) • msg u) =
      ∑ u ∈ inNeighborFinset G v, msg u := by
  have hpos : 0 < Real.sqrt (minNeighborPower net v hv) :=
    Real.sqrt_pos.mpr (minNeighborPower_pos net v hv)
  have hsum :
      (∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u)) • msg u) =
        ∑ u ∈ inNeighborFinset G v, Real.sqrt (minNeighborPower net v hv) • msg u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [aircompOptimalGamma_align net v hv hu]
  rw [hsum, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

end SubsequentSignaling

/-! ### 2. First Iteration Multivariate Gaussian Law and Sensitivity -/

section FirstIterationLDP

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
  {K dNode dEdge dHidden : ℕ}

private lemma hasLaw_smul_multivariateGaussian_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin dHidden)} (hX : HasLaw X (multivariateGaussian 0 1) P)
    (c : ℝ) :
    HasLaw (fun ω ↦ c • X ω)
      (multivariateGaussian 0 (c ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin dHidden))
    (Matrix.PosSemidef.one : (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ).PosSemidef) 0 c
  simp only [smul_zero, add_zero] at hmap
  have hf : HasLaw (fun z : EuclideanSpace ℝ (Fin dHidden) ↦ (0 : EuclideanSpace ℝ (Fin dHidden)) +
      c • z)
      (multivariateGaussian 0 (c ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian 0 1) :=
    ⟨(by fun_prop : Measurable _).aemeasurable, hmap⟩
  have hcomp := hf.fun_comp hX
  simpa only [zero_add] using hcomp

/-- Exact multivariate Gaussian law of the first-iteration AirComp received vector
$\tilde{\bm{R}}_v^{(1)} = \mu_v(x) + \sum_{u \in N(v)} |g_{uv}| \sqrt{\beta_u P_u} \bm{m}_u +
\bm{n}_v$: when the artificial noise vectors $\{\bm{m}_u\}$ are mutually independent standard
normal vectors $\mathcal{N}(0, I_{d})$ and independent of the isotropic receiver noise
$\bm{n}_v \sim \mathcal{N}(0, \sigma_v^2 I_{d})$, the received signal has law
$\mathcal{N}(\mu_v(x), \sigma_{vm}^2 I_{d})$. -/
theorem hasLaw_aircompReceivedFirst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (α β : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode))
    {m : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hm_indep : iIndepFun m P)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun
      (fun ω ↦ ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) n P)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) :
    HasLaw
      (fun ω ↦ aircompReceivedFirstMean gnn net α v x +
        (∑ u ∈ inNeighborFinset G v, (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) + n ω)
      (multivariateGaussian (aircompReceivedFirstMean gnn net α v x)
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let c : V → ℝ := fun u ↦ ‖net.g u v‖ * Real.sqrt (β u * net.P u)
  let Y : V → Ω → EuclideanSpace ℝ (Fin dHidden) := fun u ω ↦ c u • m u ω
  have hY_indep : iIndepFun Y P :=
    hm_indep.comp (fun u z ↦ c u • z) (fun u ↦ by fun_prop)
  have hY_law : ∀ u ∈ inNeighborFinset G v,
      HasLaw (Y u)
        (multivariateGaussian 0 ((c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P :=
    fun u hu ↦ hasLaw_smul_multivariateGaussian_std (hm_law u hu) (c u)
  have hY_psd : ∀ u ∈ inNeighborFinset G v,
      ((c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    fun u _ ↦ Matrix.PosSemidef.one.smul (sq_nonneg (c u))
  have hsum_law : HasLaw (∑ u ∈ inNeighborFinset G v, Y u)
      (multivariateGaussian 0
        (∑ u ∈ inNeighborFinset G v,
          (c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P :=
    hY_indep.hasLaw_finset_sum_multivariateGaussian_zero (inNeighborFinset G v) hY_law hY_psd
  have hsum_fn : (∑ u ∈ inNeighborFinset G v, Y u) =
      fun ω ↦ ∑ u ∈ inNeighborFinset G v, c u • m u ω := by
    funext ω
    simp [Y]
  rw [hsum_fn] at hsum_law
  have hc_sq : ∀ u ∈ inNeighborFinset G v, (c u) ^ 2 = receivedPower net u v * β u := by
    intro u hu
    have hβ0 : 0 ≤ β u := hβ u hu
    have hP0 : 0 ≤ net.P u := (net.hP u).le
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ0 hP0), receivedPower_def]
    ring
  have hcov_art :
      (∑ u ∈ inNeighborFinset G v, (c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [← Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl hc_sq
  rw [hcov_art] at hsum_law
  have hsum_nonneg : 0 ≤ ∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u :=
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (receivedPower_nonneg net u v) (hβ u hu)
  have hpsd_art :
      ((∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hsum_nonneg
  have hpsd_ch : (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (net.hσ v).le
  have hnoise_law :=
    hmn_indep.hasLaw_add_multivariateGaussian_zero hsum_law hn_law hpsd_art hpsd_ch
  have hcov_tot :
      (∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) +
        net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) =
      aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [← add_smul, aircompNoiseVariance_def]
  rw [hcov_tot] at hnoise_law
  let μ := aircompReceivedFirstMean gnn net α v x
  have hpsd_tot :
      (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (aircompNoiseVariance_pos net hβ).le
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin dHidden)) hpsd_tot μ 1
  simp only [one_smul, add_zero, one_pow] at hmap
  have hf_shift : HasLaw (fun z : EuclideanSpace ℝ (Fin dHidden) ↦ μ + z)
      (multivariateGaussian μ
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian 0
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) :=
    ⟨(by fun_prop : Measurable _).aemeasurable, hmap⟩
  have hshift := hf_shift.fun_comp hnoise_law
  have hfn :
      (fun ω ↦ μ + (((fun ω ↦ ∑ u ∈ inNeighborFinset G v, c u • m u ω) + n) ω)) =
      fun ω ↦ μ + (∑ u ∈ inNeighborFinset G v, c u • m u ω) + n ω := by
    funext ω
    simp [add_assoc]
  rwa [hfn] at hshift

/-- Client-level $\ell_2$-sensitivity bound for the first-iteration AirComp signal mean: under
aligned neighbor amplitudes $|g_{uv}| \sqrt{\alpha_u P_u} = C \ge 0$ and `ClientAdjacent x x'`,
we have $\|\mu_v(x) - \mu_v(x')\|_2 \le 2 C$. -/
theorem aircompFirstSensitivity_le (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α : V → ℝ} {v : V} {C : ℝ} (hC : 0 ≤ C)
    (halign : ∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    ‖aircompReceivedFirstMean gnn net α v x - aircompReceivedFirstMean gnn net α v x'‖ ≤
      2 * C := by
  classical
  rcases hadj with ⟨u₀, hu₀⟩
  rw [aircompReceivedFirstMean_def, aircompReceivedFirstMean_def, ← Finset.sum_sub_distrib]
  have hterms : ∀ u ∈ inNeighborFinset G v,
      (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u) -
        (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x' u) (gnn.edgeFeat v u) =
      if u = u₀ then
        C • (gnn.fM1Norm (x u) (gnn.edgeFeat v u) - gnn.fM1Norm (x' u) (gnn.edgeFeat v u))
      else 0 := by
    intro u hu
    split_ifs with heq
    · subst heq
      rw [halign u hu, smul_sub]
    · rw [hu₀ u heq, sub_self]
  rw [Finset.sum_congr rfl hterms]
  by_cases hmem : u₀ ∈ inNeighborFinset G v
  · rw [Finset.sum_ite_eq' (inNeighborFinset G v) u₀
      (fun u ↦ C • (gnn.fM1Norm (x u) (gnn.edgeFeat v u) -
        gnn.fM1Norm (x' u) (gnn.edgeFeat v u))),
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    rw [norm_smul, Real.norm_of_nonneg hC]
    have htri :
        ‖gnn.fM1Norm (x u₀) (gnn.edgeFeat v u₀) - gnn.fM1Norm (x' u₀) (gnn.edgeFeat v u₀)‖ ≤
          2 := by
      calc
        ‖gnn.fM1Norm (x u₀) (gnn.edgeFeat v u₀) - gnn.fM1Norm (x' u₀) (gnn.edgeFeat v u₀)‖
          ≤ ‖gnn.fM1Norm (x u₀) (gnn.edgeFeat v u₀)‖ +
              ‖gnn.fM1Norm (x' u₀) (gnn.edgeFeat v u₀)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [gnn.hNorm, gnn.hNorm]
        _ = 2 := by norm_num
    nlinarith
  · rw [Finset.sum_ite_eq' (inNeighborFinset G v) u₀
      (fun u ↦ C • (gnn.fM1Norm (x u) (gnn.edgeFeat v u) -
        gnn.fM1Norm (x' u) (gnn.edgeFeat v u))),
      ite_eq_right_iff.mpr fun h ↦ absurd h hmem, norm_zero]
    linarith

/-- Sharpness of the $2 C$ sensitivity bound: if $x$ and $x'$ agree away from a neighbor
$u_0 \in N(v)$ at which the normalized first-layer messages are antipodal, then
$\|\mu_v(x) - \mu_v(x')\|_2 = 2 C$. -/
theorem aircompFirstSensitivity_sharp (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α : V → ℝ} {v : V} {C : ℝ} (hC : 0 ≤ C)
    (halign : ∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    {u₀ : V} (hu₀_mem : u₀ ∈ inNeighborFinset G v)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)}
    (hu₀_eq : ∀ u : V, u ≠ u₀ → x u = x' u)
    (hantipodal : gnn.fM1Norm (x' u₀) (gnn.edgeFeat v u₀) =
      -gnn.fM1Norm (x u₀) (gnn.edgeFeat v u₀)) :
    ‖aircompReceivedFirstMean gnn net α v x - aircompReceivedFirstMean gnn net α v x'‖ =
      2 * C := by
  classical
  rw [aircompReceivedFirstMean_def, aircompReceivedFirstMean_def, ← Finset.sum_sub_distrib]
  have hterms : ∀ u ∈ inNeighborFinset G v,
      (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u) -
        (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x' u) (gnn.edgeFeat v u) =
      if u = u₀ then
        C • (gnn.fM1Norm (x u) (gnn.edgeFeat v u) - gnn.fM1Norm (x' u) (gnn.edgeFeat v u))
      else 0 := by
    intro u hu
    split_ifs with heq
    · subst heq
      rw [halign u hu, smul_sub]
    · rw [hu₀_eq u heq, sub_self]
  rw [Finset.sum_congr rfl hterms,
    Finset.sum_ite_eq' (inNeighborFinset G v) u₀
      (fun u ↦ C • (gnn.fM1Norm (x u) (gnn.edgeFeat v u) -
        gnn.fM1Norm (x' u) (gnn.edgeFeat v u))),
    ite_eq_left_iff.mpr fun h ↦ absurd hu₀_mem h, hantipodal, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul, norm_smul, gnn.hNorm, mul_one, Real.norm_of_nonneg (mul_nonneg hC zero_le_two),
    mul_comm]

/-! ### 3. Client-Level Differential Privacy of AirComp First-Iteration Signaling -/

/-- **Theorem 1** (Client-level $(\varepsilon_v, \delta)$-LDP of AirComp first-iteration
signaling): when all neighbors $u \in N(v)$ align their signal amplitude at $C > 0$, satisfy
$\beta_u \ge 0$, and achieve privacy parameter $\varepsilon_v = \mathrm{aircompPrivacyBudget} \le
1$, the multivariate Gaussian law $\mathcal{N}(\mu_v(x), \sigma_{vm}^2 I_{d})$ of the received
signal $\tilde{\bm{R}}_v^{(1)}$ is $(\varepsilon_v, \delta)$-indistinguishable across any pair of
`ClientAdjacent` node-feature assignments $x, x'$. -/
theorem theorem1_aircomp_clientLDP (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {v : V} {C : ℝ}
    (hC : 0 < C)
    (halign : ∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u)
    (hε1 : aircompPrivacyBudget net C β v ≤ 1)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    IsApproxIndistinguishable (aircompPrivacyBudget net C β v) net.δ
      (multivariateGaussian (aircompReceivedFirstMean gnn net α v x)
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian (aircompReceivedFirstMean gnn net α v x')
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) := by
  let σ : ℝ := Real.sqrt (aircompNoiseVariance net β v)
  have hvar_pos : 0 < aircompNoiseVariance net β v := aircompNoiseVariance_pos net hβ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_sq : σ ^ 2 = aircompNoiseVariance net β v := Real.sq_sqrt hvar_pos.le
  have hlog_pos : 0 < privacyLogFactor net.δ := privacyLogFactor_pos net.hδ_pos net.hδ_le
  have hε_pos : 0 < aircompPrivacyBudget net C β v := by
    rw [aircompPrivacyBudget_def]
    exact mul_pos (div_pos (mul_pos zero_lt_two hC) hσ_pos) hlog_pos
  have hsens :
      ‖aircompReceivedFirstMean gnn net α v x - aircompReceivedFirstMean gnn net α v x'‖ ≤
        2 * C :=
    aircompFirstSensitivity_le gnn net hC.le halign hadj
  have hΔ : 0 < 2 * C := mul_pos zero_lt_two hC
  have hcal : (2 * C) * Real.sqrt (2 * Real.log (1.25 / net.δ)) /
      aircompPrivacyBudget net C β v ≤ σ := by
    rw [aircompPrivacyBudget_def, privacyLogFactor_def]
    have hne_log : Real.sqrt (2 * Real.log (1.25 / net.δ)) ≠ 0 := by
      rw [← privacyLogFactor_def]
      exact hlog_pos.ne'
    have hne_C : 2 * C ≠ 0 := hΔ.ne'
    have hne_σ : σ ≠ 0 := hσ_pos.ne'
    apply le_of_eq
    change 2 * C * Real.sqrt (2 * Real.log (1.25 / net.δ)) /
      (2 * C / σ * Real.sqrt (2 * Real.log (1.25 / net.δ))) = σ
    field_simp [hne_log, hne_C, hne_σ]
  rw [← hσ_sq]
  exact isApproxIndistinguishable_multivariateGaussian_isotropic_sqrtLog
    hsens hΔ hε_pos hε1 net.hδ_pos net.hδ_le hcal

/-- Target-budget corollary of `theorem1_aircomp_clientLDP`: if the achieved privacy budget
satisfies $\varepsilon_v \le \varepsilon_v^* \le 1$, then the first-iteration AirComp received
signal law achieves $(\varepsilon_v^*, \delta)$-indistinguishability across any `ClientAdjacent`
pair $x, x'$. -/
theorem theorem1_aircomp_targetBudget (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {v : V} {C : ℝ}
    (hC : 0 < C)
    (halign : ∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u)
    (hε_le : aircompPrivacyBudget net C β v ≤ net.εStar v)
    (hεStar1 : net.εStar v ≤ 1)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    IsApproxIndistinguishable (net.εStar v) net.δ
      (multivariateGaussian (aircompReceivedFirstMean gnn net α v x)
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian (aircompReceivedFirstMean gnn net α v x')
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) :=
  (theorem1_aircomp_clientLDP gnn net hC halign hβ (hε_le.trans hεStar1) hadj).mono
    hε_le le_rfl

/-- Direct pushforward-measure formulation of `Theorem 1`: the probability laws of the
random received signal $\tilde{\bm{R}}_v^{(1)}$ under `ClientAdjacent` feature assignments
$x, x'$ are $(\varepsilon_v, \delta)$-indistinguishable. -/
theorem theorem1_aircomp_receivedFirst_clientLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    {α β : V → ℝ} {v : V} {C : ℝ}
    (hC : 0 < C)
    (halign : ∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u)
    (hε1 : aircompPrivacyBudget net C β v ≤ 1)
    {m : V → Ω → EuclideanSpace ℝ (Fin dHidden)} {n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hm_indep : iIndepFun m P)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun
      (fun ω ↦ ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) n P)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    IsApproxIndistinguishable (aircompPrivacyBudget net C β v) net.δ
      (P.map (fun ω ↦ aircompReceivedFirstMean gnn net α v x +
        (∑ u ∈ inNeighborFinset G v, (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) + n ω))
      (P.map (fun ω ↦ aircompReceivedFirstMean gnn net α v x' +
        (∑ u ∈ inNeighborFinset G v,
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) + n ω)) := by
  have hx := hasLaw_aircompReceivedFirst gnn net α β v x hm_indep hm_law hn_law hmn_indep hβ
  have hx' := hasLaw_aircompReceivedFirst gnn net α β v x' hm_indep hm_law hn_law hmn_indep hβ
  rw [hx.map_eq, hx'.map_eq]
  exact theorem1_aircomp_clientLDP gnn net hC halign hβ hε1 hadj

/-- Necessity of the Gaussian mechanism small-budget hypothesis $\varepsilon_v \le 1$
(`Definition 2`, `main.tex:198`) in `Theorem 1`: there exists a valid 2-node AirComp wireless GNN
network with $C = 1/2 > 0$, $\beta = 0$, and $\varepsilon_v > 1$ for which the received signal law
fails $(\varepsilon_v, \delta)$-LDP across `ClientAdjacent` feature assignments. -/
theorem not_theorem1_aircomp_clientLDP_of_gt_one :
    ∃ (G : Digraph (Fin 2)) (_ : DecidableRel G.Adj)
      (gnn : WirelessGNN G 1 1 1 2) (net : WirelessNetwork G)
      (α β : Fin 2 → ℝ) (v : Fin 2) (C : ℝ),
      0 < C ∧
      (∀ u ∈ inNeighborFinset G v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C) ∧
      (∀ u ∈ inNeighborFinset G v, 0 ≤ β u) ∧
      1 < aircompPrivacyBudget net C β v ∧
      ¬ (∀ {x x' : Fin 2 → EuclideanSpace ℝ (Fin 1)}, ClientAdjacent x x' →
        IsApproxIndistinguishable (aircompPrivacyBudget net C β v) net.δ
          (multivariateGaussian (aircompReceivedFirstMean gnn net α v x)
            (aircompNoiseVariance net β v • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
          (multivariateGaussian (aircompReceivedFirstMean gnn net α v x')
            (aircompNoiseVariance net β v • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) := by
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
  let _ : DecidableRel G.Adj := inferInstanceAs (DecidableRel (fun u v : Fin 2 ↦ u ≠ v))
  let gnn : WirelessGNN G 1 1 1 2 :=
    { layers := fun _ ↦ ⟨fun h _ ↦ h, fun h _ ↦ h⟩
      edgeFeat := fun _ _ ↦ 0
      fM1Norm := fun x _ ↦ EuclideanSpace.single (0 : Fin 2) (if 0 < x 0 then (1 : ℝ) else -1)
      hNorm := fun x _ ↦ by
        rw [PiLp.norm_single]
        split_ifs <;> norm_num }
  let net : WirelessNetwork G :=
    { g := fun _ _ ↦ 1
      P := fun _ ↦ 1
      σSq := fun _ ↦ (1 / 8 : ℝ) ^ 2
      εStar := fun _ ↦ 16
      δ := 1 / 4
      hP := fun _ ↦ one_pos
      hg := fun _ _ _ ↦ one_ne_zero
      hσ := fun _ ↦ by norm_num
      hε := fun _ ↦ by norm_num
      hδ_pos := by norm_num
      hδ_le := by norm_num }
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let β : Fin 2 → ℝ := fun _ ↦ 0
  let C : ℝ := 1 / 2
  have halign : ∀ u ∈ inNeighborFinset G 0, ‖net.g u 0‖ * Real.sqrt (α u * net.P u) = C := by
    intro u _
    have hsqrt : Real.sqrt ((1 / 4 : ℝ) * 1) = 1 / 2 := by
      rw [mul_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [net, α, C]
    rw [norm_one, one_mul, hsqrt]
  have hvar : aircompNoiseVariance net β 0 = (1 / 8 : ℝ) ^ 2 := by
    simp [aircompNoiseVariance_def, net, β]
  have hε_eq : aircompPrivacyBudget net C β 0 = 8 * privacyLogFactor (1 / 4 : ℝ) := by
    rw [aircompPrivacyBudget_def, hvar, Real.sqrt_sq (by norm_num)]
    dsimp [net, C]
    ring
  have hlog_gt : 1 < privacyLogFactor (1 / 4 : ℝ) := by
    rw [privacyLogFactor_def, Real.lt_sqrt (by norm_num)]
    have hexp : Real.exp 1 < 1.25 / (1 / 4 : ℝ) := by
      have h := Real.exp_one_lt_d9
      linarith
    have hlog1 : (1 : ℝ) < Real.log (1.25 / (1 / 4 : ℝ)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith
  have hε_gt1 : 1 < aircompPrivacyBudget net C β 0 := by
    rw [hε_eq]
    linarith
  have hlog_lt2 : privacyLogFactor (1 / 4 : ℝ) < 2 := by
    rw [privacyLogFactor_def, Real.sqrt_lt' (by norm_num)]
    exact not_isDifferentiallyPrivate_finTwo_gaussianEuclidean_gt_one.2.2.2.1
  have hε_le16 : aircompPrivacyBudget net C β 0 ≤ 16 := by
    rw [hε_eq]
    linarith
  refine ⟨G, inferInstance, gnn, net, α, β, 0, C, by norm_num, halign, fun _ _ ↦ le_rfl,
    hε_gt1, ?_⟩
  intro hLDP
  apply not_isDifferentiallyPrivate_finTwo_gaussianEuclidean_gt_one.2.2.2.2
  rw [isDifferentiallyPrivate_iff]
  intro b b' hAdj
  let xOf : (Fin 2 → Bool) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun s i ↦ if i = 1 then EuclideanSpace.single 0 (if s 0 then (1 : ℝ) else -1) else 0
  have hxAdj : ClientAdjacent (xOf b) (xOf b') := by
    refine ⟨1, fun i hi ↦ ?_⟩
    simp [xOf, hi]
  have hmean : ∀ s : Fin 2 → Bool,
      aircompReceivedFirstMean gnn net α 0 (xOf s) =
        EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
    intro s
    have hN : inNeighborFinset G 0 = {1} := by
      ext u
      fin_cases u <;> simp [G]
    rw [aircompReceivedFirstMean_def, hN, Finset.sum_singleton]
    have h1 := halign 1 (by simp [hN])
    rw [h1]
    change (1 / 2 : ℝ) •
        EuclideanSpace.single (0 : Fin 2) (if 0 < (xOf s 1) 0 then (1 : ℝ) else -1) =
      EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    by_cases hs : s 0 = true
    · ext j
      fin_cases j
      · simp [xOf, hs]
      · simp [xOf, hs]
    · ext j
      fin_cases j
      · simp [xOf, hs]
      · simp [xOf, hs]
  have h16 := (hLDP hxAdj).mono hε_le16 le_rfl
  rw [hmean b, hmean b', hvar] at h16
  let μ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hmap_law : ∀ s : Fin 2 → Bool,
      (multivariateGaussian
          (EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)))
          (((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
          (fun z ↦ μ₀ + (1 : ℝ) • z) =
        multivariateGaussian
          (EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 : ℝ) else 0))
          (((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro s
    have hpsd : (((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian _ hpsd μ₀ 1]
    simp only [one_smul, one_pow]
    congr 1
    ext j
    fin_cases j
    · by_cases hs : s 0 = true
      · simp [μ₀, hs]; norm_num
      · simp [μ₀, hs]
    · simp [μ₀]
  have hmapped := h16.map
    (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ μ₀ + (1 : ℝ) • z))
  rwa [hmap_law b, hmap_law b'] at hmapped

end FirstIterationLDP

end Papers.arxiv_2208_06963
