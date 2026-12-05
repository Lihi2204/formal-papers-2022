module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Lee, Guanding Yu, Huaiyu Dai,
   "Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks",
   arXiv:2208.06963 (v1), https://arxiv.org/abs/2208.06963. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06963.Defs
public import PaperLib.Probability.Distributions.GaussianSum
public import Papers.arxiv_2208_06963.GaussianLDP

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Privacy-Preserving AirComp Signaling and Client-Level Differential Privacy

This module formalizes the AirComp wireless signaling equations and client-level local
differential privacy analysis of Lee, Yu, and Dai, *Privacy-Preserving Decentralized Inference
with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v1`):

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

From `main.tex` (`arXiv:2208.06963v1`):

-  (`(4)`),  (`(5)`),  (`(6)`):
  `mul_phaseFactor_eq_norm`, `aircompOptimalGamma_mem_Ioc`, `aircompOptimalGamma_align`,
  `aircompOptimalGamma_optimal`, `aircompSubsequent_unbiased`.
-  (`(7)`),  (`(8)`): `hasLaw_aircompReceivedFirst`.
-  (`Appendix A`), `Theorem 1`: `aircompFirstSensitivity_le`,
  `aircompFirstSensitivity_sharp`, `theorem1_aircomp_clientLDP`,
  `theorem1_aircomp_targetBudget`.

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

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For every neighbor $u \in N(v)$, the optimal amplitude-aligning power factor
$\gamma_{uv} = \frac{\min_{w \in N(v)} |g_{wv}|^2 P_w}{|g_{uv}|^2 P_u}$ lies in $(0, 1]$. -/
theorem aircompOptimalGamma_mem_Ioc (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) {u : V} (hu : u ∈ G.neighborFinset v) :
    0 < aircompOptimalGamma net v hv u ∧ aircompOptimalGamma net v hv u ≤ 1 := by
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
  have hrp : 0 < receivedPower net u v := receivedPower_pos net huv
  have hmin : 0 < minNeighborPower net v hv := minNeighborPower_pos net v hv
  have hle : minNeighborPower net v hv ≤ receivedPower net u v := minNeighborPower_le net hv hu
  rw [aircompOptimalGamma_def]
  exact ⟨div_pos hmin hrp, (div_le_one hrp).mpr hle⟩

/-- Under `aircompOptimalGamma`, every neighbor $u \in N(v)$ achieves the aligned received
amplitude $|g_{uv}| \sqrt{\gamma_{uv} P_u} = \sqrt{\min_{w \in N(v)} |g_{wv}|^2 P_w}$. -/
theorem aircompOptimalGamma_align (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) {u : V} (hu : u ∈ G.neighborFinset v) :
    ‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u) =
      Real.sqrt (minNeighborPower net v hv) := by
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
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
    (hv : (G.neighborFinset v).Nonempty) {γ' : V → ℝ} {A : ℝ} (hA : 0 < A)
    (hγ' : ∀ u ∈ G.neighborFinset v,
      0 < γ' u ∧ γ' u ≤ 1 ∧ ‖net.g u v‖ * Real.sqrt (γ' u * net.P u) = A) :
    A ≤ Real.sqrt (minNeighborPower net v hv) ∧
      ∀ u ∈ G.neighborFinset v, γ' u ≤ aircompOptimalGamma net v hv u := by
  have hA2_le_all : ∀ w ∈ G.neighborFinset v, A ^ 2 ≤ receivedPower net w v := by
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
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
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
    (hv : (G.neighborFinset v).Nonempty) (msg : V → EuclideanSpace ℝ (Fin dHidden)) :
    (Real.sqrt (minNeighborPower net v hv))⁻¹ •
      (∑ u ∈ G.neighborFinset v,
        (‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u)) • msg u) =
      ∑ u ∈ G.neighborFinset v, msg u := by
  have hpos : 0 < Real.sqrt (minNeighborPower net v hv) :=
    Real.sqrt_pos.mpr (minNeighborPower_pos net v hv)
  have hsum :
      (∑ u ∈ G.neighborFinset v,
        (‖net.g u v‖ * Real.sqrt (aircompOptimalGamma net v hv u * net.P u)) • msg u) =
        ∑ u ∈ G.neighborFinset v, Real.sqrt (minNeighborPower net v hv) • msg u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [aircompOptimalGamma_align net v hv hu]
  rw [hsum, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

end SubsequentSignaling

/-! ### 2. First Iteration Multivariate Gaussian Law and Sensitivity -/

section FirstIterationLDP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
    (hm_law : ∀ u ∈ G.neighborFinset v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun
      (fun ω ↦ ∑ u ∈ G.neighborFinset v,
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) n P)
    (hβ : ∀ u ∈ G.neighborFinset v, 0 ≤ β u) :
    HasLaw
      (fun ω ↦ aircompReceivedFirstMean gnn net α v x +
        (∑ u ∈ G.neighborFinset v, (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω) + n ω)
      (multivariateGaussian (aircompReceivedFirstMean gnn net α v x)
        (aircompNoiseVariance net β v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let c : V → ℝ := fun u ↦ ‖net.g u v‖ * Real.sqrt (β u * net.P u)
  let Y : V → Ω → EuclideanSpace ℝ (Fin dHidden) := fun u ω ↦ c u • m u ω
  have hY_indep : iIndepFun Y P :=
    hm_indep.comp (fun u z ↦ c u • z) (fun u ↦ by fun_prop)
  have hY_law : ∀ u ∈ G.neighborFinset v,
      HasLaw (Y u)
        (multivariateGaussian 0 ((c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P :=
    fun u hu ↦ hasLaw_smul_multivariateGaussian_std (hm_law u hu) (c u)
  have hY_psd : ∀ u ∈ G.neighborFinset v,
      ((c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    fun u _ ↦ Matrix.PosSemidef.one.smul (sq_nonneg (c u))
  have hsum_law : HasLaw (∑ u ∈ G.neighborFinset v, Y u)
      (multivariateGaussian 0
        (∑ u ∈ G.neighborFinset v,
          (c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P :=
    hY_indep.hasLaw_finset_sum_multivariateGaussian_zero (G.neighborFinset v) hY_law hY_psd
  have hsum_fn : (∑ u ∈ G.neighborFinset v, Y u) =
      fun ω ↦ ∑ u ∈ G.neighborFinset v, c u • m u ω := by
    funext ω
    simp [Y]
  rw [hsum_fn] at hsum_law
  have hc_sq : ∀ u ∈ G.neighborFinset v, (c u) ^ 2 = receivedPower net u v * β u := by
    intro u hu
    have hβ0 : 0 ≤ β u := hβ u hu
    have hP0 : 0 ≤ net.P u := (net.hP u).le
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ0 hP0), receivedPower_def]
    ring
  have hcov_art :
      (∑ u ∈ G.neighborFinset v, (c u) ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (∑ u ∈ G.neighborFinset v, receivedPower net u v * β u) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [← Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl hc_sq
  rw [hcov_art] at hsum_law
  have hsum_nonneg : 0 ≤ ∑ u ∈ G.neighborFinset v, receivedPower net u v * β u :=
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (receivedPower_nonneg net u v) (hβ u hu)
  have hpsd_art :
      ((∑ u ∈ G.neighborFinset v, receivedPower net u v * β u) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hsum_nonneg
  have hpsd_ch : (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (net.hσ v).le
  have hnoise_law :=
    hmn_indep.hasLaw_add_multivariateGaussian_zero hsum_law hn_law hpsd_art hpsd_ch
  have hcov_tot :
      (∑ u ∈ G.neighborFinset v, receivedPower net u v * β u) •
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
      (fun ω ↦ μ + (((fun ω ↦ ∑ u ∈ G.neighborFinset v, c u • m u ω) + n) ω)) =
      fun ω ↦ μ + (∑ u ∈ G.neighborFinset v, c u • m u ω) + n ω := by
    funext ω
    simp [add_assoc]
  rwa [hfn] at hshift

/-- Client-level $\ell_2$-sensitivity bound for the first-iteration AirComp signal mean: under
aligned neighbor amplitudes $|g_{uv}| \sqrt{\alpha_u P_u} = C \ge 0$ and `ClientAdjacent x x'`,
we have $\|\mu_v(x) - \mu_v(x')\|_2 \le 2 C$. -/
theorem aircompFirstSensitivity_le (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α : V → ℝ} {v : V} {C : ℝ} (hC : 0 ≤ C)
    (halign : ∀ u ∈ G.neighborFinset v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    ‖aircompReceivedFirstMean gnn net α v x - aircompReceivedFirstMean gnn net α v x'‖ ≤
      2 * C := by
  classical
  rcases hadj with ⟨u₀, hu₀⟩
  rw [aircompReceivedFirstMean_def, aircompReceivedFirstMean_def, ← Finset.sum_sub_distrib]
  have hterms : ∀ u ∈ G.neighborFinset v,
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
  by_cases hmem : u₀ ∈ G.neighborFinset v
  · rw [Finset.sum_ite_eq' (G.neighborFinset v) u₀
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
  · rw [Finset.sum_ite_eq' (G.neighborFinset v) u₀
      (fun u ↦ C • (gnn.fM1Norm (x u) (gnn.edgeFeat v u) -
        gnn.fM1Norm (x' u) (gnn.edgeFeat v u))),
      ite_eq_right_iff.mpr fun h ↦ absurd h hmem, norm_zero]
    linarith

/-- Sharpness of the $2 C$ sensitivity bound: if $x$ and $x'$ agree away from a neighbor
$u_0 \in N(v)$ at which the normalized first-layer messages are antipodal, then
$\|\mu_v(x) - \mu_v(x')\|_2 = 2 C$. -/
theorem aircompFirstSensitivity_sharp (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α : V → ℝ} {v : V} {C : ℝ} (hC : 0 ≤ C)
    (halign : ∀ u ∈ G.neighborFinset v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    {u₀ : V} (hu₀_mem : u₀ ∈ G.neighborFinset v)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)}
    (hu₀_eq : ∀ u : V, u ≠ u₀ → x u = x' u)
    (hantipodal : gnn.fM1Norm (x' u₀) (gnn.edgeFeat v u₀) =
      -gnn.fM1Norm (x u₀) (gnn.edgeFeat v u₀)) :
    ‖aircompReceivedFirstMean gnn net α v x - aircompReceivedFirstMean gnn net α v x'‖ =
      2 * C := by
  classical
  rw [aircompReceivedFirstMean_def, aircompReceivedFirstMean_def, ← Finset.sum_sub_distrib]
  have hterms : ∀ u ∈ G.neighborFinset v,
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
    Finset.sum_ite_eq' (G.neighborFinset v) u₀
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
    (halign : ∀ u ∈ G.neighborFinset v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    (hβ : ∀ u ∈ G.neighborFinset v, 0 ≤ β u)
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
  have hlog_pos : 0 < privacyLogFactor net.δ := privacyLogFactor_pos net.hδ_pos net.hδ_lt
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
    hsens hΔ hε_pos hε1 net.hδ_pos net.hδ_lt hcal

/-- Target-budget corollary of `theorem1_aircomp_clientLDP`: if the achieved privacy budget
satisfies $\varepsilon_v \le \varepsilon_v^* \le 1$, then the first-iteration AirComp received
signal law achieves $(\varepsilon_v^*, \delta)$-indistinguishability across any `ClientAdjacent`
pair $x, x'$. -/
theorem theorem1_aircomp_targetBudget (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {v : V} {C : ℝ}
    (hC : 0 < C)
    (halign : ∀ u ∈ G.neighborFinset v, ‖net.g u v‖ * Real.sqrt (α u * net.P u) = C)
    (hβ : ∀ u ∈ G.neighborFinset v, 0 ≤ β u)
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

end FirstIterationLDP

end Papers.arxiv_2208_06963
