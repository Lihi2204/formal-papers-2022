module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.Convergence
public import Papers.arxiv_2211_16162.WirelessChannel
import Mathlib.Analysis.Calculus.MeanValue

/-!
# End-to-End Wireless-Learning Bridge and Design Remarks

Connects the wireless channel, power control, and Campbell shot-noise results of `WirelessChannel`,
the conditioned Binomial MSE bounds of `OverTheAirEstimation`, and the multi-round convergence
theorem of `Convergence` via the entrywise-to-`d`-dimensional vector MSE bridge
(`multiAirFed_wireless_convergence`), and formalizes Remarks 1–9 from Section V of
`arXiv:2211.16162v3` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».integral_norm_sq_eq_sum_entries`,
  `Papers.«arxiv-2211.16162».integral_norm_sq_le_dim_mul`,
  `Papers.«arxiv-2211.16162».integral_norm_sq_complex_le_dim_mul`: entrywise-to-vector MSE scaling.
* `Papers.«arxiv-2211.16162».multiAirFed_wireless_convergence`: joint end-to-end wireless power,
  Campbell interference, conditioned Binomial MSE, Theorem 1 convergence, and latency theorem.
* `Papers.«arxiv-2211.16162».theorem1GapBound`, `remark1_first_term_antitone`,
  `remark1_first_term_tendsto_zero`, `remark1_error_term_monotone`,
  `remark1_error_term_tendsto_floor`, `remark1_theorem1GapBound_tendsto`,
  `strictAntiOn_exp_neg_mul_expIntegralE1`, `remark2_binomial_inv_moment_strictMono`,
  `remark3_error_scaling_mu_tau`, `remark4_step_size_inverse_local_steps`,
  `remark5_active_cardinality_suppression`, `remark6_cluster_count_tradeoff`,
  `remark7_error_weight_hierarchy`, `remark8_cluster_density_quadratic_downlink`,
  `remark8_cluster_density_monotoneOn`, `remark9_device_count_condActiveMean_le`,
  `remark9_device_count_inv_sq_tendsto_zero`: formalized Section V design remarks (Remarks 1–9).

## Source correspondence

* `MultiServerFL_Revised_arXiv.tex` (`arXiv:2211.16162v3`), Sections IV–V (`\label{delay}`,
  `\label{convergence}`, `\label{ubo}`–`\label{udb}`, Remarks 1–9).

## Formalization notes

* Makes explicit the missing `d`-dimensional vector norm scaling between per-entry variance bounds
  and vector MSE bounds (`integral_norm_sq_le_dim_mul`), the `exp(th)` conditioning factor in
  Rayleigh downlink inverse moments, and active-cluster conditioning; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators Set Filter
open scoped Topology

universe u₁ u₂ u₃

/-! ### Entrywise-to-Vector MSE Bridge -/

/-- For a square-integrable `EuclideanSpace ℝ (Fin d)` random vector, `E[‖ε‖²]` equals the sum of
its coordinate second moments `∑ i, E[(ε i)²]`. -/
theorem integral_norm_sq_eq_sum_entries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℝ (Fin d)} (hε : MemLp ε 2 P) :
    ∫ ω, ‖ε ω‖ ^ 2 ∂P = ∑ i : Fin d, ∫ ω, (ε ω i) ^ 2 ∂P := by
  have hPt : (fun ω ↦ ‖ε ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, (ε ω i) ^ 2 := funext fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hIntSq : Integrable (fun ω ↦ ‖ε ω‖ ^ 2) P := hε.integrable_norm_pow (by norm_num)
  have hCoord : ∀ i : Fin d, Integrable (fun ω ↦ (ε ω i) ^ 2) P := fun i ↦ by
    have hMeas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ (v i) ^ 2) :=
      ((EuclideanSpace.proj i).continuous.pow 2).measurable
    refine hIntSq.mono' (hMeas.aestronglyMeasurable.comp_aemeasurable
      hε.aestronglyMeasurable.aemeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), congr_fun hPt ω]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (ε ω j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hPt, integral_finsetSum Finset.univ fun i _ ↦ hCoord i]

/-- If every coordinate `i : Fin d` of `ε : Ω → EuclideanSpace ℝ (Fin d)` has second moment at
most `V`, then `E[‖ε‖²] ≤ d * V`. -/
theorem integral_norm_sq_le_dim_mul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℝ (Fin d)} (hε : MemLp ε 2 P) {V : ℝ}
    (hCoord : ∀ i : Fin d, ∫ ω, (ε ω i) ^ 2 ∂P ≤ V) :
    ∫ ω, ‖ε ω‖ ^ 2 ∂P ≤ (d : ℝ) * V := by
  rw [integral_norm_sq_eq_sum_entries hε]
  calc ∑ i : Fin d, ∫ ω, (ε ω i) ^ 2 ∂P
    _ ≤ ∑ _i : Fin d, V := Finset.sum_le_sum fun i _ ↦ hCoord i
    _ = (d : ℝ) * V := by simp

/-- Complex-vector counterpart of `integral_norm_sq_eq_sum_entries` for baseband error vectors in
`EuclideanSpace ℂ (Fin d)`. -/
theorem integral_norm_sq_complex_eq_sum_entries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : Ω → EuclideanSpace ℂ (Fin d)} (hε : MemLp ε 2 P) :
    ∫ ω, ‖ε ω‖ ^ 2 ∂P = ∑ i : Fin d, ∫ ω, ‖ε ω i‖ ^ 2 ∂P := by
  have hPt : (fun ω ↦ ‖ε ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, ‖ε ω i‖ ^ 2 := funext fun ω ↦
    EuclideanSpace.norm_sq_eq (ε ω)
  have hIntSq : Integrable (fun ω ↦ ‖ε ω‖ ^ 2) P := hε.integrable_norm_pow (by norm_num)
  have hCoord : ∀ i : Fin d, Integrable (fun ω ↦ ‖ε ω i‖ ^ 2) P := fun i ↦ by
    have hMeas : Measurable (fun v : EuclideanSpace ℂ (Fin d) ↦ ‖v i‖ ^ 2) :=
      (((EuclideanSpace.proj i).continuous.norm).pow 2).measurable
    refine hIntSq.mono' (hMeas.aestronglyMeasurable.comp_aemeasurable
      hε.aestronglyMeasurable.aemeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), congr_fun hPt ω]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖ε ω j‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hPt, integral_finsetSum Finset.univ fun i _ ↦ hCoord i]

/-- Complex-vector counterpart of `integral_norm_sq_le_dim_mul`: per-entry MSE bound `V` scales by
dimension `d` in `EuclideanSpace ℂ (Fin d)`. -/
theorem integral_norm_sq_complex_le_dim_mul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℂ (Fin d)} (hε : MemLp ε 2 P) {V : ℝ}
    (hCoord : ∀ i : Fin d, ∫ ω, ‖ε ω i‖ ^ 2 ∂P ≤ V) :
    ∫ ω, ‖ε ω‖ ^ 2 ∂P ≤ (d : ℝ) * V := by
  rw [integral_norm_sq_complex_eq_sum_entries hε]
  calc ∑ i : Fin d, ∫ ω, ‖ε ω i‖ ^ 2 ∂P
    _ ≤ ∑ _i : Fin d, V := Finset.sum_le_sum fun i _ ↦ hCoord i
    _ = (d : ℝ) * V := by simp

/-! ### End-to-End Wireless-Learning Bridge Theorem -/

/-- End-to-end wireless-learning bridge combining MCP-H power control (`optimalPowerParam`),
Campbell downlink/uplink shot-noise interference (`downlinkBeta`, `uplinkInterferencePsi`),
conditioned Rayleigh inverse moments (`chInvMean`), active-device Binomial inverse moments,
entrywise-to-`d`-dimensional MSE bounds, Theorem 1 convergence (`multiAirFed_convergence`), and
cluster-free end-to-end latency (`totalLatency`). -/
theorem multiAirFed_wireless_convergence {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [Finite Cluster] [Finite Device] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Finset Cluster} (hC : C.Nonempty) (M : ℕ) (hM : 1 ≤ M)
    {r₀ R α th₀ th₁ Pu Pd lamP σd σn θbo θb : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hα : 2 < α) (hth₀ : 0 < th₀) (hth₁ : 0 < th₁)
    (hPu : 0 < Pu) (hPd : 0 < Pd) (hlamP : 0 ≤ lamP) (hσd : 0 < σd)
    {Y : Ω → EuclideanSpace ℝ (Fin 2)} {Fup : Ω → ℂ}
    (hY : Measurable Y) (hFup : Measurable Fup)
    (hY_law : P.map Y = annulusUniformMeasure r₀ R)
    (hFup_law : P.map (fun ω ↦ ‖Fup ω‖ ^ 2) = ProbabilityTheory.expMeasure 1)
    (hindYF : ProbabilityTheory.IndepFun Y (fun ω ↦ ‖Fup ω‖ ^ 2) P)
    {ΦpDown ΦpUp : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (y₀loc : EuclideanSpace ℝ (Fin 2))
    (hΦDown : TauCeti.Probability.IsPoissonRandomMeasure P ΦpDown (ENNReal.ofReal lamP •
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict {x | r₀ ≤ ‖x + y₀loc‖}))
    (hΦUp : TauCeti.Probability.IsPoissonRandomMeasure P ΦpUp (ENNReal.ofReal lamP •
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict {x | 2 * r₀ ≤ ‖x‖}))
    (μ : ℝ) (τ γ T : ℕ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (wInit : EuclideanSpace ℝ (Fin d))
    {L δ FStar σ B : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
    (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hPL : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
    (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B)
    (hξIntra : ∀ r' i x y, P.map (ξIntra r' i x y) = μΞ x y)
    (hξLocal : ∀ r' k x y, P.map (ξLocal r' k x y) = μΞ x y)
    (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
    (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
    (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
    (o : Cluster) (ho : o ∈ C) (y₀ : Device)
    (hAIntraNE : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ r < T, ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (hμ0 : 0 ≤ μ)
    (hContrPos : 0 < μ * ((τ : ℝ) + (γ : ℝ)) * δ)
    (hContrLe : μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ 1)
    (hStepIntra : 0 ≤ 1 - (3 / 2) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) -
      6 * L * μ * (τ : ℝ) - 6 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ))
    (hStepLocal : 0 ≤ 1 - 3 * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) -
      6 * L * μ * (γ : ℝ))
    (tBH W c Nb f : ℝ) :
    let p : unitInterval := ⟨Real.exp (-th₁), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (by linarith)⟩
    let ρ := optimalPowerParam r₀ R α th₁ Pu
    let β := downlinkBeta lamP σd α r₀ σn Pd
    let Ψ := uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn
    let chInvMean := (∫ u, u⁻¹ ∂(ProbabilityTheory.cond
        (ProbabilityTheory.expMeasure (1 / σd ^ 2)) (Ioi th₀))) *
      (∫ y, ‖y‖ ^ α ∂(annulusUniformMeasure r₀ R))
    let vuo := (d : ℝ) * repairedIntraUplinkMSEBound M (p : ℝ) θbo ρ Ψ
    let vdo := (d : ℝ) * repairedIntraDownlinkMSEBound M (p : ℝ) θbo ρ Ψ β chInvMean
    let vu := (d : ℝ) * repairedInterUplinkMSEBound C.card M (p : ℝ) θb ρ Ψ
    let vd := (d : ℝ) * repairedInterDownlinkMSEBound C.card M (p : ℝ) θb ρ Ψ β chInvMean
    let eInvAo := ∫ m, (m : ℝ)⁻¹ ∂(cond (binomial M p) {m : ℕ | 0 < m})
    let eInvSqAo := ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial M p) {m : ℕ | 0 < m})
    let ν := cond (clusterBinomialMeasure C.card M p) (allClustersActiveSet C.card)
    let eInvA := ∫ m, (∑ c : Fin C.card, (m c : ℝ))⁻¹ ∂ν
    let eInvSqA := ∫ m, ((∑ c : Fin C.card, (m c : ℝ)) ^ 2)⁻¹ ∂ν
    let eSqRatio := ∫ m, (∑ c : Fin C.card, (m c : ℝ) ^ 2 /
      (∑ c' : Fin C.card, (m c' : ℝ)) ^ 2) ∂ν
    (hErrUIntra : ∀ r' i x, MemLp (εuIntra r' i x) 2 P ∧ ∫ ω, εuIntra r' i x ω ∂P = 0 ∧
      ∀ j : Fin d, ∫ ω, (εuIntra r' i x ω j) ^ 2 ∂P ≤
        repairedIntraUplinkMSEBound M (p : ℝ) θbo ρ Ψ) →
    (hErrDIntra : ∀ r' i x y, MemLp (εdIntra r' i x y) 2 P ∧ ∫ ω, εdIntra r' i x y ω ∂P = 0 ∧
      ∀ j : Fin d, ∫ ω, (εdIntra r' i x y ω j) ^ 2 ∂P ≤
        repairedIntraDownlinkMSEBound M (p : ℝ) θbo ρ Ψ β chInvMean) →
    (hErrUInter : ∀ r', MemLp (εuInter r') 2 P ∧ ∫ ω, εuInter r' ω ∂P = 0 ∧
      ∀ j : Fin d, ∫ ω, (εuInter r' ω j) ^ 2 ∂P ≤
        repairedInterUplinkMSEBound C.card M (p : ℝ) θb ρ Ψ) →
    (hErrDInter : ∀ r' x y, MemLp (εdInter r' x y) 2 P ∧ ∫ ω, εdInter r' x y ω ∂P = 0 ∧
      ∀ j : Fin d, ∫ ω, (εdInter r' x y ω j) ^ 2 ∂P ≤
        repairedInterDownlinkMSEBound C.card M (p : ℝ) θb ρ Ψ β chInvMean) →
    (heInvAo : ∀ r < T, ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo) →
    (heInvSqAo : ∀ r < T, ∀ i < τ, ∀ x ∈ C,
      ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo) →
    (heInvA : ∀ r < T, ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA) →
    (heInvSqA : ∀ r < T,
      ∫ ω, ((totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqA) →
    (heSqRatio : ∀ r < T, ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio) →
    ((ProbabilityTheory.expMeasure 1).real (Ici th₁) = (p : ℝ)) ∧
    (∫ ω, ‖uplinkPowerAlloc ρ α th₁ (Y ω) (Fup ω)‖ ^ 2 ∂P = Pu) ∧
    ((∫ ω, (∫ x, Pd * σd ^ 2 * ‖x + y₀loc‖ ^ (-α) ∂ΦpDown ω) ∂P) / Pd + σn ^ 2 / Pd = β) ∧
    ((∫ ω, (ρ * (M : ℝ) * Real.expIntegralE1 th₁ *
      ∫ x, uplinkClusterSpatialFactor r₀ R α x ∂ΦpUp ω) ∂P) + σn ^ 2 = Ψ) ∧
    (chInvMean = (Real.exp (th₀ / σd ^ 2) / σd ^ 2) * Real.expIntegralE1 (th₀ / σd ^ 2) *
      annularRadialMomentFormula r₀ R α) ∧
    (let μpos := cond (binomial M p) {m : ℕ | 0 < m}
      ∫ m, ((m : ℝ) * θbo ^ 2 + θbo ^ 2 / ρ * Ψ) / (m : ℝ) ^ 2 ∂μpos ≤
        eInvSqAo * repairedIntraUplinkMSEBound M (p : ℝ) θbo ρ Ψ ∧
      ∫ m, (θbo ^ 2 * β / ρ * chInvMean * (ρ * (m : ℝ) + Ψ)) / (m : ℝ) ^ 2 ∂μpos ≤
        eInvSqAo * repairedIntraDownlinkMSEBound M (p : ℝ) θbo ρ Ψ β chInvMean) ∧
    (let Atot : (Fin C.card → ℕ) → ℝ := fun m ↦ ∑ c : Fin C.card, (m c : ℝ)
      ∫ m, (Atot m * θb ^ 2 + (C.card : ℝ) * (θb ^ 2 / ρ * Ψ)) / (Atot m) ^ 2 ∂ν ≤
        eInvSqA * repairedInterUplinkMSEBound C.card M (p : ℝ) θb ρ Ψ ∧
      ∫ m, (θb ^ 2 * β / ρ * chInvMean * (ρ * Atot m + (C.card : ℝ) * Ψ)) / (Atot m) ^ 2 ∂ν ≤
        eInvSqA * repairedInterDownlinkMSEBound C.card M (p : ℝ) θb ρ Ψ β chInvMean) ∧
    (let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    ∫ ω, (F (w T o y₀ ω) - FStar) ∂P ≤
      (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F wInit - FStar) +
      (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) / (μ * ((τ : ℝ) + (γ : ℝ)) * δ) *
        multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu
          vd) ∧
    totalLatency T τ γ tBH (broadcastLatency d W) (computeLatency c Nb f) =
      (T : ℝ) * (tBH + 2 * ((d : ℝ) / W) + (γ : ℝ) * (c * Nb / f) +
        (τ : ℝ) * (c * Nb / f + 2 * ((d : ℝ) / W))) := by
  intro p ρ β Ψ chInvMean vuo vdo vu vd eInvAo eInvSqAo ν eInvA eInvSqA eSqRatio
    hErrUIntra hErrDIntra hErrUInter hErrDInter heInvAo heInvSqAo heInvA heInvSqA heSqRatio
  have hα2 : -2 < α := by linarith
  have hpReal : (ProbabilityTheory.expMeasure 1).real (Ici th₁) = (p : ℝ) :=
    expMeasure_one_real_Ici hth₁.le
  have hp0 : 0 < (p : ℝ) := Real.exp_pos (-th₁)
  have hp1 : (p : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    rw [optimalPowerParam_def]
    have h1 : 0 < 2 + α := by linarith
    have h2 : 0 < R ^ 2 - r₀ ^ 2 := by nlinarith
    have h3 : 0 < Real.expIntegralE1 th₁ := Real.expIntegralE1_pos hth₁
    have h4 : 0 < R ^ (α + 2) - r₀ ^ (α + 2) :=
      sub_pos.mpr (Real.rpow_lt_rpow hr₀.le hrR (by linarith))
    positivity
  have hβ : 0 ≤ β := by
    dsimp only [β]
    rw [downlinkBeta_apply]
    have hα0 : 0 < α - 2 := sub_pos.mpr hα
    have hrα : 0 < r₀ ^ (α - 2) := Real.rpow_pos_of_pos hr₀ (α - 2)
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  have hPower : ∫ ω, ‖uplinkPowerAlloc ρ α th₁ (Y ω) (Fup ω)‖ ^ 2 ∂P = Pu :=
    expected_uplinkPowerAlloc_sq_optimalPowerParam hY hFup hY_law hFup_law hindYF hPu.le hth₁ hr₀
      hrR hα2
  have hBeta :
      (∫ ω, (∫ x, Pd * σd ^ 2 * ‖x + y₀loc‖ ^ (-α) ∂ΦpDown ω) ∂P) / Pd + σn ^ 2 / Pd = β :=
    downlinkBeta_eq_campbell_plus_noise y₀loc hlamP hPd hr₀ hα hΦDown
  have hPsi :
      (∫ ω, (ρ * (M : ℝ) * Real.expIntegralE1 th₁ *
        ∫ x, uplinkClusterSpatialFactor r₀ R α x ∂ΦpUp ω) ∂P) + σn ^ 2 = Ψ :=
    campbell_uplink_interference_add_noise M hlamP hr₀ hrR hα hΦUp
  have hCh : chInvMean = (Real.exp (th₀ / σd ^ 2) / σd ^ 2) * Real.expIntegralE1 (th₀ / σd ^ 2) *
      annularRadialMomentFormula r₀ R α := by
    dsimp only [chInvMean]
    rw [cond_integral_inv_expMeasure_inv_sq_Ioi hσd hth₀,
      integral_rpow_norm_annulusUniformMeasure hr₀ hrR hα2]
  have hchNonneg : 0 ≤ chInvMean := by
    rw [hCh]
    have h1 := Real.exp_pos (th₀ / σd ^ 2)
    have h2 := Real.expIntegralE1_pos (div_pos hth₀ (sq_pos_of_pos hσd))
    have h3 := annularRadialMomentFormula_pos hr₀.le hrR hα2
    positivity
  have hIntraMSE := cond_binomial_repaired_mse_bounds (θbo := θbo) (Ψ := Ψ) hM hp0 hp1 hρ hβ
    hchNonneg
  have hInterMSE := cond_clusterBinomial_repaired_mse_bounds (θb := θb) (Ψ := Ψ)
    (Finset.card_pos.mpr hC) hM hp0 hp1 hρ hβ hchNonneg
  have hVuo : 0 ≤ vuo := by
    dsimp only [vuo]
    have h0 := (hErrUIntra 0 0 o).1
    have hSum : 0 ≤ ∫ ω, ‖εuIntra 0 0 o ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact hSum.trans (integral_norm_sq_le_dim_mul h0 (hErrUIntra 0 0 o).2.2)
  have hVdo : 0 ≤ vdo := by
    dsimp only [vdo]
    have hSum : 0 ≤ ∫ ω, ‖εdIntra 0 0 o y₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact hSum.trans (integral_norm_sq_le_dim_mul (hErrDIntra 0 0 o y₀).1
      (hErrDIntra 0 0 o y₀).2.2)
  have hVu : 0 ≤ vu := by
    dsimp only [vu]
    have hSum : 0 ≤ ∫ ω, ‖εuInter 0 ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact hSum.trans (integral_norm_sq_le_dim_mul (hErrUInter 0).1 (hErrUInter 0).2.2)
  have hVd : 0 ≤ vd := by
    dsimp only [vd]
    have hSum : 0 ≤ ∫ ω, ‖εdInter 0 o y₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact hSum.trans (integral_norm_sq_le_dim_mul (hErrDInter 0 o y₀).1 (hErrDInter 0 o y₀).2.2)
  have hConv := multiAirFed_convergence hC μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hPL hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar
    (fun r' i x ↦ ⟨(hErrUIntra r' i x).1, (hErrUIntra r' i x).2.1,
      integral_norm_sq_le_dim_mul (hErrUIntra r' i x).1 (hErrUIntra r' i x).2.2⟩)
    (fun r' i x y ↦ ⟨(hErrDIntra r' i x y).1, (hErrDIntra r' i x y).2.1,
      integral_norm_sq_le_dim_mul (hErrDIntra r' i x y).1 (hErrDIntra r' i x y).2.2⟩)
    (fun r' ↦ ⟨(hErrUInter r').1, (hErrUInter r').2.1,
      integral_norm_sq_le_dim_mul (hErrUInter r').1 (hErrUInter r').2.2⟩)
    (fun r' x y ↦ ⟨(hErrDInter r' x y).1, (hErrDInter r' x y).2.1,
      integral_norm_sq_le_dim_mul (hErrDInter r' x y).1 (hErrDInter r' x y).2.2⟩)
    T o ho y₀ hAIntraNE hAInterNE heInvAo heInvSqAo heInvA heInvSqA heSqRatio hμ0 hContrPos
    hContrLe hStepIntra hStepLocal
  refine ⟨hpReal, hPower, hBeta, hPsi, hCh, hIntraMSE, hInterMSE, hConv, ?_⟩
  simp [totalLatency_apply, broadcastLatency_apply, computeLatency_apply]

/-! ### Formalized Section V Design Insights (Remarks 1–9) -/

/-- Closed-form Theorem 1 optimality-gap upper bound `(1 - c)^T * initGap + (1 - (1 - c)^T) / c * E`
as a function of global rounds `T`. -/
noncomputable def theorem1GapBound (initGap E c : ℝ) (T : ℕ) : ℝ :=
  (1 - c) ^ T * initGap + (1 - (1 - c) ^ T) / c * E

@[simp]
theorem theorem1GapBound_apply (initGap E c : ℝ) (T : ℕ) :
    theorem1GapBound initGap E c T =
      (1 - c) ^ T * initGap + (1 - (1 - c) ^ T) / c * E := by rfl

/-- Remark 1(a): When `0 ≤ 1 - c ≤ 1` and `0 ≤ initGap`, the initial-gap term `(1 - c)^T * initGap`
decreases monotonically with global round count `T`. -/
theorem remark1_first_term_antitone {initGap c : ℝ} (h0 : 0 ≤ 1 - c) (h1 : 1 - c ≤ 1)
    (hg : 0 ≤ initGap) :
    Antitone (fun T : ℕ ↦ (1 - c) ^ T * initGap) := by
  intro T₁ T₂ hT
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hT) hg

/-- Remark 1(b): When `0 < c < 2` (`|1 - c| < 1`), the initial-gap term `(1 - c)^T * initGap`
vanishes exponentially as `T → ∞`. -/
theorem remark1_first_term_tendsto_zero (initGap : ℝ) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    Tendsto (fun T : ℕ ↦ (1 - c) ^ T * initGap) atTop (nhds 0) := by
  have h1c : |1 - c| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1c).mul_const initGap

/-- Remark 1(c): When `0 < c ≤ 1` and `0 ≤ E`, the accumulated error term `(1 - (1 - c)^T)/c * E`
increases monotonically with `T` and remains bounded above by the steady-state floor `E / c`. -/
theorem remark1_error_term_monotone {E c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hE : 0 ≤ E) :
    Monotone (fun T : ℕ ↦ (1 - (1 - c) ^ T) / c * E) ∧
    ∀ T : ℕ, (1 - (1 - c) ^ T) / c * E ≤ E / c := by
  refine ⟨fun T₁ T₂ hT ↦ ?_, fun T ↦ ?_⟩
  · have hpow : (1 - c) ^ T₂ ≤ (1 - c) ^ T₁ :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hT
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc0.le) hE
  · have hpow : 0 ≤ (1 - c) ^ T := pow_nonneg (by linarith) T
    calc (1 - (1 - c) ^ T) / c * E ≤ (1 / c) * E :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc0.le) hE
      _ = E / c := by ring

/-- Remark 1(d): When `0 < c < 2`, the accumulated error term converges to `E / c` as `T → ∞`. -/
theorem remark1_error_term_tendsto_floor (E : ℝ) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    Tendsto (fun T : ℕ ↦ (1 - (1 - c) ^ T) / c * E) atTop (nhds (E / c)) := by
  have h1c : |1 - c| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [show E / c = ((1 - (0 : ℝ)) / c) * E by ring]
  exact ((tendsto_const_nhds (x := (1 : ℝ)).sub
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1c)).div_const c).mul_const E

/-- Remark 1(e): Combining parts (b) and (d), `theorem1GapBound initGap E c T → E / c` as
`T → ∞` whenever `0 < c < 2`. -/
theorem remark1_theorem1GapBound_tendsto (initGap E : ℝ) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    Tendsto (theorem1GapBound initGap E c) atTop (nhds (E / c)) := by
  have hEq : theorem1GapBound initGap E c =
      fun T : ℕ ↦ (1 - c) ^ T * initGap + (1 - (1 - c) ^ T) / c * E :=
    funext (theorem1GapBound_apply initGap E c)
  rw [hEq]
  simpa only [zero_add] using
    (remark1_first_term_tendsto_zero initGap hc0 hc2).add
      (remark1_error_term_tendsto_floor E hc0 hc2)

/-- Remark 2(a): The uplink threshold product `t ↦ Real.exp (-t) * Real.expIntegralE1 t` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_exp_neg_mul_expIntegralE1 :
    StrictAntiOn (fun t : ℝ ↦ Real.exp (-t) * Real.expIntegralE1 t) (Ioi 0) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.expIntegralE1 t
  have hDeriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt f (-(Real.exp (-t) * (Real.expIntegralE1 t + Real.exp (-t) / t))) t :=
    fun t (ht : 0 < t) ↦ by
      have hExp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa only [neg_one_mul, mul_neg, mul_one] using (hasDerivAt_neg t).exp
      have hE1 := Real.hasDerivAt_expIntegralE1 ht
      exact (hExp.mul hE1).congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun t ht ↦ ?_
  · exact continuousOn_of_forall_continuousAt fun t (ht : t ∈ Ioi 0) ↦
      (hDeriv t ht).continuousAt
  · rw [isOpen_Ioi.interior_eq] at ht
    rw [(hDeriv t ht).deriv]
    have hExpPos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hE1Pos : 0 < Real.expIntegralE1 t := Real.expIntegralE1_pos ht
    have hDivPos : 0 < Real.exp (-t) / t := div_pos hExpPos ht
    linarith [mul_pos hExpPos (add_pos hE1Pos hDivPos)]

private lemma cond_binomial_inv_moment_eq_ratio {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    let x : ℝ := (p : ℝ) / (1 - (p : ℝ))
    ∫ m, (m : ℝ)⁻¹ ∂(cond (binomial M p) {m : ℕ | 0 < m}) =
      (∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (m : ℝ)⁻¹ * x ^ m) /
        (∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * x ^ m) := by
  intro x
  rw [cond_binomial_inv_moment hM hp0 hp1]
  have hq : 1 - (p : ℝ) ≠ 0 := by linarith
  have hBin := add_pow (p : ℝ) (1 - (p : ℝ)) M
  have h1 : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
  rw [h1, one_pow, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)] at hBin
  have hZero : (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ (M - 0) * (M.choose 0 : ℝ) = (1 - (p : ℝ)) ^ M := by
    simp
  have hTail : ∑ m ∈ Finset.Ico 1 (M + 1),
      (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m) * (M.choose m : ℝ) =
      (1 - (p : ℝ)) ^ M * ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * x ^ m := by
    rw [show Finset.Ico 1 (M + 1) = Finset.Icc 1 M from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hx : x ^ m = (p : ℝ) ^ m / (1 - (p : ℝ)) ^ m := div_pow _ _ m
    have hpow : (1 - (p : ℝ)) ^ M = (1 - (p : ℝ)) ^ (M - m) * (1 - (p : ℝ)) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm1]
    rw [hx, hpow]
    field_simp [hq]
  rw [hZero, hTail] at hBin
  have hDen : 1 - (1 - (p : ℝ)) ^ M =
      (1 - (p : ℝ)) ^ M * ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * x ^ m := by linarith
  change (1 - (p : ℝ)) ^ M / (1 - (1 - (p : ℝ)) ^ M) *
      ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (m : ℝ)⁻¹ * x ^ m =
    (∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * (m : ℝ)⁻¹ * x ^ m) /
      ∑ m ∈ Finset.Icc 1 M, (M.choose m : ℝ) * x ^ m
  rw [hDen, div_mul_eq_mul_div, mul_div_mul_left _ _ (pow_ne_zero M hq)]

/-- Remark 2(b): Empty-cluster outage probability `(1 - Real.exp (-t)) ^ M` (`1 ≤ M`) is strictly
increasing on `(0, ∞)`, and for every `2 ≤ M` the conditional inverse active-device expectation
`E[1 / |A^o| | |A^o| > 0]` with `p = exp(-t)` is strictly increasing on `(0, ∞)`. -/
theorem remark2_binomial_inv_moment_strictMono (M : ℕ) (hM : 1 ≤ M) :
    StrictMonoOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ M) (Ioi 0) ∧
    (2 ≤ M → StrictMonoOn (fun t : ℝ ↦
      let p : unitInterval := ⟨min 1 (Real.exp (-t)), le_min zero_le_one (Real.exp_pos _).le,
        min_le_left _ _⟩
      ∫ m, (m : ℝ)⁻¹ ∂(cond (binomial M p) {m : ℕ | 0 < m})) (Ioi 0)) := by
  refine ⟨fun t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt ↦ ?_,
    fun hM2 t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt ↦ ?_⟩
  · have hExp : Real.exp (-t₂) < Real.exp (-t₁) := Real.exp_lt_exp.mpr (by linarith)
    have h1 : 0 ≤ 1 - Real.exp (-t₁) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t₁ ≤ 0)]
    have h2 : 1 - Real.exp (-t₁) < 1 - Real.exp (-t₂) := by linarith
    exact pow_lt_pow_left₀ h2 h1 (by omega)
  · let p₁ : unitInterval := ⟨Real.exp (-t₁), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (by linarith)⟩
    let p₂ : unitInterval := ⟨Real.exp (-t₂), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (by linarith)⟩
    have hp₁0 : 0 < (p₁ : ℝ) := Real.exp_pos (-t₁)
    have hp₁1 : (p₁ : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hp₂0 : 0 < (p₂ : ℝ) := Real.exp_pos (-t₂)
    have hp₂1 : (p₂ : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hp₁Eq : (⟨min 1 (Real.exp (-t₁)), le_min zero_le_one (Real.exp_pos _).le,
        min_le_left _ _⟩ : unitInterval) = p₁ := by
      ext; exact min_eq_right (Real.exp_le_one_iff.mpr (by linarith))
    have hp₂Eq : (⟨min 1 (Real.exp (-t₂)), le_min zero_le_one (Real.exp_pos _).le,
        min_le_left _ _⟩ : unitInterval) = p₂ := by
      ext; exact min_eq_right (Real.exp_le_one_iff.mpr (by linarith))
    dsimp only
    rw [hp₁Eq, hp₂Eq, cond_binomial_inv_moment_eq_ratio hM hp₁0 hp₁1,
      cond_binomial_inv_moment_eq_ratio hM hp₂0 hp₂1]
    set x₁ : ℝ := (p₁ : ℝ) / (1 - (p₁ : ℝ))
    set x₂ : ℝ := (p₂ : ℝ) / (1 - (p₂ : ℝ))
    have hx₂Pos : 0 < x₂ := div_pos hp₂0 (by linarith)
    have hx₁Pos : 0 < x₁ := div_pos hp₁0 (by linarith)
    have hp21 : (p₂ : ℝ) < (p₁ : ℝ) := Real.exp_lt_exp.mpr (by linarith)
    have hx21 : x₂ < x₁ := by
      dsimp only [x₁, x₂]
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    let s : Finset ℕ := Finset.Icc 1 M
    let w : ℕ → ℝ := fun m ↦ (M.choose m : ℝ)
    let a : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹
    let N : ℝ → ℝ := fun x ↦ ∑ m ∈ s, w m * a m * x ^ m
    let D : ℝ → ℝ := fun x ↦ ∑ m ∈ s, w m * x ^ m
    have hD1 : 0 < D x₁ := Finset.sum_pos (fun m hm ↦
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hm).2)) (pow_pos hx₁Pos m))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    have hD2 : 0 < D x₂ := Finset.sum_pos (fun m hm ↦
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hm).2)) (pow_pos hx₂Pos m))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    change N x₁ / D x₁ < N x₂ / D x₂
    rw [div_lt_div_iff₀ hD1 hD2]
    have hId : 2 * (N x₁ * D x₂ - N x₂ * D x₁) =
        ∑ m ∈ s, ∑ k ∈ s, w m * w k * (a m - a k) * (x₁ ^ m * x₂ ^ k - x₂ ^ m * x₁ ^ k) := by
      have h1 : N x₁ * D x₂ = ∑ m ∈ s, ∑ k ∈ s, w m * w k * a m * (x₁ ^ m * x₂ ^ k) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : N x₂ * D x₁ = ∑ m ∈ s, ∑ k ∈ s, w m * w k * a m * (x₂ ^ m * x₁ ^ k) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h3 : ∑ m ∈ s, ∑ k ∈ s, w m * w k * a k * (x₁ ^ m * x₂ ^ k) = N x₂ * D x₁ := by
        rw [Finset.sum_comm]; rw [h2]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      have h4 : ∑ m ∈ s, ∑ k ∈ s, w m * w k * a k * (x₂ ^ m * x₁ ^ k) = N x₁ * D x₂ := by
        rw [Finset.sum_comm]; rw [h1]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      have hSplit :
          (∑ m ∈ s, ∑ k ∈ s, w m * w k * (a m - a k) * (x₁ ^ m * x₂ ^ k - x₂ ^ m * x₁ ^ k)) =
          (∑ m ∈ s, ∑ k ∈ s, w m * w k * a m * (x₁ ^ m * x₂ ^ k)) -
          (∑ m ∈ s, ∑ k ∈ s, w m * w k * a m * (x₂ ^ m * x₁ ^ k)) -
          (∑ m ∈ s, ∑ k ∈ s, w m * w k * a k * (x₁ ^ m * x₂ ^ k)) +
          (∑ m ∈ s, ∑ k ∈ s, w m * w k * a k * (x₂ ^ m * x₁ ^ k)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hTerm : ∀ m ∈ s, ∀ k ∈ s,
        w m * w k * (a m - a k) * (x₁ ^ m * x₂ ^ k - x₂ ^ m * x₁ ^ k) ≤ 0 := fun m hm k hk ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hw0 : 0 ≤ w m * w k := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rcases lt_trichotomy m k with hmk | rfl | hkm
      · have ha : 0 < a m - a k := sub_pos.mpr
          ((inv_lt_inv₀ (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hm1)).mpr (by exact_mod_cast hmk))
        have hx : x₁ ^ m * x₂ ^ k - x₂ ^ m * x₁ ^ k < 0 := by
          have hpow : x₁ ^ m / x₂ ^ m < x₁ ^ k / x₂ ^ k := by
            rw [← div_pow, ← div_pow]
            exact pow_lt_pow_right₀ ((one_lt_div hx₂Pos).mpr hx21) hmk
          rw [div_lt_div_iff₀ (pow_pos hx₂Pos m) (pow_pos hx₂Pos k)] at hpow
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw0 ha.le) hx.le
      · simp
      · have ha : a m - a k < 0 := sub_neg.mpr
          ((inv_lt_inv₀ (Nat.cast_pos.mpr hm1) (Nat.cast_pos.mpr hk1)).mpr (by exact_mod_cast hkm))
        have hx : 0 < x₁ ^ m * x₂ ^ k - x₂ ^ m * x₁ ^ k := by
          have hpow : x₁ ^ k / x₂ ^ k < x₁ ^ m / x₂ ^ m := by
            rw [← div_pow, ← div_pow]
            exact pow_lt_pow_right₀ ((one_lt_div hx₂Pos).mpr hx21) hkm
          rw [div_lt_div_iff₀ (pow_pos hx₂Pos k) (pow_pos hx₂Pos m)] at hpow
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw0 ha.le) hx.le
    have h12 : w 1 * w 2 * (a 1 - a 2) * (x₁ ^ 1 * x₂ ^ 2 - x₂ ^ 1 * x₁ ^ 2) < 0 := by
      have hw1 : 0 < w 1 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hw2 : 0 < w 2 := Nat.cast_pos.mpr (Nat.choose_pos hM2)
      have ha : 0 < a 1 - a 2 := by dsimp [a]; norm_num
      have hx : x₁ ^ 1 * x₂ ^ 2 - x₂ ^ 1 * x₁ ^ 2 < 0 := by
        calc x₁ ^ 1 * x₂ ^ 2 - x₂ ^ 1 * x₁ ^ 2 = x₁ * x₂ * (x₂ - x₁) := by ring
          _ < 0 := mul_neg_of_pos_of_neg (mul_pos hx₁Pos hx₂Pos) (sub_neg.mpr hx21)
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hw1 hw2) ha) hx
    have hSumNeg :
        (∑ m ∈ s, ∑ k ∈ s, w m * w k * (a m - a k) * (x₁ ^ m * x₂ ^ k - x₂ ^ m * x₁ ^ k)) < 0 := by
      have hSub : -(∑ k ∈ s, w 1 * w k * (a 1 - a k) * (x₁ ^ 1 * x₂ ^ k - x₂ ^ 1 * x₁ ^ k)) ≤
          ∑ m ∈ s, -(∑ k ∈ s, w m * w k * (a m - a k) *
            (x₁ ^ m * x₂ ^ k - x₂ ^ m * x₁ ^ k)) :=
        Finset.single_le_sum (fun m hm ↦ neg_nonneg.mpr (Finset.sum_nonpos fun k hk ↦
          hTerm m hm k hk)) (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)
      have hSub2 : -(w 1 * w 2 * (a 1 - a 2) * (x₁ ^ 1 * x₂ ^ 2 - x₂ ^ 1 * x₁ ^ 2)) ≤
          ∑ k ∈ s, -(w 1 * w k * (a 1 - a k) * (x₁ ^ 1 * x₂ ^ k - x₂ ^ 1 * x₁ ^ k)) :=
        Finset.single_le_sum (fun k hk ↦ neg_nonneg.mpr
          (hTerm 1 (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) k hk)) (Finset.mem_Icc.mpr ⟨by omega, hM2⟩)
      rw [Finset.sum_neg_distrib] at hSub hSub2
      linarith
    linarith

/-- Remark 3: Polynomial degree comparison of the error scaling weights in `(μ, τ)`:
intra-cluster `vuo` and `vdo` weights scale as `O(μ^3 * τ^2)`, inter-cluster uplink weight
`(L / 2) * eInvSqA` inside `multiAirFedErrorBracket` is independent of `(μ, τ)`, and inter-cluster
downlink weight scales linearly in `μ * (τ + γ)` (dominated at large `τ`). -/
theorem remark3_error_scaling_mu_tau {L μ eInvAo eInvSqAo eInvA eInvSqA eSqRatio : ℝ}
    {τ γ : ℕ} (hL : 0 < L) (hμ : 0 < μ) (hτ : 2 ≤ τ)
    (heSq : 0 < eInvSqAo) (heInvSqA : 0 ≤ eInvSqA) (heA : 0 ≤ eInvA) (heR : 0 ≤ eSqRatio) :
    (L ^ 2 / 4 * eInvSqAo * μ ^ 3 * (τ : ℝ) ^ 2 ≤
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eSqRatio)) ∧
    (L ^ 2 / 4 * eInvSqAo * μ ^ 3 * (τ : ℝ) ^ 2 ≤
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eInvA)) ∧
    (∀ μ₁ : ℝ, ∀ τ₁ : ℕ,
      multiAirFedErrorBracket L μ₁ τ₁ γ 0 1 eInvAo eInvSqAo eInvA eInvSqA eSqRatio 0 0 1 0 =
        L / 2 * eInvSqA) ∧
    (0 ≤ eInvSqA * (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L)) ∧
    Tendsto (fun k : ℕ ↦
      (eInvSqAo * (L ^ 2 * μ ^ 3 * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 +
        ((k + 2 : ℕ) : ℝ) * (γ : ℝ)))) /
      (2 * L ^ 2 * μ * (((k + 2 : ℕ) : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L))
      atTop atTop := by
  have hτ2 : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hHalf : (τ : ℝ) ^ 2 / 4 ≤ (τ : ℝ) * ((τ : ℝ) - 1) / 2 := by nlinarith
  have hMain : L ^ 2 / 4 * eInvSqAo * μ ^ 3 * (τ : ℝ) ^ 2 ≤
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2)) := by
    nlinarith [mul_le_mul_of_nonneg_left hHalf (by positivity : 0 ≤ eInvSqAo * (L ^ 2 * μ ^ 3))]
  refine ⟨?_, ?_, ?_, by positivity, ?_⟩
  · have hNonneg : 0 ≤ eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eSqRatio) := by positivity
    linarith
  · have hNonneg : 0 ≤ eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eInvA) := by positivity
    linarith
  · intro μ₁ τ₁
    simp [multiAirFedErrorBracket_apply]
  · have hDenPos : ∀ k : ℕ,
        0 < 2 * L ^ 2 * μ * (((k + 2 : ℕ) : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L :=
      fun k ↦ by positivity
    let c₀ : ℝ := eInvSqAo * L ^ 2 * μ ^ 3 / 4
    let d₀ : ℝ := 2 * L ^ 2 * μ + 3 / 2 * L * eInvA + 5 / 2 * L + 2 * L ^ 2 * μ * (γ : ℝ)
    have hc₀ : 0 < c₀ := by positivity
    have hd₀ : 0 < d₀ := by positivity
    have hLin : Tendsto (fun k : ℕ ↦ (c₀ / d₀) * ((k + 2 : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hc₀ hd₀)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
    refine tendsto_atTop_mono (fun k ↦ ?_) hLin
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have hNum : c₀ * (((k + 2 : ℕ) : ℝ) ^ 2) ≤
        eInvSqAo * (L ^ 2 * μ ^ 3 * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 +
          ((k + 2 : ℕ) : ℝ) * (γ : ℝ))) := by
      have hHalf : ((k + 2 : ℕ) : ℝ) ^ 2 / 4 ≤
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 := by nlinarith
      have h1 : c₀ * ((k + 2 : ℕ) : ℝ) ^ 2 =
          eInvSqAo * (L ^ 2 * μ ^ 3 * (((k + 2 : ℕ) : ℝ) ^ 2 / 4)) := by
        dsimp only [c₀]; ring
      have h2 : eInvSqAo * (L ^ 2 * μ ^ 3 * (((k + 2 : ℕ) : ℝ) ^ 2 / 4)) ≤
          eInvSqAo * (L ^ 2 * μ ^ 3 * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2)) := by
        gcongr
      have h3 : 0 ≤ eInvSqAo * (L ^ 2 * μ ^ 3 * (((k + 2 : ℕ) : ℝ) * (γ : ℝ))) := by positivity
      nlinarith
    have hDen : 2 * L ^ 2 * μ * (((k + 2 : ℕ) : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L ≤
        d₀ * ((k + 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by linarith
      dsimp only [d₀]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 3 / 2 * L * eInvA + 5 / 2 * L +
        2 * L ^ 2 * μ * (γ : ℝ)) (by linarith : 0 ≤ ((k + 2 : ℕ) : ℝ) - 1)]
    calc (c₀ / d₀) * ((k + 2 : ℕ) : ℝ)
      _ = (c₀ * ((k + 2 : ℕ) : ℝ) ^ 2) / (d₀ * ((k + 2 : ℕ) : ℝ)) := by
          field_simp [hd₀.ne', (by linarith : ((k + 2 : ℕ) : ℝ) ≠ 0)]
      _ ≤ (eInvSqAo * (L ^ 2 * μ ^ 3 * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 +
            ((k + 2 : ℕ) : ℝ) * (γ : ℝ)))) /
            (2 * L ^ 2 * μ * (((k + 2 : ℕ) : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) :=
          div_le_div₀ ((mul_nonneg hc₀.le (sq_nonneg _)).trans hNum) hNum (hDenPos k) hDen

/-- Remark 4: Setting `μ = κ / (τ + γ)` freezes the per-round contraction factor `(1 - κ * δ)^T`
and bounds all gradient-variance and intra-cluster terms in `multiAirFedErrorBracket` by
`C₁ / (τ + γ)` plus the `τ, γ`-invariant inter-cluster constant. -/
theorem remark4_step_size_inverse_local_steps {L κ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio
    vuo vdo vu vd δ : ℝ} {τ γ : ℕ} (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hB : 0 < B)
    (he1 : 0 ≤ eInvAo) (he2 : 0 ≤ eInvSqAo) (he3 : 0 ≤ eInvA)
    (he5 : 0 ≤ eSqRatio) (hv1 : 0 ≤ vuo) (hv2 : 0 ≤ vdo) (hTG : 1 ≤ τ + γ) :
    let m : ℝ := (τ : ℝ) + (γ : ℝ)
    let μ := κ / m
    μ * m * δ = κ * δ ∧
    multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu vd ≤
      (L / 2 * eInvSqA * vu + eInvSqA * (2 * L ^ 2 * κ + 3 / 2 * L * eInvA + 5 / 2 * L) * vd) +
      ((L ^ 2 * κ ^ 3 * (σ ^ 2 / B) * (eInvAo + 1) +
        L * κ ^ 2 * (σ ^ 2 / B) * (eInvAo * eSqRatio + eInvA) +
        eInvSqAo * (L ^ 2 * κ ^ 3 + L * κ ^ 2 * eSqRatio) * vuo +
        eInvSqAo * (L ^ 2 * κ ^ 3 + L * κ ^ 2 * eInvA) * vdo) / m) := by
  intro m μ
  have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast hTG
  have hmPos : 0 < m := by linarith
  have hmNe : m ≠ 0 := hmPos.ne'
  refine ⟨by dsimp only [μ]; field_simp [hmNe], ?_⟩
  have hτLe : (τ : ℝ) ≤ m := le_add_of_nonneg_right (Nat.cast_nonneg γ)
  have hγLe : (γ : ℝ) ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg τ)
  have hQuad1 : (τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ) ≤ m ^ 2 := by
    have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
    have hγ0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
    have hmEq : m = (τ : ℝ) + (γ : ℝ) := rfl
    nlinarith
  have hQuad2 : (γ : ℝ) * ((γ : ℝ) - 1) / 2 ≤ m ^ 2 := by
    have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
    have hγ0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
    have hmEq : m = (τ : ℝ) + (γ : ℝ) := rfl
    nlinarith
  have hvar : 0 ≤ σ ^ 2 / B := div_nonneg (sq_nonneg σ) hB.le
  have hPow1 : μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) ≤ κ ^ 3 / m := by
    calc μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))
      _ ≤ μ ^ 3 * m ^ 2 := mul_le_mul_of_nonneg_left hQuad1 (by positivity)
      _ = κ ^ 3 / m := by dsimp only [μ]; field_simp [hmNe]
  have hPow2 : μ ^ 3 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) ≤ κ ^ 3 / m := by
    calc μ ^ 3 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2)
      _ ≤ μ ^ 3 * m ^ 2 := mul_le_mul_of_nonneg_left hQuad2 (by positivity)
      _ = κ ^ 3 / m := by dsimp only [μ]; field_simp [hmNe]
  have hPow3 : μ ^ 2 * (τ : ℝ) ≤ κ ^ 2 / m := by
    calc μ ^ 2 * (τ : ℝ) ≤ μ ^ 2 * m := mul_le_mul_of_nonneg_left hτLe (by positivity)
      _ = κ ^ 2 / m := by dsimp only [μ]; field_simp [hmNe]
  have hPow4 : μ ^ 2 * (γ : ℝ) ≤ κ ^ 2 / m := by
    calc μ ^ 2 * (γ : ℝ) ≤ μ ^ 2 * m := mul_le_mul_of_nonneg_left hγLe (by positivity)
      _ = κ ^ 2 / m := by dsimp only [μ]; field_simp [hmNe]
  have hLinear : μ * m = κ := by dsimp only [μ]; field_simp [hmNe]
  rw [multiAirFedErrorBracket_apply]
  have hτg : (τ : ℝ) + (γ : ℝ) = m := rfl
  have hTerm1 : L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 +
      (τ : ℝ) * (γ : ℝ)) * eInvAo ≤ L ^ 2 * (σ ^ 2 / B) * eInvAo * (κ ^ 3 / m) := by
    calc L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) * eInvAo
      _ = (L ^ 2 * (σ ^ 2 / B) * eInvAo) *
            (μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))) := by ring
      _ ≤ (L ^ 2 * (σ ^ 2 / B) * eInvAo) * (κ ^ 3 / m) :=
          mul_le_mul_of_nonneg_left hPow1 (by positivity)
  have hTerm2 : L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio ≤
      L * (σ ^ 2 / B) * eInvAo * eSqRatio * (κ ^ 2 / m) := by
    calc L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio
      _ = (L * (σ ^ 2 / B) * eInvAo * eSqRatio) * (μ ^ 2 * (τ : ℝ)) := by ring
      _ ≤ (L * (σ ^ 2 / B) * eInvAo * eSqRatio) * (κ ^ 2 / m) :=
          mul_le_mul_of_nonneg_left hPow3 (by positivity)
  have hTerm3 : L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) ≤
      L ^ 2 * (σ ^ 2 / B) * (κ ^ 3 / m) := by
    calc L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2)
      _ = (L ^ 2 * (σ ^ 2 / B)) * (μ ^ 3 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2)) := by ring
      _ ≤ (L ^ 2 * (σ ^ 2 / B)) * (κ ^ 3 / m) := mul_le_mul_of_nonneg_left hPow2 (by positivity)
  have hTerm4 : L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA ≤
      L * (σ ^ 2 / B) * eInvA * (κ ^ 2 / m) := by
    calc L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA
      _ = (L * (σ ^ 2 / B) * eInvA) * (μ ^ 2 * (γ : ℝ)) := by ring
      _ ≤ (L * (σ ^ 2 / B) * eInvA) * (κ ^ 2 / m) :=
          mul_le_mul_of_nonneg_left hPow4 (by positivity)
  have hTerm5 : eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
      L * μ ^ 2 * (τ : ℝ) * eSqRatio) * vuo ≤
      eInvSqAo * (L ^ 2 * (κ ^ 3 / m) + L * eSqRatio * (κ ^ 2 / m)) * vuo := by
    have hA : L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) ≤
        L ^ 2 * (κ ^ 3 / m) := by
      calc L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))
        _ = L ^ 2 * (μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))) := by ring
        _ ≤ L ^ 2 * (κ ^ 3 / m) := mul_le_mul_of_nonneg_left hPow1 (sq_nonneg L)
    have hB' : L * μ ^ 2 * (τ : ℝ) * eSqRatio ≤ L * eSqRatio * (κ ^ 2 / m) := by
      calc L * μ ^ 2 * (τ : ℝ) * eSqRatio
        _ = (L * eSqRatio) * (μ ^ 2 * (τ : ℝ)) := by ring
        _ ≤ (L * eSqRatio) * (κ ^ 2 / m) := mul_le_mul_of_nonneg_left hPow3 (mul_nonneg hL he5)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hA hB') he2) hv1
  have hTerm6 : eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
      L * μ ^ 2 * (τ : ℝ) * eInvA) * vdo ≤
      eInvSqAo * (L ^ 2 * (κ ^ 3 / m) + L * eInvA * (κ ^ 2 / m)) * vdo := by
    have hA : L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) ≤
        L ^ 2 * (κ ^ 3 / m) := by
      calc L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))
        _ = L ^ 2 * (μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ))) := by ring
        _ ≤ L ^ 2 * (κ ^ 3 / m) := mul_le_mul_of_nonneg_left hPow1 (sq_nonneg L)
    have hB' : L * μ ^ 2 * (τ : ℝ) * eInvA ≤ L * eInvA * (κ ^ 2 / m) := by
      calc L * μ ^ 2 * (τ : ℝ) * eInvA
        _ = (L * eInvA) * (μ ^ 2 * (τ : ℝ)) := by ring
        _ ≤ (L * eInvA) * (κ ^ 2 / m) := mul_le_mul_of_nonneg_left hPow3 (mul_nonneg hL he3)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hA hB') he2) hv2
  have hTerm8 : eInvSqA * (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA +
      5 / 2 * L) * vd =
      eInvSqA * (2 * L ^ 2 * κ + 3 / 2 * L * eInvA + 5 / 2 * L) * vd := by
    rw [hτg, show 2 * L ^ 2 * μ * m = 2 * L ^ 2 * (μ * m) by ring, hLinear]
  have hSum := add_le_add (add_le_add (add_le_add hTerm1 hTerm2) (add_le_add hTerm3 hTerm4))
    (add_le_add hTerm5 hTerm6)
  have hEqRHS : L ^ 2 * (σ ^ 2 / B) * eInvAo * (κ ^ 3 / m) +
      L * (σ ^ 2 / B) * eInvAo * eSqRatio * (κ ^ 2 / m) +
      L ^ 2 * (σ ^ 2 / B) * (κ ^ 3 / m) +
      L * (σ ^ 2 / B) * eInvA * (κ ^ 2 / m) +
      eInvSqAo * (L ^ 2 * (κ ^ 3 / m) + L * eSqRatio * (κ ^ 2 / m)) * vuo +
      eInvSqAo * (L ^ 2 * (κ ^ 3 / m) + L * eInvA * (κ ^ 2 / m)) * vdo =
      (L ^ 2 * κ ^ 3 * (σ ^ 2 / B) * (eInvAo + 1) +
        L * κ ^ 2 * (σ ^ 2 / B) * (eInvAo * eSqRatio + eInvA) +
        eInvSqAo * (L ^ 2 * κ ^ 3 + L * κ ^ 2 * eSqRatio) * vuo +
        eInvSqAo * (L ^ 2 * κ ^ 3 + L * κ ^ 2 * eInvA) * vdo) / m := by
    field_simp [hmNe]; ring
  calc L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) * eInvAo +
      L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
      L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
      L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA +
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eSqRatio) * vuo +
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eInvA) * vdo +
      L / 2 * eInvSqA * vu +
      eInvSqA * (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) * vd
    _ = ((L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) *
          eInvAo + L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio) +
          (L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
            L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA) +
          (eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
            L * μ ^ 2 * (τ : ℝ) * eSqRatio) * vuo +
           eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
            L * μ ^ 2 * (τ : ℝ) * eInvA) * vdo)) +
        (L / 2 * eInvSqA * vu +
          eInvSqA * (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) * vd) :=
        by ring
    _ ≤ (L ^ 2 * (σ ^ 2 / B) * eInvAo * (κ ^ 3 / m) +
          L * (σ ^ 2 / B) * eInvAo * eSqRatio * (κ ^ 2 / m) +
          L ^ 2 * (σ ^ 2 / B) * (κ ^ 3 / m) +
          L * (σ ^ 2 / B) * eInvA * (κ ^ 2 / m) +
          eInvSqAo * (L ^ 2 * (κ ^ 3 / m) + L * eSqRatio * (κ ^ 2 / m)) * vuo +
          eInvSqAo * (L ^ 2 * (κ ^ 3 / m) + L * eInvA * (κ ^ 2 / m)) * vdo) +
        (L / 2 * eInvSqA * vu +
          eInvSqA * (2 * L ^ 2 * κ + 3 / 2 * L * eInvA + 5 / 2 * L) * vd) :=
        add_le_add (hSum.trans_eq (by ring)) (add_le_add le_rfl hTerm8.le)
    _ = (L / 2 * eInvSqA * vu + eInvSqA * (2 * L ^ 2 * κ + 3 / 2 * L * eInvA + 5 / 2 * L) * vd) +
        ((L ^ 2 * κ ^ 3 * (σ ^ 2 / B) * (eInvAo + 1) +
          L * κ ^ 2 * (σ ^ 2 / B) * (eInvAo * eSqRatio + eInvA) +
          eInvSqAo * (L ^ 2 * κ ^ 3 + L * κ ^ 2 * eSqRatio) * vuo +
          eInvSqAo * (L ^ 2 * κ ^ 3 + L * κ ^ 2 * eInvA) * vdo) / m) := by
        rw [← hEqRHS]; ring

/-- Remark 5: Monotonicity of `multiAirFedErrorBracket` in the inverse-squared active-device
moments `eInvSqAo` and `eInvSqA`, together with the `1 / C²` deterministic bound under
`clusterBinomialMeasure`. -/
theorem remark5_active_cardinality_suppression {L μ : ℝ} (τ γ : ℕ) {σ B eInvAo eInvSqAo₁ eInvSqAo₂
    eInvA eInvSqA₁ eInvSqA₂ eSqRatio vuo vdo vu vd : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (he3 : 0 ≤ eInvA) (he5 : 0 ≤ eSqRatio)
    (hv1 : 0 ≤ vuo) (hv2 : 0 ≤ vdo) (hv3 : 0 ≤ vu) (hv4 : 0 ≤ vd)
    (hSqAo : eInvSqAo₁ ≤ eInvSqAo₂) (hSqA : eInvSqA₁ ≤ eInvSqA₂)
    {C M : ℕ} (hC : 1 ≤ C) (hM : 1 ≤ M) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo₁ eInvA eInvSqA₁ eSqRatio vuo vdo vu vd ≤
      multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo₂ eInvA eInvSqA₂ eSqRatio vuo vdo vu vd ∧
    ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹ ∂(cond (clusterBinomialMeasure C M p)
      (allClustersActiveSet C)) ≤ ((C : ℝ) ^ 2)⁻¹ := by
  have hTriNonneg : 0 ≤ (τ : ℝ) * ((τ : ℝ) - 1) / 2 := by
    rcases τ with _ | k
    · simp
    · rw [Nat.cast_succ, add_sub_cancel_right]; positivity
  have h1 : 0 ≤ (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
      L * μ ^ 2 * (τ : ℝ) * eSqRatio) * vuo := by positivity
  have h2 : 0 ≤ (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
      L * μ ^ 2 * (τ : ℝ) * eInvA) * vdo := by positivity
  have h3 : 0 ≤ L / 2 * vu := by positivity
  have h4 : 0 ≤ (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) * vd := by
    positivity
  refine ⟨?_, ?_⟩
  · simp only [multiAirFedErrorBracket_apply]
    nlinarith
  · have hPos : 0 < (1 - (1 - (p : ℝ)) ^ M) :=
      sub_pos.mpr ((pow_le_pow_of_le_one (by linarith) (by linarith) hM).trans_lt (by linarith))
    have hProbB : IsProbabilityMeasure (cond (binomial M p) {k : ℕ | 0 < k}) := by
      refine cond_isProbabilityMeasure fun h0 ↦ ?_
      have hsub : {k : ℕ | 0 < k} = ({0} : Set ℕ)ᶜ := by ext k; simp [Nat.pos_iff_ne_zero]
      have hr : (binomial M p).real {k : ℕ | 0 < k} = 1 - (1 - (p : ℝ)) ^ M := by
        rw [hsub, probReal_compl_eq_one_sub .of_discrete, binomial_real_zero]
      rw [measureReal_def, h0] at hr; simp at hr; linarith
    have hProbC : IsProbabilityMeasure
        (cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)) := by
      rw [show cond (clusterBinomialMeasure C M p) (allClustersActiveSet C) =
          Measure.pi fun _ : Fin C ↦ cond (binomial M p) {k : ℕ | 0 < k} from by
        refine Measure.ext_of_singleton fun m ↦ ?_
        have hSetPi : allClustersActiveSet C = Set.univ.pi fun _ : Fin C ↦ {k : ℕ | 0 < k} := by
          ext x
          simp only [mem_allClustersActiveSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
            Set.mem_ofPred_eq]
        rw [cond_apply .of_discrete, clusterBinomialMeasure_def, hSetPi,
          show ({m} : Set (Fin C → ℕ)) = Set.univ.pi fun c ↦ {m c} from by ext x; simp [funext_iff],
          ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          cond_apply (.of_discrete : MeasurableSet {k : ℕ | 0 < k}), Finset.prod_mul_distrib,
          ENNReal.inv_pow]]
      infer_instance
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (integrable_const (((C : ℝ) ^ 2)⁻¹)) ?_).trans_eq ?_
    · change ∀ᵐ m ∂(cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)),
        ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹ ≤ ((C : ℝ) ^ 2)⁻¹
      rw [ae_iff_of_countable]
      intro m hm
      rw [cond_apply .of_discrete] at hm
      have hne := right_ne_zero_of_mul hm
      have hm1 : ∀ c : Fin C, 1 ≤ m c ∧ m c ≤ M := fun c ↦ by
        refine ⟨by_contra fun hle ↦ hne (by
          rw [show allClustersActiveSet C ∩ {m} = ∅ from
            Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxm⟩ ↦
              hle (hxm ▸ (mem_allClustersActiveSet_iff.mp hx c)), measure_empty]),
          le_of_not_gt fun hgt ↦ hne (measure_mono_null Set.inter_subset_right (by
            rw [clusterBinomialMeasure_def, Measure.pi_singleton]
            exact Finset.prod_eq_zero (Finset.mem_univ c)
              (by rw [binomial_singleton, Nat.choose_eq_zero_of_lt hgt]; simp)))⟩
      exact (active_cluster_deterministic_bounds hC hm1).2.1
    · rw [integral_const, Measure.real_def, hProbC.measure_univ]
      simp

/-- Remark 6: While `repairedInterUplinkMSEBound` and `repairedInterDownlinkMSEBound` scale linearly
in `C`, the weighted product `C * E[1 / |A|²]` still decays to `0` as `C → ∞`. -/
theorem remark6_cluster_count_tradeoff (M : ℕ) (hM : 1 ≤ M) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (θb θbo ρ Ψ β chInvMean : ℝ) (hθbo : θbo ≠ 0) :
    (∀ C : ℕ, repairedInterUplinkMSEBound C M (p : ℝ) θb ρ Ψ =
        (C : ℝ) * (θb ^ 2 / θbo ^ 2) * repairedIntraUplinkMSEBound M (p : ℝ) θbo ρ Ψ ∧
      repairedInterDownlinkMSEBound C M (p : ℝ) θb ρ Ψ β chInvMean =
        (C : ℝ) * (θb ^ 2 / θbo ^ 2) *
          repairedIntraDownlinkMSEBound M (p : ℝ) θbo ρ Ψ β chInvMean) ∧
    Tendsto (fun C : ℕ ↦ ((C + 1 : ℕ) : ℝ) * ∫ m, ((∑ c : Fin (C + 1), (m c : ℝ)) ^ 2)⁻¹
      ∂(cond (clusterBinomialMeasure (C + 1) M p) (allClustersActiveSet (C + 1)))) atTop (nhds 0) :=
  ⟨fun C ↦ repairedInterMSEBound_eq_scale_intra C M (p : ℝ) θb θbo ρ Ψ β chInvMean hθbo,
    tendsto_mul_cond_clusterBinomial_total_inv_sq hM hp0 hp1⟩

/-- Remark 7: Under `clusterBinomialMeasure`, the intra-cluster uplink error scaling coefficient
dominates the intra-cluster downlink coefficient (`eInvA ≤ eSqRatio`), whereas the inter-cluster
downlink error scaling coefficient strictly dominates the inter-cluster uplink coefficient. -/
theorem remark7_error_weight_hierarchy {L μ : ℝ} (τ γ : ℕ) {C M : ℕ} (hC : 1 ≤ C)
    (p : unitInterval) (hL : 0 < L) (hμ : 0 ≤ μ) :
    let ν := cond (clusterBinomialMeasure C M p) (allClustersActiveSet C)
    let eInvA := ∫ m, (∑ c : Fin C, (m c : ℝ))⁻¹ ∂ν
    let eSqRatio := ∫ m, (∑ c : Fin C, (m c : ℝ) ^ 2 / (∑ c' : Fin C, (m c' : ℝ)) ^ 2) ∂ν
    (∀ eInvSqAo : ℝ, 0 ≤ eInvSqAo →
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eInvA) ≤
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eSqRatio)) ∧
    (0 ≤ eInvA → L / 2 < 2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) := by
  intro ν eInvA eSqRatio
  refine ⟨fun eInvSqAo he2 ↦ ?_, fun heA ↦ ?_⟩
  · have hcmp := cond_clusterBinomial_inv_le_sq_ratio (M := M) hC p
    nlinarith [mul_nonneg (mul_nonneg he2 (mul_nonneg hL.le (sq_nonneg μ))) (Nat.cast_nonneg τ)]
  · have h1 : 0 ≤ 2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA := by positivity
    linarith

/-- Remark 8(a): For `ρ ≠ 0`, both intra- and inter-cluster uplink MSE bounds depend linearly on
the cluster center density `lamP`, while both intra- and inter-cluster downlink MSE bounds depend
quadratically on `lamP` (via `Ψ` and `β`). -/
theorem remark8_cluster_density_quadratic_downlink (C M : ℕ)
    (p θbo θb ρ th₁ r₀ R α σn σd Pd chInvMean lamP : ℝ) (hρ : ρ ≠ 0) :
    let S := Real.expIntegralE1 th₁ *
      ∫ x in {x | 2 * r₀ ≤ ‖x‖}, uplinkClusterSpatialFactor r₀ R α x
    let u₀ := θbo ^ 2 * (condActiveMean M p + σn ^ 2 / ρ)
    let u₁ := θbo ^ 2 * ((M : ℝ) * S)
    let b₀ := σn ^ 2 / Pd
    let b₁ := 2 * Real.pi * σd ^ 2 / ((α - 2) * r₀ ^ (α - 2))
    let q₀ := chInvMean * b₀ * u₀
    let q₁ := chInvMean * (b₀ * u₁ + b₁ * u₀)
    let q₂ := chInvMean * b₁ * u₁
    let iu₀ := (C : ℝ) * θb ^ 2 * (condActiveMean M p + σn ^ 2 / ρ)
    let iu₁ := (C : ℝ) * θb ^ 2 * ((M : ℝ) * S)
    let iq₀ := chInvMean * b₀ * iu₀
    let iq₁ := chInvMean * (b₀ * iu₁ + b₁ * iu₀)
    let iq₂ := chInvMean * b₁ * iu₁
    repairedIntraUplinkMSEBound M p θbo ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn) =
      u₀ + u₁ * lamP ∧
    repairedIntraDownlinkMSEBound M p θbo ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn)
      (downlinkBeta lamP σd α r₀ σn Pd) chInvMean =
      q₀ + q₁ * lamP + q₂ * lamP ^ 2 ∧
    repairedInterUplinkMSEBound C M p θb ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn) =
      iu₀ + iu₁ * lamP ∧
    repairedInterDownlinkMSEBound C M p θb ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn)
      (downlinkBeta lamP σd α r₀ σn Pd) chInvMean =
      iq₀ + iq₁ * lamP + iq₂ * lamP ^ 2 := by
  simp only [repairedIntraUplinkMSEBound_apply, repairedIntraDownlinkMSEBound_apply,
    repairedInterUplinkMSEBound_apply, repairedInterDownlinkMSEBound_apply,
    uplinkInterferencePsi_apply, downlinkBeta_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hρ] <;> ring

/-- Remark 8(b): Under physical sign conditions on `M, p, ρ, th₁, r₀, α, Pd, chInvMean`, all four
repaired MSE bounds increase monotonically with the cluster center density `lamP ∈ [0, ∞)`. -/
theorem remark8_cluster_density_monotoneOn {C M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (θbo θb : ℝ) {ρ th₁ r₀ R α σn σd Pd chInvMean : ℝ} (hρ : 0 < ρ)
    (hth₁ : 0 < th₁) (hr₀ : 0 < r₀) (hα : 2 < α) (hPd : 0 < Pd) (hch : 0 ≤ chInvMean) :
    MonotoneOn (fun lamP ↦
      repairedIntraUplinkMSEBound M p θbo ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn))
      (Ici 0) ∧
    MonotoneOn (fun lamP ↦
      repairedIntraDownlinkMSEBound M p θbo ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn)
        (downlinkBeta lamP σd α r₀ σn Pd) chInvMean) (Ici 0) ∧
    MonotoneOn (fun lamP ↦
      repairedInterUplinkMSEBound C M p θb ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn))
      (Ici 0) ∧
    MonotoneOn (fun lamP ↦
      repairedInterDownlinkMSEBound C M p θb ρ (uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn)
        (downlinkBeta lamP σd α r₀ σn Pd) chInvMean) (Ici 0) := by
  have hS : 0 ≤ Real.expIntegralE1 th₁ *
      ∫ x in {x | 2 * r₀ ≤ ‖x‖}, uplinkClusterSpatialFactor r₀ R α x :=
    mul_nonneg (Real.expIntegralE1_pos hth₁).le
      (setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun x _ ↦
        uplinkClusterSpatialFactor_nonneg r₀ R α x)
  have hm0 : 0 ≤ condActiveMean M p := by
    rw [condActiveMean_apply]
    have h1p : (1 - p) ^ M ≤ 1 - p := by
      rcases M with _ | k
      · omega
      · exact pow_le_of_le_one (by linarith) (by linarith) (Nat.succ_ne_zero k)
    have hDenPos : 0 < 1 - (1 - p) ^ M := by linarith
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg M) hp0.le) hDenPos.le
  have hb0 : 0 ≤ σn ^ 2 / Pd := div_nonneg (sq_nonneg σn) hPd.le
  have hb1 : 0 ≤ 2 * Real.pi * σd ^ 2 / ((α - 2) * r₀ ^ (α - 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg σd))
      (mul_pos (sub_pos.mpr hα) (Real.rpow_pos_of_pos hr₀ _)).le
  have hQuadMono : ∀ {a₀ a₁ a₂ : ℝ}, 0 ≤ a₁ → 0 ≤ a₂ →
      MonotoneOn (fun lamP : ℝ ↦ a₀ + a₁ * lamP + a₂ * lamP ^ 2) (Ici 0) := by
    intro a₀ a₁ a₂ ha₁ ha₂ x hx y hy hxy
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    nlinarith
  have hLinMono : ∀ {a₀ a₁ : ℝ}, 0 ≤ a₁ →
      MonotoneOn (fun lamP : ℝ ↦ a₀ + a₁ * lamP) (Ici 0) := by
    intro a₀ a₁ ha₁ x _ y _ hxy
    nlinarith
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_,
    fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · dsimp only
    rw [(remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean x hρ.ne').1,
      (remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean y hρ.ne').1]
    exact hLinMono (by positivity) hx hy hxy
  · dsimp only
    rw [(remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean x hρ.ne').2.1,
      (remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean y hρ.ne').2.1]
    have hu0 : 0 ≤ θbo ^ 2 * (condActiveMean M p + σn ^ 2 / ρ) := by positivity
    have hu1 : 0 ≤ θbo ^ 2 * ((M : ℝ) * (Real.expIntegralE1 th₁ *
        ∫ x in {x | 2 * r₀ ≤ ‖x‖}, uplinkClusterSpatialFactor r₀ R α x)) := by positivity
    exact hQuadMono (mul_nonneg hch (add_nonneg (mul_nonneg hb0 hu1) (mul_nonneg hb1 hu0)))
      (mul_nonneg (mul_nonneg hch hb1) hu1) hx hy hxy
  · dsimp only
    rw [(remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean x hρ.ne').2.2.1,
      (remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean y hρ.ne').2.2.1]
    exact hLinMono (by positivity) hx hy hxy
  · dsimp only
    rw [(remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean x hρ.ne').2.2.2,
      (remark8_cluster_density_quadratic_downlink C M p θbo θb ρ th₁ r₀ R α σn σd Pd
        chInvMean y hρ.ne').2.2.2]
    have hiu0 : 0 ≤ (C : ℝ) * θb ^ 2 * (condActiveMean M p + σn ^ 2 / ρ) := by positivity
    have hiu1 : 0 ≤ (C : ℝ) * θb ^ 2 * ((M : ℝ) * (Real.expIntegralE1 th₁ *
        ∫ x in {x | 2 * r₀ ≤ ‖x‖}, uplinkClusterSpatialFactor r₀ R α x)) := by positivity
    exact hQuadMono (mul_nonneg hch (add_nonneg (mul_nonneg hb0 hiu1) (mul_nonneg hb1 hiu0)))
      (mul_nonneg (mul_nonneg hch hb1) hiu1) hx hy hxy

/-- Remark 9(a): Conditional active-device expectation `condActiveMean M p` is bounded above by `M`
(so `repairedIntraUplinkMSEBound` grows at most linearly in `M` when `0 < ρ`). -/
theorem remark9_device_count_condActiveMean_le {M : ℕ} (hM : 1 ≤ M) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    condActiveMean M p ≤ (M : ℝ) := by
  rw [condActiveMean_apply]
  have h1p : (1 - p) ^ M ≤ 1 - p := by
    rcases M with _ | k
    · omega
    · exact pow_le_of_le_one (by linarith) (by linarith) (Nat.succ_ne_zero k)
  have hDen : p ≤ 1 - (1 - p) ^ M := by linarith
  have hDenPos : 0 < 1 - (1 - p) ^ M := lt_of_lt_of_le hp0 hDen
  rw [div_le_iff₀ hDenPos]
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

private lemma cond_binomial_inv_sq_le_div {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial M p) {m : ℕ | 0 < m}) ≤
      6 / ((1 - (1 - (p : ℝ)) ^ M) * ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
  rw [cond_binomial_inv_sq_moment hM hp0 hp1]
  have hq : 1 - (p : ℝ) ≠ 0 := by linarith
  have hq0 : 0 ≤ 1 - (p : ℝ) := by linarith
  have hDenPos : 0 < 1 - (1 - (p : ℝ)) ^ M :=
    sub_pos.mpr ((pow_le_pow_of_le_one hq0 (by linarith) hM).trans_lt (by linarith))
  have hRewrite :
      (1 - (p : ℝ)) ^ M / (1 - (1 - (p : ℝ)) ^ M) * ∑ m ∈ Finset.Icc 1 M,
        (M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹ * ((p : ℝ) / (1 - (p : ℝ))) ^ m =
      (1 - (1 - (p : ℝ)) ^ M)⁻¹ * ∑ m ∈ Finset.Icc 1 M,
        (M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m) := by
    rw [div_eq_mul_inv, mul_comm ((1 - (p : ℝ)) ^ M) _, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hpow : (1 - (p : ℝ)) ^ M = (1 - (p : ℝ)) ^ (M - m) * (1 - (p : ℝ)) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmM]
    rw [div_pow, hpow]
    field_simp [hq]
  rw [hRewrite]
  have hInvBound : ∀ m ∈ Finset.Icc 1 M,
      (M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m) ≤
      (6 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (p : ℝ) ^ 2)) *
        (((M + 2).choose (m + 2) : ℝ) * (p : ℝ) ^ (m + 2) *
          (1 - (p : ℝ)) ^ ((M + 2) - (m + 2))) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmCast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hRec1 : (M + 1) * M.choose m = (M + 1).choose (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq M m
    have hRec2 : (M + 2) * (M + 1).choose (m + 1) = (M + 2).choose (m + 2) * (m + 2) :=
      Nat.add_one_mul_choose_eq (M + 1) (m + 1)
    have hChooseId :
        (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) * (M.choose m : ℝ) =
        (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) * ((M + 2).choose (m + 2) : ℝ) := by
      exact_mod_cast (show (M + 1) * (M + 2) * M.choose m =
          (m + 1) * (m + 2) * (M + 2).choose (m + 2) by
        calc (M + 1) * (M + 2) * M.choose m
          _ = (M + 2) * ((M + 1) * M.choose m) := by ring
          _ = (M + 2) * ((M + 1).choose (m + 1) * (m + 1)) := by rw [hRec1]
          _ = (m + 1) * ((M + 2) * (M + 1).choose (m + 1)) := by ring
          _ = (m + 1) * ((M + 2).choose (m + 2) * (m + 2)) := by rw [hRec2]
          _ = (m + 1) * (m + 2) * (M + 2).choose (m + 2) := by ring)
    have hm1Pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2Pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hM1Pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hM2Pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have h6 : ((m : ℝ) ^ 2)⁻¹ ≤ 6 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (mul_pos hm1Pos hm2Pos)]
      push_cast
      nlinarith
    have hPowEq : (p : ℝ) ^ (m + 2) = (p : ℝ) ^ m * (p : ℝ) ^ 2 := pow_add (p : ℝ) m 2
    have hSubEq : (M + 2) - (m + 2) = M - m := by omega
    have hTerm :
        (M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹ ≤
          (6 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ))) * ((M + 2).choose (m + 2) : ℝ) := by
      calc (M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹
        _ ≤ (M.choose m : ℝ) * (6 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
        _ = (6 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ))) *
              ((M.choose m : ℝ) * (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) /
                (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := by
            field_simp [hM1Pos.ne', hM2Pos.ne', hm1Pos.ne', hm2Pos.ne']
        _ = (6 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ))) * ((M + 2).choose (m + 2) : ℝ) := by
            rw [mul_comm (M.choose m : ℝ), hChooseId]
            field_simp [hm1Pos.ne', hm2Pos.ne']
    have hCoef : 0 ≤ (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m) :=
      mul_nonneg (pow_nonneg hp0.le m) (pow_nonneg hq0 (M - m))
    calc (M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m)
      _ = ((M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹) * ((p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m)) := by
          ring
      _ ≤ ((6 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ))) * ((M + 2).choose (m + 2) : ℝ)) *
            ((p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m)) :=
          mul_le_mul_of_nonneg_right hTerm hCoef
      _ = (6 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (p : ℝ) ^ 2)) *
            (((M + 2).choose (m + 2) : ℝ) * (p : ℝ) ^ (m + 2) *
              (1 - (p : ℝ)) ^ ((M + 2) - (m + 2))) := by
          rw [hPowEq, hSubEq]; field_simp [hp0.ne', hM1Pos.ne', hM2Pos.ne']
  have hSumLe :
      ∑ m ∈ Finset.Icc 1 M,
        (((M + 2).choose (m + 2) : ℝ) * (p : ℝ) ^ (m + 2) *
          (1 - (p : ℝ)) ^ ((M + 2) - (m + 2))) ≤ 1 := by
    have hBin :
        ∑ k ∈ Finset.range (M + 3),
          ((M + 2).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ ((M + 2) - k) = 1 := by
      calc ∑ k ∈ Finset.range (M + 3),
            ((M + 2).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ ((M + 2) - k)
        _ = ∑ k ∈ Finset.range (M + 2 + 1),
            (p : ℝ) ^ k * (1 - (p : ℝ)) ^ ((M + 2) - k) * ((M + 2).choose k : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ((p : ℝ) + (1 - (p : ℝ))) ^ (M + 2) := (add_pow (p : ℝ) (1 - (p : ℝ)) (M + 2)).symm
        _ = 1 := by rw [show (p : ℝ) + (1 - (p : ℝ)) = 1 by ring, one_pow]
    have hImage :
        ∑ m ∈ Finset.Icc 1 M,
          (((M + 2).choose (m + 2) : ℝ) * (p : ℝ) ^ (m + 2) *
            (1 - (p : ℝ)) ^ ((M + 2) - (m + 2))) =
        ∑ k ∈ (Finset.Icc 1 M).image (fun m ↦ m + 2),
          ((M + 2).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ ((M + 2) - k) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Nat.add_right_cancel hab
    rw [hImage]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ by positivity)).trans
      hBin.le
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    rw [Finset.mem_range]
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    omega
  have hSumBound := (Finset.sum_le_sum hInvBound).trans <|
    (Finset.mul_sum _ _ _).symm.le.trans <|
      mul_le_of_le_one_right (by positivity) hSumLe
  calc (1 - (1 - (p : ℝ)) ^ M)⁻¹ * ∑ m ∈ Finset.Icc 1 M,
        (M.choose m : ℝ) * ((m : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (M - m)
    _ ≤ (1 - (1 - (p : ℝ)) ^ M)⁻¹ *
          (6 / (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hSumBound (inv_nonneg.mpr hDenPos.le)
    _ = 6 / ((1 - (1 - (p : ℝ)) ^ M) * ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
        field_simp [hDenPos.ne', hp0.ne']

/-- Remark 9(b): As cluster device count `M → ∞`, both `((M + 1) : ℝ) * E[1 / |A^o|² | |A^o| > 0]`
and `((M + 1) : ℝ) * E[1 / |A|² | ∀ c, |A^c| > 0]` vanish (order higher than `1`), so the full
repaired intra- and inter-cluster uplink error products vanish despite linear-in-`M` growth. -/
theorem remark9_device_count_inv_sq_tendsto_zero {C : ℕ} (hC : 1 ≤ C) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (θbo θb : ℝ) {ρ Ψ : ℝ} (hρ : 0 < ρ)
    (hΨ : 0 ≤ Ψ) :
    Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) *
      ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) atTop (nhds 0) ∧
    Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) *
      ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
        ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) atTop (nhds 0) ∧
    Tendsto (fun M : ℕ ↦
      (∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) *
        repairedIntraUplinkMSEBound (M + 1) (p : ℝ) θbo ρ Ψ) atTop (nhds 0) ∧
    Tendsto (fun M : ℕ ↦
      (∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
        ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) *
        repairedInterUplinkMSEBound C (M + 1) (p : ℝ) θb ρ Ψ) atTop (nhds 0) := by
  have hSingleBound : ∀ M : ℕ,
      ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m}) ≤
        6 / ((p : ℝ) * ((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) * (p : ℝ) ^ 2) := fun M ↦ by
    have h1M : 1 ≤ M + 1 := Nat.succ_pos M
    have hBound := cond_binomial_inv_sq_le_div h1M hp0 hp1
    have hDen : (p : ℝ) ≤ 1 - (1 - (p : ℝ)) ^ (M + 1) := by
      have h1p : (1 - (p : ℝ)) ^ (M + 1) ≤ 1 - (p : ℝ) :=
        pow_le_of_le_one (by linarith) (by linarith) (Nat.succ_ne_zero M)
      linarith
    have h1 : 6 / ((1 - (1 - (p : ℝ)) ^ (M + 1)) * ((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) *
        (p : ℝ) ^ 2) ≤
        6 / ((p : ℝ) * ((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
      refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by positivity) ?_
      have hnn : 0 ≤ ((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by positivity
      calc (p : ℝ) * ((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) * (p : ℝ) ^ 2
        _ = (p : ℝ) * (((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by ring
        _ ≤ (1 - (1 - (p : ℝ)) ^ (M + 1)) *
              (((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) * (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hDen hnn
        _ = (1 - (1 - (p : ℝ)) ^ (M + 1)) * ((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) *
              (p : ℝ) ^ 2 := by ring
    exact hBound.trans (h1.trans_eq' (by simp [add_assoc]))
  have hSingleMul : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) *
      ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) atTop (nhds 0) := by
    have hBnd : Tendsto (fun M : ℕ ↦
        (6 / ((p : ℝ) ^ 3)) * ((M + 3 : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
      have hInv : Tendsto (fun M : ℕ ↦ ((M + 3 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
          (tendsto_add_atTop_nat 3))
      simpa only [mul_zero] using tendsto_const_nhds.mul hInv
    refine squeeze_zero (fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun _ ↦ by positivity)) (fun M ↦ ?_) hBnd
    have hM1 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hM2pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have hM3pos : (0 : ℝ) < ((M + 3 : ℕ) : ℝ) := by positivity
    have hRatio : ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hM2pos]
      exact_mod_cast Nat.le_succ (M + 1)
    calc ((M + 1 : ℕ) : ℝ) * ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})
      _ ≤ ((M + 1 : ℕ) : ℝ) *
            (6 / ((p : ℝ) * ((M + 2 : ℕ) : ℝ) * ((M + 3 : ℕ) : ℝ) * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hSingleBound M) hM1
      _ = (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)) *
            ((6 / ((p : ℝ) ^ 3)) * ((M + 3 : ℕ) : ℝ)⁻¹) := by
          field_simp [hp0.ne', hM2pos.ne', hM3pos.ne']
      _ ≤ 1 * ((6 / ((p : ℝ) ^ 3)) * ((M + 3 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hRatio (by positivity)
      _ = (6 / ((p : ℝ) ^ 3)) * ((M + 3 : ℕ) : ℝ)⁻¹ := one_mul _
  have hSingle : Tendsto (fun M : ℕ ↦
      ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun M ↦
      le_mul_of_one_le_left (integral_nonneg fun _ ↦ by positivity)
        (by exact_mod_cast Nat.succ_pos M)) hSingleMul
  have hClusterLe : ∀ M : ℕ,
      ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
        ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C)) ≤
      ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m}) := fun M ↦ by
    have h1M : 1 ≤ M + 1 := Nat.succ_pos M
    have hPos : 0 < 1 - (1 - (p : ℝ)) ^ (M + 1) :=
      sub_pos.mpr ((pow_le_pow_of_le_one (by linarith) (by linarith) h1M).trans_lt (by linarith))
    have hProbB : IsProbabilityMeasure (cond (binomial (M + 1) p) {k : ℕ | 0 < k}) := by
      refine cond_isProbabilityMeasure fun h0 ↦ ?_
      have hsub : {k : ℕ | 0 < k} = ({0} : Set ℕ)ᶜ := by ext k; simp [Nat.pos_iff_ne_zero]
      have hr : (binomial (M + 1) p).real {k : ℕ | 0 < k} = 1 - (1 - (p : ℝ)) ^ (M + 1) := by
        rw [hsub, probReal_compl_eq_one_sub .of_discrete, binomial_real_zero]
      rw [measureReal_def, h0] at hr; simp at hr; linarith
    have hPiEq : cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C) =
        Measure.pi fun _ : Fin C ↦ cond (binomial (M + 1) p) {k : ℕ | 0 < k} := by
      refine Measure.ext_of_singleton fun m ↦ ?_
      have hSetPi : allClustersActiveSet C = Set.univ.pi fun _ : Fin C ↦ {k : ℕ | 0 < k} := by
        ext x
        simp only [mem_allClustersActiveSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_ofPred_eq]
      rw [cond_apply .of_discrete, clusterBinomialMeasure_def, hSetPi,
        show ({m} : Set (Fin C → ℕ)) = Set.univ.pi fun c ↦ {m c} from by ext x; simp [funext_iff],
        ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        cond_apply (.of_discrete : MeasurableSet {k : ℕ | 0 < k}), Finset.prod_mul_distrib,
        ENNReal.inv_pow]
    have c₀ : Fin C := ⟨0, hC⟩
    have hMap : (∫ m, ((m c₀ : ℝ) ^ 2)⁻¹
        ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) =
        ∫ k, ((k : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {k : ℕ | 0 < k}) := by
      rw [hPiEq]
      have hmp := measurePreserving_eval (μ := fun _ : Fin C ↦
        cond (binomial (M + 1) p) {k : ℕ | 0 < k}) c₀
      have hI := integral_map
        (μ := Measure.pi fun _ : Fin C ↦ cond (binomial (M + 1) p) {k : ℕ | 0 < k})
        hmp.measurable.aemeasurable
        (Measurable.of_discrete (f := fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)).aestronglyMeasurable
      rw [hmp.map_eq] at hI
      exact hI.symm
    rw [← hMap]
    refine integral_mono_ae ?_ ?_ ?_
    · have : IsProbabilityMeasure
          (cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C)) := by
        rw [hPiEq]; infer_instance
      refine (Integrable.of_mem_Icc 0 1 Measurable.of_discrete.aemeasurable ?_)
      filter_upwards with m
      refine ⟨by positivity, ?_⟩
      rcases eq_or_ne (∑ c : Fin C, (m c : ℝ)) 0 with h0 | hne
      · simp [h0]
      · have h1 : 1 ≤ ∑ c : Fin C, m c := by
          by_contra hlt
          apply hne
          have : ∑ c : Fin C, m c = 0 := by omega
          exact_mod_cast this
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow 2 _ h1)
    · refine Integrable.of_mem_Icc 0 1 Measurable.of_discrete.aemeasurable ?_
      filter_upwards with m
      refine ⟨by positivity, ?_⟩
      rcases m c₀ with _ | k
      · simp
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k))
    · change ∀ᵐ m ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C)),
        ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹ ≤ ((m c₀ : ℝ) ^ 2)⁻¹
      rw [ae_iff_of_countable]
      intro m hm
      rw [cond_apply .of_discrete] at hm
      have hne := right_ne_zero_of_mul hm
      have hm0 : 0 < m c₀ := by_contra fun hle ↦ hne (by
        rw [show allClustersActiveSet C ∩ {m} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxm⟩ ↦
            hle (hxm ▸ (mem_allClustersActiveSet_iff.mp hx c₀)), measure_empty])
      have hGe : (m c₀ : ℝ) ≤ ∑ c : Fin C, (m c : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ c₀)
      have hmPos : (0 : ℝ) < (m c₀ : ℝ) := Nat.cast_pos.mpr hm0
      exact inv_anti₀ (sq_pos_of_pos hmPos) (pow_le_pow_left₀ hmPos.le hGe 2)
  have hClusterMul : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) *
      ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
        ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun _ ↦ by positivity))
      (fun M ↦ mul_le_mul_of_nonneg_left (hClusterLe M) (Nat.cast_nonneg _)) hSingleMul
  have hCluster : Tendsto (fun M : ℕ ↦
      ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
        ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hClusterLe hSingle
  have hMeanNonneg : ∀ M : ℕ, 0 ≤ condActiveMean (M + 1) (p : ℝ) := fun M ↦ by
    rw [condActiveMean_apply]
    have hDenPos : 0 < 1 - (1 - (p : ℝ)) ^ (M + 1) :=
      sub_pos.mpr ((pow_le_pow_of_le_one (by linarith) (by linarith)
        (Nat.succ_pos M)).trans_lt (by linarith))
    positivity
  have hIntraProd : Tendsto (fun M : ℕ ↦
      (∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) *
        repairedIntraUplinkMSEBound (M + 1) (p : ℝ) θbo ρ Ψ) atTop (nhds 0) := by
    have hUp : Tendsto (fun M : ℕ ↦ θbo ^ 2 * (((M + 1 : ℕ) : ℝ) *
        ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) +
        (θbo ^ 2 * (Ψ / ρ)) *
        ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.mul hSingleMul).add (tendsto_const_nhds.mul hSingle)
    refine squeeze_zero (fun M ↦ ?_) (fun M ↦ ?_) hUp
    · rw [repairedIntraUplinkMSEBound_apply]
      exact mul_nonneg (integral_nonneg fun _ ↦ by positivity)
        (mul_nonneg (sq_nonneg _) (add_nonneg (hMeanNonneg M) (div_nonneg hΨ hρ.le)))
    · rw [repairedIntraUplinkMSEBound_apply]
      have hmLe := remark9_device_count_condActiveMean_le (Nat.succ_pos M) hp0 hp1.le
      have hBnd : θbo ^ 2 * (condActiveMean (M + 1) (p : ℝ) + Ψ / ρ) ≤
          θbo ^ 2 * ((M + 1 : ℕ) : ℝ) + θbo ^ 2 * (Ψ / ρ) := by
        nlinarith [sq_nonneg θbo]
      calc (∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) *
            (θbo ^ 2 * (condActiveMean (M + 1) (p : ℝ) + Ψ / ρ))
        _ ≤ (∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) *
              (θbo ^ 2 * ((M + 1 : ℕ) : ℝ) + θbo ^ 2 * (Ψ / ρ)) :=
            mul_le_mul_of_nonneg_left hBnd (integral_nonneg fun _ ↦ by positivity)
        _ = θbo ^ 2 * (((M + 1 : ℕ) : ℝ) *
              ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m})) +
            (θbo ^ 2 * (Ψ / ρ)) *
              ∫ m, ((m : ℝ) ^ 2)⁻¹ ∂(cond (binomial (M + 1) p) {m : ℕ | 0 < m}) := by ring
  have hInterProd : Tendsto (fun M : ℕ ↦
      (∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
        ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) *
        repairedInterUplinkMSEBound C (M + 1) (p : ℝ) θb ρ Ψ) atTop (nhds 0) := by
    have hUp : Tendsto (fun M : ℕ ↦ ((C : ℝ) * θb ^ 2) * (((M + 1 : ℕ) : ℝ) *
        ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
          ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) +
        ((C : ℝ) * θb ^ 2 * (Ψ / ρ)) *
        ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
          ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C)))
        atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.mul hClusterMul).add (tendsto_const_nhds.mul hCluster)
    refine squeeze_zero (fun M ↦ ?_) (fun M ↦ ?_) hUp
    · rw [repairedInterUplinkMSEBound_apply]
      exact mul_nonneg (integral_nonneg fun _ ↦ by positivity)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (add_nonneg (hMeanNonneg M) (div_nonneg hΨ hρ.le)))
    · rw [repairedInterUplinkMSEBound_apply]
      have hmLe := remark9_device_count_condActiveMean_le (Nat.succ_pos M) hp0 hp1.le
      have hBnd : (C : ℝ) * θb ^ 2 * (condActiveMean (M + 1) (p : ℝ) + Ψ / ρ) ≤
          (C : ℝ) * θb ^ 2 * ((M + 1 : ℕ) : ℝ) + (C : ℝ) * θb ^ 2 * (Ψ / ρ) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (sq_nonneg θb)]
      calc (∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
              ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) *
            ((C : ℝ) * θb ^ 2 * (condActiveMean (M + 1) (p : ℝ) + Ψ / ρ))
        _ ≤ (∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
              ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) *
              ((C : ℝ) * θb ^ 2 * ((M + 1 : ℕ) : ℝ) + (C : ℝ) * θb ^ 2 * (Ψ / ρ)) :=
            mul_le_mul_of_nonneg_left hBnd (integral_nonneg fun _ ↦ by positivity)
        _ = ((C : ℝ) * θb ^ 2) * (((M + 1 : ℕ) : ℝ) *
              ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
                ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C))) +
            ((C : ℝ) * θb ^ 2 * (Ψ / ρ)) *
              ∫ m, ((∑ c : Fin C, (m c : ℝ)) ^ 2)⁻¹
                ∂(cond (clusterBinomialMeasure C (M + 1) p) (allClustersActiveSet C)) := by ring
  exact ⟨hSingleMul, hClusterMul, hIntraProd, hInterProd⟩

end Papers.arxiv_2211_16162
