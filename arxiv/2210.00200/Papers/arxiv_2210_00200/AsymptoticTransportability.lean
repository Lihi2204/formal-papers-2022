module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00200.AdaptiveFusionAsymptotics
public import Papers.arxiv_2210_00200.EfficientEstimator

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Supplementary Material Section S6: Asymptotic Transportability (`arXiv:2210.00200v7`)

Formalizes Section `app: asy trans` (`Supp-EFusion.tex` lines 1275–1543) of Wenjie Hu, Ruoyu Wang,
Wei Li, and Wang Miao, *"Semiparametric Efficient Fusion of Individual Data and Summary
Statistics"* (`arXiv:2210.00200v7`):
1. **Assumption S4 (`\label{asymptotic transportable}`, `Supp-EFusion.tex` lines 1292–1297)**:
   `AsymptoticTransportabilityAssumption` and subset restriction
   `asymptoticTransportabilityAssumption_restrictSubvector`.
2. **Three-Way Heterogeneity Partition (`Supp-EFusion.tex` lines 1287–1288)**:
   `driftingBias`, `minDivergingGap`, `padModerateBias`, and `asymptoticModerateBias` ($\kappa$).
3. **Proposition S1 (`Supp-EFusion.tex` lines 1301–1304)**:
   consistency and asymptotic efficiency of `dataFusedEfficientEstimator` when $\mathcal{B} =
   \mathcal{C} = \emptyset$.
4. **Theorem S1 (`\label{empty B}`, `Supp-EFusion.tex` lines 1319–1322)**:
   oracle equivalence, asymptotic normality, and variance-estimator consistency of
   `adaptiveFusionEstimator` when $\mathcal{B} = \emptyset$.
5. **Theorem S2 (`Supp-EFusion.tex` lines 1334–1348)**:
   asymptotic normality with explicit bias shift $\kappa$ and variance-estimator consistency of
   `adaptiveFusionEstimator` under moderate heterogeneity $\mathcal{B} \neq \emptyset$.
6. **Non-Vacuity Witness**: `exists_asymptoticTransportability_nonvacuity_witness`.

All results are proved under standard Lean axioms.
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 1. Assumption S4 and Subset Restriction -/
section AssumptionS4
variable {𝒲 J : Type*} [MeasurableSpace 𝒲] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Assumption S4** (`\label{asymptotic transportable}`, `Supp-EFusion.tex` lines 1292–1297):
for drifting external distributions $P_{1,m}$, $\sqrt{m}\{\tilde{\beta} - \beta(P_{1,m})\}
\xrightarrow{d} N(0, \Sigma_1)$, $\widehat{\Sigma}_1 \xrightarrow{P} \Sigma_1$ entrywise, and
$m/n \to \rho \in (0, \infty)$. -/
def AsymptoticTransportabilityAssumption [Fintype J] [DecidableEq J] (m : ℕ → ℕ) (ρ : ℝ)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₁_seq : ℕ → Measure 𝒲) (S₁ : Matrix J J ℝ)
    (ℙn : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ℙn n)]
    (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ) : Prop :=
  0 < ρ ∧ S₁.PosSemidef ∧ Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 S₁) ∧
    ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0)

/-- Unfolding equivalence for `AsymptoticTransportabilityAssumption`. -/
theorem asymptoticTransportabilityAssumption_iff [Fintype J] [DecidableEq J] {m : ℕ → ℕ} {ρ : ℝ}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₁_seq : ℕ → Measure 𝒲} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ} :
    AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat ↔
      0 < ρ ∧ S₁.PosSemidef ∧ Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))) atTop
          (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 S₁) ∧
        ∀ j₁ j₂ : J, ∀ ε > 0,
          Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0) :=
  Iff.rfl

namespace AsymptoticTransportabilityAssumption
variable [Fintype J] [DecidableEq J] {m : ℕ → ℕ} {ρ : ℝ} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
  {P₁_seq : ℕ → Measure 𝒲} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (ℙn n)] {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
  {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}

/-- Positivity `0 < ρ` of the limiting external-to-internal sample-size ratio. -/
theorem rho_pos (h : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat) :
    0 < ρ := h.1

/-- Positive semidefiniteness of the external asymptotic covariance matrix `S₁`. -/
theorem posSemidef (h : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat) :
    S₁.PosSemidef := h.2.1

/-- Sample-size ratio convergence `(m n : ℝ) / (n : ℝ) → ρ`. -/
theorem tendsto_ratio
    (h : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) := h.2.2.1

/-- Distributional convergence `√(m n) • (β_tilde n - β₁ (P₁_seq (m n))) →_d N(0, S₁)`. -/
theorem tendstoInDistribution_sqrt_m
    (h : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 S₁) := h.2.2.2.1

/-- Entrywise consistency in probability of the external covariance estimator `S₁_hat`. -/
theorem tendsto_cov_est
    (h : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (j₁ j₂ : J) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0) :=
  h.2.2.2.2 j₁ j₂ ε hε

/-- Constant external distributions $P_{1,m} = P_1$ satisfy Assumption S4 under Assumption 1. -/
theorem of_externalSummaryAssumption {P₁ : Measure 𝒲}
    (h : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat) :
    AsymptoticTransportabilityAssumption m ρ β₁ (fun _ ↦ P₁) S₁ ℙn β_tilde S₁_hat :=
  ⟨h.rho_pos, h.posSemidef, h.tendsto_ratio, h.tendstoInDistribution_sqrt_m,
    fun j₁ j₂ _ hε ↦ h.tendsto_cov_est j₁ j₂ hε⟩

/-- Subtracting the deterministic drifting bias reduces Assumption S4 to
`ExternalSummaryAssumption` centered at any fixed target vector `β₀_val`. -/
theorem toExternalSummaryAssumption_centered
    (h : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (β₀_val : EuclideanSpace ℝ J) :
    ExternalSummaryAssumption m ρ β₀_val S₁ ℙn
      (fun n ω ↦ β_tilde n ω - (β₁ (P₁_seq (m n)) - β₀_val)) S₁_hat := by
  refine externalSummaryAssumption_iff.mpr
    ⟨h.rho_pos, h.posSemidef, h.tendsto_ratio, ?_, fun j₁ j₂ _ hε ↦ h.tendsto_cov_est j₁ j₂ hε⟩
  have h_eq : (fun (n : ℕ) ω ↦ √(m n : ℝ) •
        ((β_tilde n ω - (β₁ (P₁_seq (m n)) - β₀_val)) - β₀_val)) =
      fun n ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n))) := by
    ext n ω j; simp only [PiLp.smul_apply, PiLp.sub_apply]; ring
  rw [h_eq]; exact h.tendstoInDistribution_sqrt_m

end AsymptoticTransportabilityAssumption

/-- Restricting `AsymptoticTransportabilityAssumption` to an arbitrary coordinate subset
`W : Set J` via `restrictSubvector W` and `restrictPrincipal W`. -/
theorem asymptoticTransportabilityAssumption_restrictSubvector [Fintype J] [DecidableEq J]
    (W : Set J) [Fintype ↥W] [DecidableEq ↥W] {m : ℕ → ℕ} {ρ : ℝ}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₁_seq : ℕ → Measure 𝒲} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat) :
    AsymptoticTransportabilityAssumption m ρ (fun P ↦ restrictSubvector W (β₁ P)) P₁_seq
      (restrictPrincipal W S₁) ℙn (fun n ω ↦ restrictSubvector W (β_tilde n ω))
      (fun n ω ↦ restrictPrincipal W (S₁_hat n ω)) := by
  let R_W : Matrix ↥W J ℝ := Matrix.of fun j k ↦ if j.1 = k then 1 else 0
  have hR_apply (v : EuclideanSpace ℝ J) : R_W.toEuclideanLin v = restrictSubvector W v := by
    ext j; simp [R_W, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, restrictSubvector_apply]
  have hR_cov : R_W * S₁ * R_Wᵀ = restrictPrincipal W S₁ := by
    ext j₁ j₂; simp [R_W, Matrix.mul_apply, restrictPrincipal_apply]
  have hcomp := tendstoInDistribution_toEuclideanLin_multivariateGaussian hS4.posSemidef R_W
    hS4.tendstoInDistribution_sqrt_m
  simp only [map_zero, hR_cov] at hcomp
  have h_eq : (fun n ω ↦ R_W.toEuclideanLin (√(m n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n))))) =
      fun n ω ↦ √(m n : ℝ) • (restrictSubvector W (β_tilde n ω) -
        restrictSubvector W (β₁ (P₁_seq (m n)))) :=
    funext fun n ↦ funext fun ω ↦ by
      ext j; simp only [hR_apply, restrictSubvector_apply, PiLp.smul_apply, PiLp.sub_apply]
  rw [h_eq] at hcomp
  exact ⟨hS4.rho_pos, hS4.posSemidef.submatrix Subtype.val, hS4.tendsto_ratio, hcomp,
    fun j₁ j₂ _ hε ↦ hS4.tendsto_cov_est j₁.1 j₂.1 hε⟩

end AssumptionS4

/-! ### 2. Three-Way Heterogeneity Partition, Minimum Gap, and Moderate Bias $\kappa$ -/
section HeterogeneityPartition
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]

private lemma tendsto_euclideanSpace_of_coord {K : Type*} [Finite K]
    {u : ℕ → EuclideanSpace ℝ K} {u₀ : EuclideanSpace ℝ K}
    (hcoord : ∀ k : K, Tendsto (fun n : ℕ ↦ (u n).ofLp k) atTop (𝓝 (u₀.ofLp k))) :
    Tendsto u atTop (𝓝 u₀) := by
  cases nonempty_fintype K
  have hcomp := ((PiLp.continuous_toLp 2 (fun _ : K ↦ ℝ)).tendsto u₀.ofLp).comp
    (tendsto_pi_nhds.mpr hcoord)
  have heq : (fun n : ℕ ↦ toLp 2 (fun k : K ↦ (u n).ofLp k)) = u := funext fun _ ↦ by ext; rfl
  have heq0 : toLp 2 u₀.ofLp = u₀ := by ext; rfl
  simpa only [Function.comp_def, heq, heq0] using hcomp

/-- **Drifting heterogeneity sequence** $\beta(P_{1,m_n}) - \beta(P_0)$
(`Supp-EFusion.tex` lines 1280–1283). -/
@[expose] noncomputable def driftingBias (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁_seq : ℕ → Measure 𝒲)
    (m : ℕ → ℕ) (n : ℕ) : EuclideanSpace ℝ J :=
  β₁ (P₁_seq (m n)) - β₀ P₀

/-- Coordinate evaluation of `driftingBias`. -/
@[simp, grind =] theorem driftingBias_apply (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁_seq : ℕ → Measure 𝒲)
    (m : ℕ → ℕ) (n : ℕ) (j : J) :
    (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j =
      (β₁ (P₁_seq (m n))).ofLp j - (β₀ P₀).ofLp j := rfl

/-- Decomposition $\beta(P_{1,m}) - \beta(P_0) = \{\beta(P_{1,m}) - \beta(P_1)\} +
\{\beta(P_1) - \beta(P_0)\}$ (`Supp-EFusion.tex` line 1282). -/
theorem driftingBias_eq_add_externalSummaryBias (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (P₁_seq : ℕ → Measure 𝒲) (m : ℕ → ℕ) (n : ℕ) :
    driftingBias β₀ β₁ P₀ P₁_seq m n =
      (β₁ (P₁_seq (m n)) - β₁ P₁) + externalSummaryBias β₀ β₁ P₀ P₁ := by
  ext j; simp only [driftingBias_apply, PiLp.add_apply, PiLp.sub_apply,
    externalSummaryBias_apply]; ring

/-- **Minimum heterogeneity gap** $d_m = \min_{j \in \mathcal{C}} |\beta_j(P_{1,m}) - \beta_j(P_0)|$
on `C : Set J`, defaulting to `0` when `C = ∅` (`Supp-EFusion.tex` line 1288). -/
noncomputable def minDivergingGap [Fintype J] (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁_seq : ℕ → Measure 𝒲)
    (m : ℕ → ℕ) (C : Set J) (n : ℕ) : ℝ :=
  let _ : Decidable C.Nonempty := Classical.dec _
  if hC : C.Nonempty then
    let _ : Fintype ↥C := @Fintype.ofFinite ↥C Subtype.finite
    have : Nonempty ↥C := hC.to_subtype
    Finset.univ.inf' Finset.univ_nonempty
      fun j : ↥C ↦ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j.1|
  else 0

/-- `minDivergingGap` is always nonnegative. -/
theorem minDivergingGap_nonneg [Fintype J] (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁_seq : ℕ → Measure 𝒲)
    (m : ℕ → ℕ) (C : Set J) (n : ℕ) :
    0 ≤ minDivergingGap β₀ β₁ P₀ P₁_seq m C n := by
  unfold minDivergingGap; split_ifs with hC
  · let _ : Fintype ↥C := @Fintype.ofFinite ↥C Subtype.finite
    have : Nonempty ↥C := hC.to_subtype
    exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ abs_nonneg _
  · exact le_rfl

/-- `minDivergingGap` lower-bounds every coordinate $j \in \mathcal{C}$ of `driftingBias`. -/
theorem minDivergingGap_le [Fintype J] (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁_seq : ℕ → Measure 𝒲)
    (m : ℕ → ℕ) {C : Set J} {j : J} (hj : j ∈ C) (n : ℕ) :
    minDivergingGap β₀ β₁ P₀ P₁_seq m C n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j| := by
  have hC : C.Nonempty := ⟨j, hj⟩
  let _ : Fintype ↥C := @Fintype.ofFinite ↥C Subtype.finite
  unfold minDivergingGap; simp only [hC, ↓reduceDIte]
  exact Finset.inf'_le (f := fun k : ↥C ↦ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp k.1|)
    (Finset.mem_univ ⟨j, hj⟩)

/-- When $\mathcal{C} \neq \emptyset$ and $\sqrt{n}|\beta_j(P_{1,m}) - \beta_j(P_0)| \to +\infty$
for every $j \in \mathcal{C}$, $\sqrt{n} \, d_m \to +\infty$ (`Supp-EFusion.tex` line 1288). -/
theorem tendsto_sqrt_mul_minDivergingGap [Fintype J] {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} {P₁_seq : ℕ → Measure 𝒲} {m : ℕ → ℕ}
    {C : Set J} (hC : C.Nonempty)
    (h_div : ∀ j ∈ C, Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|) atTop atTop) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * minDivergingGap β₀ β₁ P₀ P₁_seq m C n) atTop atTop := by
  let _ : Fintype ↥C := @Fintype.ofFinite ↥C Subtype.finite
  have : Nonempty ↥C := hC.to_subtype
  rw [tendsto_atTop]; intro M
  have hall : ∀ j : ↥C, ∀ᶠ (n : ℕ) in atTop,
      M ≤ √(n : ℝ) * |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j.1| :=
    fun j ↦ (h_div j.1 j.2).eventually (eventually_ge_atTop M)
  filter_upwards [eventually_all.mpr hall] with n hn
  unfold minDivergingGap; simp only [hC, ↓reduceDIte]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : ↥C ↦ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j.1|)
  rw [hj₀]; exact hn j₀

/-- **Zero-padded moderate heterogeneity limit vector** $(0_{\mathcal{A}}, \delta)^\top \in
\mathbb{R}^{\mathcal{A} \cup \mathcal{B}}$ (`Supp-EFusion.tex` lines 1339–1342). -/
noncomputable def padModerateBias (A B : Set J) (δ : EuclideanSpace ℝ ↥B) :
    EuclideanSpace ℝ ↥(A ∪ B) :=
  let _ : DecidablePred (· ∈ B) := Classical.decPred (· ∈ B)
  toLp 2 fun x : ↥(A ∪ B) ↦ if hx : x.1 ∈ B then δ.ofLp ⟨x.1, hx⟩ else 0

/-- Coordinate evaluation of `padModerateBias` on `B`. -/
theorem padModerateBias_apply_mem_B (A B : Set J) (δ : EuclideanSpace ℝ ↥B)
    {x : ↥(A ∪ B)} (hx : x.1 ∈ B) :
    (padModerateBias A B δ).ofLp x = δ.ofLp ⟨x.1, hx⟩ := by
  classical
  simp [padModerateBias, hx]

/-- Coordinate evaluation of `padModerateBias` on `A` when `Disjoint A B`. -/
theorem padModerateBias_apply_mem_A {A B : Set J} (hAB : Disjoint A B)
    (δ : EuclideanSpace ℝ ↥B) {x : ↥(A ∪ B)} (hx : x.1 ∈ A) :
    (padModerateBias A B δ).ofLp x = 0 := by
  classical
  have hxB : x.1 ∉ B := Set.disjoint_left.mp hAB hx
  simp [padModerateBias, hxB]

/-- **Asymptotic bias $\kappa$** of `adaptiveFusionEstimator` under moderate heterogeneity
(`Supp-EFusion.tex` lines 1339–1342). -/
noncomputable def asymptoticModerateBias [Fintype J] (A B : Set J) (S_τβ : Matrix I J ℝ)
    (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) (δ : EuclideanSpace ℝ ↥B) : EuclideanSpace ℝ I :=
  let _ : Fintype ↥(A ∪ B) := @Fintype.ofFinite ↥(A ∪ B) Subtype.finite
  let _ : DecidableEq ↥(A ∪ B) := Classical.typeDecidableEq ↥(A ∪ B)
  (fusionGainMatrix (restrictCols (A ∪ B) S_τβ) (restrictPrincipal (A ∪ B) S_ββ)
    (restrictPrincipal (A ∪ B) S₁) ρ).toEuclideanLin (padModerateBias A B δ)

/-- When $\mathcal{B} = \emptyset$, `asymptoticModerateBias` vanishes. -/
theorem asymptoticModerateBias_empty_right [Fintype J] (A : Set J) (S_τβ : Matrix I J ℝ)
    (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) (δ : EuclideanSpace ℝ ↥(∅ : Set J)) :
    asymptoticModerateBias A (∅ : Set J) S_τβ S_ββ S₁ ρ δ = 0 := by
  have hpad : padModerateBias A (∅ : Set J) δ = 0 := by
    ext x; exact padModerateBias_apply_mem_A (Set.disjoint_empty A) δ (by simpa using x.2)
  unfold asymptoticModerateBias; rw [hpad, map_zero]

/-- Convergence of $\sqrt{n}\{\beta_{\mathcal{A} \cup \mathcal{B}}(P_{1,m}) -
\beta_{\mathcal{A} \cup \mathcal{B}}(P_0)\}$ to `padModerateBias A B δ`. -/
theorem tendsto_sqrt_smul_restrictSubvector_driftingBias_union [Finite J]
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P₀ : Measure 𝒵} {P₁_seq : ℕ → Measure 𝒲} {m : ℕ → ℕ} {A B : Set J} (hAB : Disjoint A B)
    {δ : EuclideanSpace ℝ ↥B}
    (hA : ∀ j ∈ A, Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j) atTop (𝓝 0))
    (hB : ∀ j : ↥B, Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j.1) atTop (𝓝 (δ.ofLp j))) :
    let _ : Fintype ↥(A ∪ B) := @Fintype.ofFinite ↥(A ∪ B) Subtype.finite
    Tendsto
      (fun n : ℕ ↦ √(n : ℝ) • restrictSubvector (A ∪ B) (driftingBias β₀ β₁ P₀ P₁_seq m n))
      atTop (𝓝 (padModerateBias A B δ)) := by
  let _ : Fintype ↥(A ∪ B) := @Fintype.ofFinite ↥(A ∪ B) Subtype.finite
  refine tendsto_euclideanSpace_of_coord fun x ↦ ?_
  rcases x.2 with hxA | hxB
  · rw [padModerateBias_apply_mem_A hAB δ hxA]; exact hA x.1 hxA
  · rw [padModerateBias_apply_mem_B A B δ hxB]; exact hB ⟨x.1, hxB⟩

/-- Automatic rate consequences of $\lambda_n \ge 0$, $d_n \ge 0$ eventually, $\alpha > 0$,
$\lambda_n d_n^\alpha \to +\infty$, and $\lambda_n n^{-\alpha/2} \to 0$: eventually $\lambda_n > 0$,
eventually $d_n > 0$, and $\sqrt{n}\, d_n \to +\infty$. -/
theorem asymptoticTransportability_rate_consequences {lam d : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hlam_nn : ∀ n, 0 ≤ lam n) (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 0 < lam n) ∧ (∀ᶠ n in atTop, 0 < d n) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * d n) atTop atTop := by
  have hlam_pos : ∀ᶠ n in atTop, 0 < lam n := by
    filter_upwards [hlam_d.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    refine lt_of_le_of_ne (hlam_nn n) fun h0 ↦ ?_; rw [← h0, zero_mul] at hn; linarith
  have hd_pos : ∀ᶠ n in atTop, 0 < d n := by
    filter_upwards [hd_nn, hlam_d.eventually (eventually_ge_atTop (1 : ℝ))] with n hdn hn
    refine lt_of_le_of_ne hdn fun h0 ↦ ?_
    rw [← h0, Real.zero_rpow hα.ne', mul_zero] at hn; linarith
  refine ⟨hlam_pos, hd_pos, tendsto_atTop.mpr fun M ↦ ?_⟩
  let R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hRα_pos : 0 < R ^ α := Real.rpow_pos_of_pos hR_pos α
  filter_upwards [hlam_pos, hd_pos, hlam_d.eventually (eventually_ge_atTop (1 : ℝ)),
    hlam_n.eventually (gt_mem_nhds (inv_pos.mpr hRα_pos)), eventually_ge_atTop 1] with
    n hlamn hdn hbig hlt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1 : R ^ α * (lam n * (n : ℝ) ^ (-(α / 2))) < 1 := by
    have := mul_lt_mul_of_pos_left hlt hRα_pos; rwa [mul_inv_cancel₀ hRα_pos.ne'] at this
  have h2 : R ^ α * (n : ℝ) ^ (-(α / 2)) < (d n) ^ α :=
    lt_of_mul_lt_mul_left (show lam n * (R ^ α * (n : ℝ) ^ (-(α / 2))) < lam n * (d n) ^ α by
      linarith [h1.trans_le hbig]) hlamn.le
  have h3 : R ^ α < (√(n : ℝ) * d n) ^ α := by
    have hmul := mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hn_pos (α / 2))
    have hleft : R ^ α * (n : ℝ) ^ (-(α / 2)) * (n : ℝ) ^ (α / 2) = R ^ α := by
      rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hright : (d n) ^ α * (n : ℝ) ^ (α / 2) = (√(n : ℝ) * d n) ^ α := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hdn.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_pos.le, mul_comm ((d n) ^ α)]; congr 2; ring
    linarith
  exact (le_max_left M 1).trans
    ((Real.rpow_lt_rpow_iff hR_pos.le (mul_nonneg (Real.sqrt_nonneg _) hdn.le) hα).mp h3).le

end HeterogeneityPartition

/-! ### 3. Measurability, Matrix-Slutsky, and Unified Subset Drifting Engine -/
section UnifiedDriftingEngine
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ℙn : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (ℙn n)]

private lemma aemeasurable_restrictSubvector {Ω_n : Type*} [MeasurableSpace Ω_n] {P : Measure Ω_n}
    [Finite J] (W : Set J) {f : Ω_n → EuclideanSpace ℝ J} (hf : AEMeasurable f P) :
    AEMeasurable (fun ω ↦ restrictSubvector W (f ω)) P := by
  let _ : Fintype ↥W := @Fintype.ofFinite ↥W Subtype.finite
  have hcont : Continuous (restrictSubvector W : EuclideanSpace ℝ J → EuclideanSpace ℝ ↥W) :=
    (PiLp.continuous_toLp 2 (fun _ : ↥W ↦ ℝ)).comp
      (continuous_pi fun j : ↥W ↦ (continuous_apply j.1).comp (PiLp.continuous_ofLp 2 _))
  exact hcont.measurable.comp_aemeasurable hf

private lemma aemeasurable_restrictCols {Ω_n : Type*} [MeasurableSpace Ω_n] {P : Measure Ω_n}
    (W : Set J) {f : Ω_n → Matrix I J ℝ} (hf : AEMeasurable f P) :
    AEMeasurable (fun ω ↦ restrictCols W (f ω)) P := by
  have hmeas : Measurable (restrictCols (I := I) W) :=
    Matrix.measurable_iff.mpr fun i j ↦ Matrix.measurable_apply (i := i) (j := j.1)
  exact hmeas.comp_aemeasurable hf

private lemma aemeasurable_restrictPrincipal {Ω_n : Type*} [MeasurableSpace Ω_n] {P : Measure Ω_n}
    (W : Set J) {f : Ω_n → Matrix J J ℝ} (hf : AEMeasurable f P) :
    AEMeasurable (fun ω ↦ restrictPrincipal W (f ω)) P := by
  have hmeas : Measurable (restrictPrincipal W) :=
    Matrix.measurable_iff.mpr fun j₁ j₂ ↦ Matrix.measurable_apply (i := j₁.1) (j := j₂.1)
  exact hmeas.comp_aemeasurable hf

private lemma aemeasurable_fusionGainMatrix [Fintype J] [DecidableEq J] {Ω_n : Type*}
    [MeasurableSpace Ω_n] {P : Measure Ω_n} {S_τβ_hat : Ω_n → Matrix I J ℝ}
    {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ} {ρ : ℝ} (hS_τβ : AEMeasurable S_τβ_hat P)
    (hS_ββ : AEMeasurable S_ββ_hat P) (hS₁ : AEMeasurable S₁_hat P) :
    AEMeasurable (fun ω ↦ fusionGainMatrix (S_τβ_hat ω) (S_ββ_hat ω) (S₁_hat ω) ρ) P := by
  let Sτβ' := hS_τβ.mk S_τβ_hat; let Sββ' := hS_ββ.mk S_ββ_hat; let S₁' := hS₁.mk S₁_hat
  have hM : Measurable (fun ω ↦ ρ⁻¹ • S₁' ω + Sββ' ω) := Matrix.measurable_iff.mpr fun j₁ j₂ ↦
    (((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hS₁.measurable_mk).const_mul ρ⁻¹).add
      ((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hS_ββ.measurable_mk)
  refine ⟨fun ω ↦ fusionGainMatrix (Sτβ' ω) (Sββ' ω) (S₁' ω) ρ,
    TauCeti.measurable_matrix_mul.comp
      (hS_τβ.measurable_mk.prodMk (TauCeti.measurable_matrix_inv.comp hM)), ?_⟩
  filter_upwards [hS_τβ.ae_eq_mk, hS_ββ.ae_eq_mk, hS₁.ae_eq_mk] with ω h1 h2 h3; rw [h1, h2, h3]

private lemma aemeasurable_dataFusedEfficientEstimator [Finite I] [Fintype J] [DecidableEq J]
    {Ω_n : Type*} [MeasurableSpace Ω_n] {P : Measure Ω_n} {ρ : ℝ}
    {τ_int : Ω_n → EuclideanSpace ℝ I} {β_int β_tilde : Ω_n → EuclideanSpace ℝ J}
    {S_τβ_hat : Ω_n → Matrix I J ℝ} {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ}
    (hτ : AEMeasurable τ_int P) (hβ_int : AEMeasurable β_int P) (hβ_tilde : AEMeasurable β_tilde P)
    (hS_τβ : AEMeasurable S_τβ_hat P) (hS_ββ : AEMeasurable S_ββ_hat P)
    (hS₁ : AEMeasurable S₁_hat P) :
    AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int ω) (β_int ω) (β_tilde ω)
      (S_τβ_hat ω) (S_ββ_hat ω) (S₁_hat ω) ρ) P := by
  classical
  cases nonempty_fintype I
  have hM := aemeasurable_fusionGainMatrix hS_τβ hS_ββ hS₁ (ρ := ρ)
  let M' := hM.mk _; let bi' := hβ_int.mk β_int; let bt' := hβ_tilde.mk β_tilde
  have hlin_meas : Measurable (fun ω ↦ (M' ω).toEuclideanLin (bi' ω - bt' ω)) := by
    have h_eq : (fun ω ↦ (M' ω).toEuclideanLin (bi' ω - bt' ω)) = fun ω ↦
        toLp 2 fun i : I ↦ ∑ j : J, M' ω i j * (bi' ω - bt' ω).ofLp j := by
      ext ω i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [h_eq]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hM.measurable_mk).mul
          (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
            (hβ_int.measurable_mk.sub hβ_tilde.measurable_mk)))
  refine hτ.sub ⟨_, hlin_meas, ?_⟩
  filter_upwards [hM.ae_eq_mk, hβ_int.ae_eq_mk, hβ_tilde.ae_eq_mk] with ω h1 h2 h3; rw [h1, h2, h3]

private lemma norm_toEuclideanLin_le_entryBound {K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    {A : Matrix I K ℝ} {η : ℝ} (hη : 0 ≤ η) (hA : ∀ i k, |A i k| ≤ η) (v : EuclideanSpace ℝ K) :
    ‖A.toEuclideanLin v‖ ≤ √(Fintype.card I : ℝ) * (Fintype.card K : ℝ) * η * ‖v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2; rw [PiLp.norm_sq_eq_of_L2]
  have hrow (i : I) : ‖(A.toEuclideanLin v).ofLp i‖ ≤ (Fintype.card K : ℝ) * η * ‖v‖ := by
    simp only [Real.norm_eq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    calc |∑ k : K, A i k * v.ofLp k|
        ≤ ∑ k : K, |A i k * v.ofLp k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : K, η * ‖v‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hA i k) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k)
            (abs_nonneg _) hη
      _ = (Fintype.card K : ℝ) * η * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  calc ∑ i : I, ‖(A.toEuclideanLin v).ofLp i‖ ^ 2
      ≤ ∑ _i : I, ((Fintype.card K : ℝ) * η * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    _ = (√(Fintype.card I : ℝ) * (Fintype.card K : ℝ) * η * ‖v‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow, mul_pow, mul_pow,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

private lemma tendsto_measureReal_matrix_apply_det_sub_lim {K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] {M_hat : (n : ℕ) → Ω n → Matrix I K ℝ} {M : Matrix I K ℝ}
    (hM_prob : ∀ i k, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |M_hat n ω i k - M i k|})
      atTop (𝓝 0))
    {v : ℕ → EuclideanSpace ℝ K} {v₀ : EuclideanSpace ℝ K} (hv : Tendsto v atTop (𝓝 v₀))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ ‖(M_hat n ω).toEuclideanLin (v n) - M.toEuclideanLin v₀‖}) atTop (𝓝 0) := by
  let R : ℝ := ‖v₀‖ + 1; have hR_pos : 0 < R := by positivity
  let C : ℝ := √(Fintype.card I : ℝ) * (Fintype.card K : ℝ) + 1; have hC_pos : 0 < C := by
    positivity
  let η : ℝ := (ε / 2) / (C * R); have hη_pos : 0 < η :=
    div_pos (half_pos hε) (mul_pos hC_pos hR_pos)
  have hsum : Tendsto (fun n ↦ ∑ p : I × K,
      (ℙn n).real {ω | η ≤ |M_hat n ω p.1 p.2 - M p.1 p.2|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (I × K)) fun p _ ↦
      hM_prob p.1 p.2 η hη_pos
  have hnorm_v : ∀ᶠ n in atTop, ‖v n‖ ≤ R := by
    filter_upwards [((continuous_norm.tendsto v₀).comp hv).eventually
      (gt_mem_nhds (show ‖v₀‖ < R by dsimp only [R]; linarith))] with n hn; exact hn.le
  have hdet : ∀ᶠ n in atTop, ‖M.toEuclideanLin (v n - v₀)‖ < ε / 2 := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ K ↦ ‖M.toEuclideanLin (x - v₀)‖) :=
      continuous_norm.comp (M.toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const))
    have hlim : Tendsto (fun n ↦ ‖M.toEuclideanLin (v n - v₀)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, map_zero, norm_zero] using (hcont.tendsto v₀).comp hv
    exact hlim.eventually (gt_mem_nhds (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hnorm_v, hdet] with n hvn hMn
  calc (ℙn n).real {ω | ε ≤ ‖(M_hat n ω).toEuclideanLin (v n) - M.toEuclideanLin v₀‖}
      ≤ (ℙn n).real (⋃ p : I × K, {ω | η ≤ |M_hat n ω p.1 p.2 - M p.1 p.2|}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [mem_ofPred_eq, Set.mem_iUnion] at hω ⊢; by_contra! hlt
        have hdecomp : (M_hat n ω).toEuclideanLin (v n) - M.toEuclideanLin v₀ =
            (M_hat n ω - M).toEuclideanLin (v n) + M.toEuclideanLin (v n - v₀) := by
          simp only [map_sub, LinearMap.sub_apply]; abel
        have h1 : ‖(M_hat n ω - M).toEuclideanLin (v n)‖ ≤ C * η * R :=
          (norm_toEuclideanLin_le_entryBound hη_pos.le (fun i k ↦ (hlt (i, k)).le) (v n)).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hη_pos.le) hvn
              (norm_nonneg _) (by positivity))
        have h2 : C * η * R = ε / 2 := by dsimp only [η]; field_simp [hC_pos.ne', hR_pos.ne']
        rw [hdecomp] at hω
        linarith [norm_add_le ((M_hat n ω - M).toEuclideanLin (v n)) (M.toEuclideanLin (v n - v₀))]
    _ ≤ ∑ p : I × K, (ℙn n).real {ω | η ≤ |M_hat n ω p.1 p.2 - M p.1 p.2|} :=
        measureReal_iUnion_fintype_le _

private lemma tight_sqrt_n_centered_discrepancy [Fintype J] [DecidableEq J] {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₁_seq : ℕ → Measure 𝒲} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0)) :
    ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop, (ℙn n).real {ω | M ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀) -
        √(n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))‖} < δ := by
  have hExt := hS4.toExternalSummaryAssumption_centered (β₀ P₀)
  have hZ_indep_c (n : ℕ) :
      IndepFun (Z n) (fun ω ↦ β_tilde n ω - (β₁ (P₁_seq (m n)) - β₀ P₀)) (ℙn n) :=
    (hZ_indep_ext n).comp measurable_id (continuous_id.sub continuous_const).measurable
  have hdist := tendstoInDistribution_sqrt_n_beta_int_sub_beta_tilde hExt hη_mem hZ_indep hZ_meas
    hZ_ident hZ_indep_c (fun n ↦ (hβ_meas n).sub_const _) hβ_int_meas h_β_lin
  intro δ hδ
  obtain ⟨R, hR1, hR_ev⟩ := eventually_measureReal_norm_ge_lt_of_tendstoInDistribution hdist hδ
  refine ⟨R, by linarith, ?_⟩
  filter_upwards [hR_ev] with n hn
  have hset : {ω : Ω n | R ≤ ‖√(n : ℝ) • (β_int n ω - β₀ P₀) -
        √(n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))‖} =
      {ω : Ω n | R ≤ ‖√(n : ℝ) • (β_int n ω - β₀ P₀) -
        √(n : ℝ) • (β_tilde n ω - (β₁ (P₁_seq (m n)) - β₀ P₀) - β₀ P₀)‖} := by
    ext ω
    have heq : β_tilde n ω - (β₁ (P₁_seq (m n)) - β₀ P₀) - β₀ P₀ =
        β_tilde n ω - β₁ (P₁_seq (m n)) := by abel
    simp only [mem_ofPred_eq, heq]
  rw [hset]; exact hn

private lemma tendstoInDistribution_subsetEfficientEstimator_drifting [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₁_seq : ℕ → Measure 𝒲} {φ_eff : I → Lp ℝ 2 P₀}
    {η_eff : J → Lp ℝ 2 P₀} {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {S₁ : Matrix J J ℝ} {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    (W : Set J) [Fintype ↥W] [DecidableEq ↥W] (v_W : EuclideanSpace ℝ ↥W)
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (h_bias_W : Tendsto
      (fun n : ℕ ↦ √(n : ℝ) • restrictSubvector W (driftingBias β₀ β₁ P₀ P₁_seq m n))
      atTop (𝓝 v_W))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (subsetEfficientEstimator W (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) -
      (fusionGainMatrix (restrictCols W (l2InnerMatrix P₀ φ_eff η_eff))
        (restrictPrincipal W (l2CovMatrix P₀ η_eff)) (restrictPrincipal W S₁) ρ).toEuclideanLin v_W)
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (subsetEfficiencyBound W (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  let κ_W := (fusionGainMatrix (restrictCols W (l2InnerMatrix P₀ φ_eff η_eff))
    (restrictPrincipal W (l2CovMatrix P₀ η_eff)) (restrictPrincipal W S₁) ρ).toEuclideanLin v_W
  let β₀_W : Measure 𝒵 → EuclideanSpace ℝ ↥W := fun P ↦ restrictSubvector W (β₀ P)
  let β₁_W_const : Measure 𝒵 → EuclideanSpace ℝ ↥W := fun _ ↦ restrictSubvector W (β₀ P₀)
  let η_W : ↥W → Lp ℝ 2 P₀ := fun j ↦ η_eff j.1
  let b_W (n : ℕ) := restrictSubvector W (driftingBias β₀ β₁ P₀ P₁_seq m n)
  let β_tilde_W_c (n : ℕ) (ω : Ω n) := restrictSubvector W (β_tilde n ω) - b_W n
  have hF : (inferInstance : Fintype ↥W) = @Fintype.ofFinite ↥W Subtype.finite :=
    Subsingleton.elim _ _
  have hD : (inferInstance : DecidableEq ↥W) = Classical.typeDecidableEq ↥W :=
    Subsingleton.elim _ _
  have hExt_W : ExternalSummaryAssumption m ρ (β₁_W_const P₀) (restrictPrincipal W S₁) ℙn
      β_tilde_W_c (fun n ω ↦ restrictPrincipal W (S₁_hat n ω)) :=
    (asymptoticTransportabilityAssumption_restrictSubvector W
      hS4).toExternalSummaryAssumption_centered (restrictSubvector W (β₀ P₀))
  have hCov_W : l2CovMatrix P₀ η_W = restrictPrincipal W (l2CovMatrix P₀ η_eff) := by ext j₁ j₂; rfl
  have hInner_W : l2InnerMatrix P₀ φ_eff η_W = restrictCols W (l2InnerMatrix P₀ φ_eff η_eff) := by
    ext i j; rfl
  have hZ_indep_W (n : ℕ) : IndepFun (Z n) (β_tilde_W_c n) (ℙn n) := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ J ↦ restrictSubvector W v - b_W n) :=
      ((PiLp.continuous_toLp 2 (fun _ : ↥W ↦ ℝ)).comp (continuous_pi fun j : ↥W ↦
        (continuous_apply j.1).comp (PiLp.continuous_ofLp 2 _))).sub continuous_const
    exact (hZ_indep_ext n).comp measurable_id hcont.measurable
  have hβ_c_meas (n : ℕ) := (aemeasurable_restrictSubvector W (hβ_meas n)).sub_const (b_W n)
  have hβ_int_W_meas (n : ℕ) := aemeasurable_restrictSubvector W (hβ_int_meas n)
  have hS_τβ_W_meas (n : ℕ) := aemeasurable_restrictCols W (hS_τβ_meas n)
  have hS_ββ_W_meas (n : ℕ) := aemeasurable_restrictPrincipal W (hS_ββ_meas n)
  have hS₁_W_meas (n : ℕ) := aemeasurable_restrictPrincipal W (hS₁_meas n)
  have hsub_eq (n : ℕ) (ω : Ω n) : subsetEfficientEstimator W (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ =
      dataFusedEfficientEstimator (τ_int n ω) (restrictSubvector W (β_int n ω))
        (restrictSubvector W (β_tilde n ω)) (restrictCols W (S_τβ_hat n ω))
        (restrictPrincipal W (S_ββ_hat n ω)) (restrictPrincipal W (S₁_hat n ω)) ρ := by
    rw [subsetEfficientEstimator_def]; cases hF; cases hD; rfl
  have h_eff_W_meas (n : ℕ) : AEMeasurable (fun ω ↦ subsetEfficientEstimator W (τ_int n ω)
      (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n) := by
    simp_rw [hsub_eq]
    exact aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n) (hβ_int_W_meas n)
      (aemeasurable_restrictSubvector W (hβ_meas n)) (hS_τβ_W_meas n) (hS_ββ_W_meas n)
      (hS₁_W_meas n)
  have h_clt_c := tendstoInDistribution_dataFusedEfficientEstimator hExt_W
    (show IsUnbiasedSummary β₀_W β₁_W_const P₀ P₀ from rfl)
    (hCov_W ▸ posDef_restrictPrincipal hS_ββ_pos) hφ_mem (fun j ↦ hη_mem j.1) hZ_indep hZ_meas
    hZ_ident hZ_indep_W hβ_c_meas hβ_int_W_meas h_τ_lin
    (tendsto_measureReal_restrictSubvector_lin W h_β_lin)
    (fun i j _ hδ ↦ h_τβ_prob i j.1 _ hδ) (fun j₁ j₂ _ hδ ↦ h_ββ_prob j₁.1 j₂.1 _ hδ)
    (fun n ↦ aemeasurable_fusionGainMatrix (hS_τβ_W_meas n) (hS_ββ_W_meas n) (hS₁_W_meas n))
    (fun n ↦ aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n) (hβ_int_W_meas n)
      (hβ_c_meas n) (hS_τβ_W_meas n) (hS_ββ_W_meas n) (hS₁_W_meas n))
  have hB_eq : dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_W)
        (l2CovMatrix P₀ η_W) (restrictPrincipal W S₁) ρ =
      subsetEfficiencyBound W (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
        (l2CovMatrix P₀ η_eff) S₁ ρ := by
    rw [subsetEfficiencyBound_def, hInner_W, hCov_W]; cases hF; cases hD; rfl
  rw [hB_eq] at h_clt_c
  have hPD_W : (ρ⁻¹ • restrictPrincipal W S₁ + restrictPrincipal W (l2CovMatrix P₀ η_eff)).PosDef :=
    posDef_inv_smul_add_of_posSemidef_of_posDef hS4.rho_pos (hS4.posSemidef.submatrix Subtype.val)
      (posDef_restrictPrincipal (A := W) hS_ββ_pos)
  have hM_W_prob : ∀ i (j : ↥W), ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |fusionGainMatrix (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
          (restrictPrincipal W (S₁_hat n ω)) ρ i j -
        fusionGainMatrix (restrictCols W (l2InnerMatrix P₀ φ_eff η_eff))
          (restrictPrincipal W (l2CovMatrix P₀ η_eff)) (restrictPrincipal W S₁) ρ i j|})
      atTop (𝓝 0) :=
    fun i j _ hε ↦ tendsto_measureReal_fusionGainMatrix_sub_ge hPD_W
      (fun i' j' _ hδ ↦ h_τβ_prob i' j'.1 _ hδ) (fun j₁ j₂ _ hδ ↦ h_ββ_prob j₁.1 j₂.1 _ hδ)
      (fun j₁ j₂ _ hδ ↦ hS4.tendsto_cov_est j₁.1 j₂.1 hδ) i j hε
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_clt_c
    (fun n ↦ (((h_eff_W_meas n).sub_const (τ P₀)).const_smul √(n : ℝ)).sub_const κ_W)
    fun ε hε ↦ ?_
  refine (tendsto_measureReal_matrix_apply_det_sub_lim hM_W_prob h_bias_W hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, dist_eq_norm]
  have hadd : subsetEfficientEstimator W (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ =
      dataFusedEfficientEstimator (τ_int n ω) (restrictSubvector W (β_int n ω)) (β_tilde_W_c n ω)
        (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
        (restrictPrincipal W (S₁_hat n ω)) ρ +
      (fusionGainMatrix (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
        (restrictPrincipal W (S₁_hat n ω)) ρ).toEuclideanLin (b_W n) := by
    have h := dataFusedEfficientEstimator_add_bias (τ_int n ω) (restrictSubvector W (β_int n ω))
      (β_tilde_W_c n ω) (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
      (restrictPrincipal W (S₁_hat n ω)) ρ (b_W n)
    rw [sub_add_cancel, dataFusedAsymptoticBias_def] at h; rw [hsub_eq, h]
  have hdiff : √(n : ℝ) • (subsetEfficientEstimator W (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) - κ_W -
      √(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω) (restrictSubvector W (β_int n ω))
        (β_tilde_W_c n ω) (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
        (restrictPrincipal W (S₁_hat n ω)) ρ - τ P₀) =
      (fusionGainMatrix (restrictCols W (S_τβ_hat n ω)) (restrictPrincipal W (S_ββ_hat n ω))
        (restrictPrincipal W (S₁_hat n ω)) ρ).toEuclideanLin (√(n : ℝ) • b_W n) - κ_W := by
    rw [hadd, LinearMap.map_smul, add_sub_right_comm, smul_add]; abel
  exact iff_of_eq (congrArg (fun x ↦ ε ≤ ‖x‖) hdiff.symm)

private lemma adaptive_weights_and_tightness_of_drifting [Fintype J] [DecidableEq J]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₁_seq : ℕ → Measure 𝒲} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {W C : Set J} [Fintype ↥W] {v_W : EuclideanSpace ℝ ↥W} {lam d : ℕ → ℝ} {α : ℝ}
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hWC_union : W ∪ C = Set.univ)
    (h_bias_W : Tendsto
      (fun n : ℕ ↦ √(n : ℝ) • restrictSubvector W (driftingBias β₀ β₁ P₀ P₁_seq m n))
      atTop (𝓝 v_W))
    (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_le : ∀ j ∈ C, ∀ᶠ n in atTop, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0))
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0)) :
    (∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0)) ∧
    (∀ j ∉ W, Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0)) ∧
    (∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (ℙn n).real {ω | M ≤ ‖√(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω)‖} < δ) := by
  have htight_c := tight_sqrt_n_centered_discrepancy hS4 hη_mem hZ_indep hZ_meas hZ_ident
    hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  have hlam_n' : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-α / 2)) atTop (𝓝 0) := by
    simpa only [neg_div] using hlam_n
  obtain ⟨hlam_pos, hd_pos, hsqrt_d⟩ :=
    asymptoticTransportability_rate_consequences hα hlam_nn hd_nn hlam_d hlam_n
  have hbias_bdd : ∀ᶠ (n : ℕ) in atTop,
      ‖√(n : ℝ) • restrictSubvector W (driftingBias β₀ β₁ P₀ P₁_seq m n)‖ ≤ ‖v_W‖ + 1 := by
    filter_upwards [((continuous_norm.tendsto v_W).comp h_bias_W).eventually
      (gt_mem_nhds (show ‖v_W‖ < ‖v_W‖ + 1 by linarith))] with n hn; exact hn.le
  have htight_W : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (ℙn n).real {ω | M ≤ ‖√(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω)‖} < δ := by
    intro δ hδ; obtain ⟨R, hR_pos, hR_ev⟩ := htight_c δ hδ
    refine ⟨R + (‖v_W‖ + 1), by positivity, ?_⟩
    filter_upwards [hR_ev, hbias_bdd] with n hn_R hn_b
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hn_R
    simp only [mem_ofPred_eq] at hω ⊢
    have hsplit : √(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω) =
        restrictSubvector W (√(n : ℝ) • (β_int n ω - β₀ P₀) -
          √(n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))) -
        √(n : ℝ) • restrictSubvector W (driftingBias β₀ β₁ P₀ P₁_seq m n) := by
      ext j; simp only [PiLp.smul_apply, PiLp.sub_apply, restrictSubvector_apply,
        driftingBias_apply, smul_eq_mul]; ring
    have hle : ‖√(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω)‖ ≤
        ‖√(n : ℝ) • (β_int n ω - β₀ P₀) - √(n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))‖ +
          ‖√(n : ℝ) • restrictSubvector W (driftingBias β₀ β₁ P₀ P₁_seq m n)‖ := by
      rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add (norm_restrictSubvector_le W _) le_rfl)
    linarith
  have ha_in : ∀ j ∈ W, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0) := by
    intro j hj
    refine tendsto_measureReal_adaptiveWeight_one_of_root_n hα hlam_nn hlam_n' fun δ hδ ↦ ?_
    obtain ⟨M, hM_pos, hM_ev⟩ := htight_W δ hδ; refine ⟨M, hM_pos, ?_⟩
    filter_upwards [hM_ev] with n hn
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have h1 := PiLp.norm_apply_le (√(n : ℝ) • restrictSubvector W (β_int n ω - β_tilde n ω)) ⟨j, hj⟩
    simp only [PiLp.smul_apply, PiLp.sub_apply, restrictSubvector_apply, Real.norm_eq_abs,
      smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    rw [abs_sub_comm] at h1; exact hω.trans h1
  have ha_out : ∀ j ∉ W, Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0) := by
    intro j hjW
    have hjC : j ∈ C := (show j ∈ W ∪ C by rw [hWC_union]; trivial).resolve_left hjW
    refine tendsto_measureReal_adaptiveWeight_eq_zero_of_gap hα hlam_pos hd_pos hlam_d ?_
    rw [Metric.tendsto_nhds]; intro η hη; obtain ⟨R, hR_pos, hR_ev⟩ := htight_c η hη
    have hbig : ∀ᶠ (n : ℕ) in atTop, 2 * R ≤ √(n : ℝ) * d n :=
      hsqrt_d.eventually (eventually_ge_atTop (2 * R))
    filter_upwards [hR_ev, hd_le j hjC, hbig, eventually_ge_atTop 1] with n hn_R hdn_le hn_big hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hn_R
    simp only [mem_ofPred_eq] at hω ⊢
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have htri : |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j| -
        |((β_int n ω - β₀ P₀) - (β_tilde n ω - β₁ (P₁_seq (m n)))).ofLp j| ≤
        |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j| := by
      have hid : (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j -
          ((β_int n ω - β₀ P₀) - (β_tilde n ω - β₁ (P₁_seq (m n)))).ofLp j =
          (β_tilde n ω).ofLp j - (β_int n ω).ofLp j := by
        simp only [driftingBias_apply, PiLp.sub_apply]; ring
      rw [← hid]; exact abs_sub_abs_le_abs_sub _ _
    have hcoord_le : √(n : ℝ) *
        |((β_int n ω - β₀ P₀) - (β_tilde n ω - β₁ (P₁_seq (m n)))).ofLp j| ≤
        ‖√(n : ℝ) • (β_int n ω - β₀ P₀) -
          √(n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))‖ := by
      have h1 := PiLp.norm_apply_le (√(n : ℝ) • (β_int n ω - β₀ P₀) -
        √(n : ℝ) • (β_tilde n ω - β₁ (P₁_seq (m n)))) j
      simp only [PiLp.sub_apply, PiLp.smul_apply, Real.norm_eq_abs, smul_eq_mul, ← mul_sub,
        abs_mul, abs_of_nonneg hsqrt_pos.le] at h1; exact h1
    have hmul := mul_lt_mul_of_pos_left
      (show d n / 2 < |((β_int n ω - β₀ P₀) - (β_tilde n ω - β₁ (P₁_seq (m n)))).ofLp j| by
        linarith) hsqrt_pos
    linarith
  exact ⟨ha_in, ha_out, htight_W⟩

end UnifiedDriftingEngine

/-! ### 4. Proposition S1 (`Supp-EFusion.tex` lines 1301–1304) -/
section PropositionS1
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ℙn : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (ℙn n)] {P₀ : Measure 𝒵}
  {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
  {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₁_seq : ℕ → Measure 𝒲}
  {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
  {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ}
  {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
  {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
  {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}

/-- **Proposition S1 (Asymptotic Normality and Efficiency, `Supp-EFusion.tex` lines 1301–1304)**:
under Assumption S4 with $\sqrt{n}\{\beta(P_{1,m}) - \beta(P_0)\} \to 0$,
`dataFusedEfficientEstimator` attains the Theorem 2 efficiency bound $B$. -/
theorem tendstoInDistribution_dataFusedEfficientEstimator_of_asymptoticTransportable
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (h_bias_zero : Tendsto (fun n : ℕ ↦ √(n : ℝ) • driftingBias β₀ β₁ P₀ P₁_seq m n) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  let β₁_const : Measure 𝒵 → EuclideanSpace ℝ J := fun _ ↦ β₀ P₀
  let b (n : ℕ) := driftingBias β₀ β₁ P₀ P₁_seq m n
  let β_c (n : ℕ) (ω : Ω n) := β_tilde n ω - b n
  have hExt : ExternalSummaryAssumption m ρ (β₁_const P₀) S₁ ℙn β_c S₁_hat :=
    hS4.toExternalSummaryAssumption_centered (β₀ P₀)
  have hZ_indep_c (n : ℕ) : IndepFun (Z n) (β_c n) (ℙn n) :=
    (hZ_indep_ext n).comp measurable_id (continuous_id.sub continuous_const).measurable
  have hβ_c_meas (n : ℕ) := (hβ_meas n).sub_const (b n)
  have h_eff_meas (n : ℕ) := aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n)
    (hβ_int_meas n) (hβ_meas n) (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n) (ρ := ρ)
  have h_clt_c := tendstoInDistribution_dataFusedEfficientEstimator hExt
    (show IsUnbiasedSummary β₀ β₁_const P₀ P₀ from rfl) hS_ββ_pos hφ_mem hη_mem hZ_indep hZ_meas
    hZ_ident hZ_indep_c hβ_c_meas hβ_int_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob
    (fun n ↦ aemeasurable_fusionGainMatrix (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n))
    (fun n ↦ aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n) (hβ_int_meas n) (hβ_c_meas n)
      (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n))
  have hPD := posDef_inv_smul_add_of_posSemidef_of_posDef hS4.rho_pos hS4.posSemidef hS_ββ_pos
  have hM_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ i j -
        fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ i j|})
      atTop (𝓝 0) :=
    fun i j _ hε ↦ tendsto_measureReal_fusionGainMatrix_sub_ge hPD h_τβ_prob h_ββ_prob
      (fun j₁ j₂ _ hδ ↦ hS4.tendsto_cov_est j₁ j₂ hδ) i j hε
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_clt_c
    (fun n ↦ ((h_eff_meas n).sub_const (τ P₀)).const_smul √(n : ℝ)) fun ε hε ↦ ?_
  refine (tendsto_measureReal_matrix_apply_det_sub_lim hM_prob h_bias_zero hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, dist_eq_norm, map_zero, sub_zero]
  have hadd := dataFusedEfficientEstimator_add_bias (τ_int n ω) (β_int n ω) (β_c n ω)
    (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ (b n)
  rw [sub_add_cancel, dataFusedAsymptoticBias_def] at hadd
  have hdiff : √(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) -
      √(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_c n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) =
      (fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ).toEuclideanLin
        (√(n : ℝ) • b n) := by
    rw [hadd, LinearMap.map_smul, add_sub_right_comm, smul_add]; abel
  rw [hdiff]

/-- **Proposition S1 (Consistency, `Supp-EFusion.tex` lines 1301–1304)**:
under Assumption S4 with $\mathcal{B} = \mathcal{C} = \emptyset$, `dataFusedEfficientEstimator` is
consistent in probability for $\tau(P_0)$. -/
theorem tendsto_measureReal_dataFusedEfficientEstimator_of_asymptoticTransportable
    [Fintype I] [Fintype J] [DecidableEq J] [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (h_bias_zero : Tendsto (fun n : ℕ ↦ √(n : ℝ) • driftingBias β₀ β₁ P₀ P₁_seq m n) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀‖}) atTop (𝓝 0) := by
  classical
  have hclt := tendstoInDistribution_dataFusedEfficientEstimator_of_asymptoticTransportable hS4
    h_bias_zero hS_ββ_pos hφ_mem hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext hτ_int_meas
    hβ_int_meas hβ_meas hS_τβ_meas hS_ββ_meas hS₁_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob
  have htight : ∀ η > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤
      ‖√(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀)‖} < η := fun η hη ↦ by
    obtain ⟨R, hR1, hev⟩ := eventually_measureReal_norm_ge_lt_of_tendstoInDistribution hclt hη
    exact ⟨R, by linarith, hev⟩
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine (tendsto_measureReal_norm_smul_ge_zero_of_tight hinv_sqrt htight hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  congr 1; ext ω; simp only [mem_ofPred_eq, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]

end PropositionS1

/-! ### 5. Theorem S1 and Theorem S2 (Moderate Heterogeneity) -/
section TheoremsS1AndS2
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ℙn : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (ℙn n)] {P₀ : Measure 𝒵}
  {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
  {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₁_seq : ℕ → Measure 𝒲}
  {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
  {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ}
  {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
  {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
  {S_ττ_hat : (n : ℕ) → Ω n → Matrix I I ℝ}
  {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
  {A B C : Set J} {δ : EuclideanSpace ℝ ↥B} {lam d : ℕ → ℝ} {α : ℝ}

/-- **Theorem S2 (Subset Equivalence on $\mathcal{A} \cup \mathcal{B}$, `Supp-EFusion.tex`
lines 1334–1348, 1437–1474)**: `adaptiveFusionEstimator` is $\sqrt{n}$-equivalent to
`subsetEfficientEstimator (A ∪ B)`. -/
theorem tendsto_measureReal_sqrt_n_adaptiveFusion_sub_subset_AB [Fintype I] [Fintype J]
    [DecidableEq J] [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hAB_disj : Disjoint A B) (hABC_union : A ∪ B ∪ C = Set.univ)
    (hA : ∀ j ∈ A, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j)
      atTop (𝓝 0))
    (hB : ∀ j : ↥B, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j.1)
      atTop (𝓝 (δ.ofLp j)))
    (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_le : ∀ j ∈ C, ∀ᶠ n in atTop, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
        subsetEfficientEstimator (A ∪ B) (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)‖}) atTop (𝓝 0) := by
  let _ : Fintype ↥(A ∪ B) := @Fintype.ofFinite ↥(A ∪ B) Subtype.finite
  have h_bias_AB := tendsto_sqrt_smul_restrictSubvector_driftingBias_union hAB_disj hA hB
  obtain ⟨ha_in, ha_out, htight_AB⟩ := adaptive_weights_and_tightness_of_drifting (W := A ∪ B)
    (C := C) (v_W := padModerateBias A B δ) hS4 hABC_union h_bias_AB hd_nn hd_le hα hlam_nn hlam_d
    hlam_n hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  have hD₀ := posDef_inv_smul_add_of_posSemidef_of_posDef hS4.rho_pos hS4.posSemidef hS_ββ_pos
  exact tendsto_measureReal_sqrt_n_adaptiveFusionEstimator_sub_subset hD₀ ha_in ha_out
    h_τβ_prob h_ββ_prob (fun j₁ j₂ _ hδ ↦ hS4.tendsto_cov_est j₁ j₂ hδ) htight_AB

/-- **Theorem S2 (Asymptotic Normality with Moderate-Heterogeneity Bias $\kappa$,
`Supp-EFusion.tex` lines 1334–1348)**:
$\sqrt{n}(\hat{\tau}_{\mathrm{adf}} - \tau(P_0)) - \kappa \xrightarrow{d}
N(0, B^{\mathcal{A} \cup \mathcal{B}})$. -/
theorem tendstoInDistribution_adaptiveFusionEstimator_moderateHeterogeneity [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hAB_disj : Disjoint A B) (hABC_union : A ∪ B ∪ C = Set.univ)
    (hA : ∀ j ∈ A, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j)
      atTop (𝓝 0))
    (hB : ∀ j : ↥B, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j.1)
      atTop (𝓝 (δ.ofLp j)))
    (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_le : ∀ j ∈ C, ∀ᶠ n in atTop, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) -
      asymptoticModerateBias A B (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ δ)
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (subsetEfficiencyBound (A ∪ B) (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  let _ : Fintype ↥(A ∪ B) := @Fintype.ofFinite ↥(A ∪ B) Subtype.finite
  let _ : DecidableEq ↥(A ∪ B) := Classical.typeDecidableEq ↥(A ∪ B)
  have h_sub_clt := tendstoInDistribution_subsetEfficientEstimator_drifting (A ∪ B)
    (padModerateBias A B δ) hS4 (tendsto_sqrt_smul_restrictSubvector_driftingBias_union hAB_disj hA
      hB) hS_ββ_pos hφ_mem hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext hτ_int_meas hβ_int_meas
    hβ_meas hS_τβ_meas hS_ββ_meas hS₁_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob
  have h_diff := tendsto_measureReal_sqrt_n_adaptiveFusion_sub_subset_AB (τ_int := τ_int)
    (φ_eff := φ_eff) hS4 hAB_disj hABC_union hA hB hd_nn hd_le hα hlam_nn hlam_d hlam_n hS_ββ_pos
    hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin h_τβ_prob h_ββ_prob
  have h_adf_meas (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) -
      asymptoticModerateBias A B (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ δ)
      (ℙn n) :=
    (((aemeasurable_adaptiveFusionEstimator (hτ_int_meas n) (hβ_int_meas n) (hβ_meas n)
      (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)).sub_const (τ P₀)).const_smul √(n : ℝ)).sub_const _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_sub_clt h_adf_meas fun ε hε ↦ ?_
  refine (h_diff ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, dist_eq_norm]
  have hκ_eq : asymptoticModerateBias A B (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff)
      S₁ ρ δ = (fusionGainMatrix (restrictCols (A ∪ B) (l2InnerMatrix P₀ φ_eff η_eff))
        (restrictPrincipal (A ∪ B) (l2CovMatrix P₀ η_eff)) (restrictPrincipal (A ∪ B) S₁)
        ρ).toEuclideanLin (padModerateBias A B δ) := rfl
  rw [hκ_eq, sub_sub_sub_cancel_right, ← smul_sub, sub_sub_sub_cancel_right]

/-- **Theorem S2 (Variance-Estimator Consistency, `Supp-EFusion.tex` lines 1334–1348)**:
`adaptiveEfficiencyBoundEst` is entrywise consistent for `subsetEfficiencyBound (A ∪ B)`. -/
theorem tendsto_measureReal_adaptiveEfficiencyBoundEst_moderateHeterogeneity [Fintype J]
    [DecidableEq J] [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hAB_disj : Disjoint A B) (hABC_union : A ∪ B ∪ C = Set.univ)
    (hA : ∀ j ∈ A, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j)
      atTop (𝓝 0))
    (hB : ∀ j : ↥B, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j.1)
      atTop (𝓝 (δ.ofLp j)))
    (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_le : ∀ j ∈ C, ∀ᶠ n in atTop, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_ττ_prob : ∀ i₁ i₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ττ_hat n ω i₁ i₂ - l2CovMatrix P₀ φ_eff i₁ i₂|}) atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0))
    (i₁ i₂ : I) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |adaptiveEfficiencyBoundEst (lam n) α (S_ττ_hat n ω) (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ (β_int n ω) (β_tilde n ω) i₁ i₂ -
        subsetEfficiencyBound (A ∪ B) (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
          (l2CovMatrix P₀ η_eff) S₁ ρ i₁ i₂|}) atTop (𝓝 0) := by
  let _ : Fintype ↥(A ∪ B) := @Fintype.ofFinite ↥(A ∪ B) Subtype.finite
  obtain ⟨ha_in, ha_out, _⟩ := adaptive_weights_and_tightness_of_drifting (W := A ∪ B) (C := C)
    (v_W := padModerateBias A B δ) hS4 hABC_union
    (tendsto_sqrt_smul_restrictSubvector_driftingBias_union hAB_disj hA hB) hd_nn hd_le hα hlam_nn
    hlam_d hlam_n hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  have hD₀ := posDef_inv_smul_add_of_posSemidef_of_posDef hS4.rho_pos hS4.posSemidef hS_ββ_pos
  exact tendsto_measureReal_adaptiveEfficiencyBoundEst_sub_subset hD₀ ha_in ha_out h_ττ_prob
    h_τβ_prob h_ββ_prob (fun j₁ j₂ _ hδ ↦ hS4.tendsto_cov_est j₁ j₂ hδ) i₁ i₂ hε

/-- **Theorem S1 (Oracle Equivalence, `Supp-EFusion.tex` lines 1319–1322)**:
when $\mathcal{B} = \emptyset$, `adaptiveFusionEstimator` is $\sqrt{n}$-equivalent to the oracle
estimator $\hat{\tau}_{\mathrm{orc}} = \hat{\tau}_{\mathrm{e}}^{\mathcal{A}}$. -/
theorem tendsto_measureReal_sqrt_n_adaptiveFusion_sub_oracle_emptyB [Fintype I] [Fintype J]
    [DecidableEq J] [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hAC_union : A ∪ C = Set.univ)
    (hA : ∀ j ∈ A, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j)
      atTop (𝓝 0))
    (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_le : ∀ j ∈ C, ∀ᶠ n in atTop, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
        subsetEfficientEstimator A (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)‖}) atTop (𝓝 0) := by
  simpa only [Set.union_empty] using
    tendsto_measureReal_sqrt_n_adaptiveFusion_sub_subset_AB (B := ∅) (δ := 0) (τ_int := τ_int)
      (φ_eff := φ_eff) hS4 (Set.disjoint_empty A) (by simpa using hAC_union) hA
      (fun j ↦ j.2.elim) hd_nn hd_le hα hlam_nn hlam_d hlam_n hS_ββ_pos hη_mem hZ_indep hZ_meas
      hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin h_τβ_prob h_ββ_prob

/-- **Theorem S1 (Asymptotic Normality, `Supp-EFusion.tex` lines 1319–1322)**:
when $\mathcal{B} = \emptyset$, $\sqrt{n}(\hat{\tau}_{\mathrm{adf}} - \tau(P_0)) \xrightarrow{d}
N(0, B^{\mathcal{A}})$. -/
theorem tendstoInDistribution_adaptiveFusionEstimator_emptyB [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hAC_union : A ∪ C = Set.univ)
    (hA : ∀ j ∈ A, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j)
      atTop (𝓝 0))
    (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_le : ∀ j ∈ C, ∀ᶠ n in atTop, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (subsetEfficiencyBound A (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  simpa only [Set.union_empty, asymptoticModerateBias_empty_right, sub_zero] using
    tendstoInDistribution_adaptiveFusionEstimator_moderateHeterogeneity (B := ∅) (δ := 0) hS4
      (Set.disjoint_empty A) (by simpa using hAC_union) hA (fun j ↦ j.2.elim) hd_nn hd_le hα
      hlam_nn hlam_d hlam_n hS_ββ_pos hφ_mem hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext
      hτ_int_meas hβ_int_meas hβ_meas hS_τβ_meas hS_ββ_meas hS₁_meas h_τ_lin h_β_lin h_τβ_prob
      h_ββ_prob

/-- **Theorem S1 (Variance-Estimator Consistency, `Supp-EFusion.tex` lines 1319–1322)**:
when $\mathcal{B} = \emptyset$, `adaptiveEfficiencyBoundEst` is entrywise consistent for
`subsetEfficiencyBound A`. -/
theorem tendsto_measureReal_adaptiveEfficiencyBoundEst_emptyB [Fintype J] [DecidableEq J]
    [IsProbabilityMeasure P₀]
    (hS4 : AsymptoticTransportabilityAssumption m ρ β₁ P₁_seq S₁ ℙn β_tilde S₁_hat)
    (hAC_union : A ∪ C = Set.univ)
    (hA : ∀ j ∈ A, Tendsto (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j)
      atTop (𝓝 0))
    (hd_nn : ∀ᶠ n in atTop, 0 ≤ d n)
    (hd_le : ∀ j ∈ C, ∀ᶠ n in atTop, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq m n).ofLp j|)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop)
    (hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_ττ_prob : ∀ i₁ i₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ττ_hat n ω i₁ i₂ - l2CovMatrix P₀ φ_eff i₁ i₂|}) atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0))
    (i₁ i₂ : I) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |adaptiveEfficiencyBoundEst (lam n) α (S_ττ_hat n ω) (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ (β_int n ω) (β_tilde n ω) i₁ i₂ -
        subsetEfficiencyBound A (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
          (l2CovMatrix P₀ η_eff) S₁ ρ i₁ i₂|}) atTop (𝓝 0) := by
  simpa only [Set.union_empty] using
    tendsto_measureReal_adaptiveEfficiencyBoundEst_moderateHeterogeneity (B := ∅) (δ := 0) hS4
      (Set.disjoint_empty A) (by simpa using hAC_union) hA (fun j ↦ j.2.elim) hd_nn hd_le hα
      hlam_nn hlam_d hlam_n hS_ββ_pos hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas
      hβ_int_meas h_β_lin h_ττ_prob h_τβ_prob h_ββ_prob i₁ i₂ hε

end TheoremsS1AndS2

/-! ### 6. Non-Vacuity Witness -/
section NonVacuityWitness

/-- **Non-vacuity witness for Assumption S4 and Theorem S2**: exhibits nonempty pairwise-disjoint
`A, B, C : Set (Fin 3)` covering `Set.univ`, `α = 4`, `lam n = n ^ (1/2)`, `d n = n ^ (-1/16)`,
`δ ≠ 0`, a drifting external sequence satisfying `AsymptoticTransportabilityAssumption` and all
partition and tuning-rate conditions, and strictly nonzero `asymptoticModerateBias`. -/
theorem exists_asymptoticTransportability_nonvacuity_witness :
    let A : Set (Fin 3) := {0}; let B : Set (Fin 3) := {1}; let C : Set (Fin 3) := {2}
    let α : ℝ := 4; let lam : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 2)
    let d : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 : ℝ) / 16)
    let δ : EuclideanSpace ℝ ↥B := toLp 2 fun _ ↦ (1 : ℝ)
    let b_seq : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun n ↦ toLp 2 ![(0 : ℝ), (√(n : ℝ))⁻¹, (n : ℝ) ^ (-(1 : ℝ) / 16)]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac 0
    let P₁_seq : ℕ → Measure (EuclideanSpace ℝ (Fin 3)) := fun n ↦ Measure.dirac (b_seq n)
    let β₀ : Measure (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let β₁ : Measure (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) := fun P ↦ ∫ x, x ∂P
    let ℙn : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin 3)) :=
      fun _ ↦ multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let β_tilde : (n : ℕ) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun n ω ↦ b_seq n + (√(n : ℝ))⁻¹ • ω
    let S_τβ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
    let S_ββ : Matrix (Fin 3) (Fin 3) ℝ := 1; let S₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = Set.univ ∧ 0 < α ∧ (∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ d n) ∧ δ ≠ 0 ∧
      Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop ∧
      Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0) ∧
      (∀ j ∈ A, Tendsto
        (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq id n).ofLp j) atTop (𝓝 0)) ∧
      (∀ j : ↥B, Tendsto
        (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq id n).ofLp j.1)
        atTop (𝓝 (δ.ofLp j))) ∧
      (∀ j ∈ C, ∀ n, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq id n).ofLp j|) ∧
      AsymptoticTransportabilityAssumption id 1 β₁ P₁_seq S₁ ℙn β_tilde (fun _ _ ↦ 1) ∧
      asymptoticModerateBias A B S_τβ S_ββ S₁ 1 δ ≠ 0 := by
  intro A B C α lam d δ b_seq P₀ P₁_seq β₀ β₁ ℙn β_tilde S_τβ S_ββ S₁
  have hβ₁_eq (n : ℕ) : β₁ (P₁_seq n) = b_seq n :=
    integral_dirac' (f := id) (b_seq n) continuous_id.stronglyMeasurable
  have hbias_eq (n : ℕ) : driftingBias β₀ β₁ P₀ P₁_seq id n = b_seq n := by
    simp [driftingBias, hβ₁_eq, β₀]
  have hlam_d : Tendsto (fun n ↦ lam n * (d n) ^ α) atTop atTop := by
    refine ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def, lam, d, α]
    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have hlam_n : Tendsto (fun n ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 3 / 2)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def, lam, α]; rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hA_lim : ∀ j ∈ A, Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq id n).ofLp j) atTop (𝓝 0) := by
    intro j hj; obtain rfl : j = 0 := hj; simp [hbias_eq, b_seq]
  have hB_lim : ∀ j : ↥B, Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * (driftingBias β₀ β₁ P₀ P₁_seq id n).ofLp j.1)
      atTop (𝓝 (δ.ofLp j)) := by
    intro j; have hj1 : j.1 = 1 := j.2; rw [show δ.ofLp j = 1 from rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    simp [hbias_eq, b_seq, hj1, mul_inv_cancel₀ hsqrt_ne]
  have hC_le : ∀ j ∈ C, ∀ n, d n ≤ |(driftingBias β₀ β₁ P₀ P₁_seq id n).ofLp j| := by
    intro j hj n; obtain rfl : j = 2 := hj
    simp only [hbias_eq, b_seq, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact le_rfl
  have hS4 : AsymptoticTransportabilityAssumption id 1 β₁ P₁_seq S₁ ℙn β_tilde (fun _ _ ↦ 1) := by
    refine ⟨zero_lt_one, Matrix.PosDef.one.posSemidef, ?_, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))).symm
    · have hbase : TendstoInDistribution (fun (_ : ℕ) (ω : EuclideanSpace ℝ (Fin 3)) ↦ ω)
          atTop id ℙn (multivariateGaussian 0 S₁) :=
        ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, tendsto_const_nhds⟩
      have hmeas (n : ℕ) : AEMeasurable
          (fun ω : EuclideanSpace ℝ (Fin 3) ↦ √(n : ℝ) • (β_tilde n ω - β₁ (P₁_seq n))) (ℙn n) :=
        (((continuous_const.add (continuous_const_smul (√(n : ℝ))⁻¹)).sub
          continuous_const).const_smul √(n : ℝ)).measurable.aemeasurable
      refine hbase.congr' hmeas ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine ae_of_all _ fun ω ↦ ?_
      have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      simp only [β_tilde, hβ₁_eq, id_eq, add_sub_cancel_left, smul_smul,
        mul_inv_cancel₀ hsqrt_ne, one_smul]
    · intro j₁ j₂ ε hε
      have hempty : {ω : EuclideanSpace ℝ (Fin 3) | ε ≤ |(1 : Matrix (Fin 3) (Fin 3) ℝ) j₁ j₂ -
          S₁ j₁ j₂|} = ∅ := by
        ext ω; simp only [S₁, sub_self, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_le]; exact hε
      simp only [hempty, measureReal_empty, tendsto_const_nhds]
  have hAB : Disjoint A B := Set.disjoint_singleton.mpr (by decide)
  have hκ_ne : asymptoticModerateBias A B S_τβ S_ββ S₁ 1 δ ≠ 0 := by
    intro h0; have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    let _ : Fintype ↥(A ∪ B) := @Fintype.ofFinite ↥(A ∪ B) Subtype.finite
    let _ : DecidableEq ↥(A ∪ B) := Classical.typeDecidableEq ↥(A ∪ B)
    have hsum_mat : (1 : ℝ)⁻¹ • restrictPrincipal (A ∪ B) S₁ + restrictPrincipal (A ∪ B) S_ββ =
        (2 : ℝ) • (1 : Matrix ↥(A ∪ B) ↥(A ∪ B) ℝ) := by
      ext x y; by_cases hxy : x = y
      · subst hxy; simp [restrictPrincipal_apply, S₁, S_ββ]; norm_num
      · simp [restrictPrincipal_apply, S₁, S_ββ, hxy, show x.1 ≠
        y.1 from fun h ↦ hxy (Subtype.ext h)]
    have hinv : ((1 : ℝ)⁻¹ • restrictPrincipal (A ∪ B) S₁ + restrictPrincipal (A ∪ B) S_ββ)⁻¹ =
        (2 : ℝ)⁻¹ • (1 : Matrix ↥(A ∪ B) ↥(A ∪ B) ℝ) := by
      rw [hsum_mat]; refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hgain (x : ↥(A ∪ B)) : fusionGainMatrix (restrictCols (A ∪ B) S_τβ)
        (restrictPrincipal (A ∪ B) S_ββ) (restrictPrincipal (A ∪ B) S₁) 1 0 x = (2 : ℝ)⁻¹ := by
      rw [fusionGainMatrix_def, hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
        restrictCols_apply, smul_eq_mul]; simp [S_τβ]
    have heval : (asymptoticModerateBias A B S_τβ S_ββ S₁ 1 δ).ofLp 0 = (2 : ℝ)⁻¹ := by
      unfold asymptoticModerateBias
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (⟨1, Or.inr rfl⟩ : ↥(A ∪ B))]
      · rw [hgain, padModerateBias_apply_mem_B A B δ (show (1 : Fin 3) ∈ B from rfl)]; simp [δ]
      · intro x _ hx
        rw [padModerateBias_apply_mem_A hAB δ (x.2.resolve_right fun hB' ↦ hx (Subtype.ext hB')),
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heval] at hval; simp at hval
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ ↥B ↦ v.ofLp ⟨1, rfl⟩) h0; simp [δ] at this
  refine ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, hAB, Set.disjoint_singleton.mpr (by decide),
    Set.disjoint_singleton.mpr (by decide), ?_, by norm_num,
    fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _,
    fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _, hδ_ne, hlam_d, hlam_n, hA_lim, hB_lim, hC_le,
    hS4, hκ_ne⟩
  ext x; fin_cases x <;> simp [A, B, C]

end NonVacuityWitness

end Papers.arxiv_2210_00200
