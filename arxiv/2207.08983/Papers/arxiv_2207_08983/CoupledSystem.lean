module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, "Uniform entropy
   and energy bounds for fully non-linear equations", arXiv:2207.08983 (v1),
   https://arxiv.org/abs/2207.08983. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08983.MeanValueInequality
public import Papers.arxiv_2207_08983.UniformLinfty
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy

import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Uniform $C^0$ Estimates for Coupled Fully Nonlinear Systems (Theorem 3)

Formalization of **Theorem 3** in Bin Guo and Duong H. Phong,
*Uniform entropy and energy bounds for fully non-linear equations* (`arXiv:2207.08983v1`,
Sections 2 and 4):

On a compact $n$-dimensional Kähler manifold $(X, \omega_X)$, let $\omega$ be a Kähler form
satisfying $\omega \le \kappa \omega_X$ ($\kappa > 0$), let $\theta$ be a smooth $(1,1)$-form, and
consider the coupled system
$$f(\lambda[h_\varphi]) = c_\omega e^{F_\omega}, \quad \sup_X \varphi = 0, \quad
\lambda[h_\varphi] \in \Gamma,$$
$$\Box_{\omega_\varphi} F_\omega = -c_\theta + G^{i\bar{j}} \theta_{i\bar{j}},$$
where $(f, \Gamma)$ satisfies structural conditions (1)–(4) with constant $\gamma > 0$,
$F_\omega \in C^2(X, \mathbb{R})$, $\int_X e^{n F_\omega} \omega_X^n = \int_X \omega_X^n$,
and $c_\theta \in \mathbb{R}$. For any fixed $p > 0$ (in particular $p \in (0, n]$), if
$\mathrm{Ent}_p(e^{n F_\omega}) \le K_1$ and $\theta \ge -K_2 \omega$ ($K_1, K_2 > 0$), then
$$\sup_X |\varphi| \le C \quad \text{and} \quad \sup_X F_\omega \le C$$
for a constant $C > 0$ depending only on $(n, p, \omega_X, \kappa, \gamma, c_\omega^n / V_\omega,
c_\theta, K_1, K_2)$. If in addition $\theta \le K_3 \omega$ ($K_3 \in \mathbb{R}$), then
$F_\omega$ is also bounded from below by a uniform constant depending further on $K_3$.

## Main declarations

* `Papers.arxiv_2207_08983.theorem3_coupled_system_estimate`: **Theorem 3** (`\label{thm:main3}`,
  upper bounds $\sup_X |\varphi| \le C$ and $\sup_X F_\omega \le C$ under $\theta \ge -K_2 \omega$).
* `Papers.arxiv_2207_08983.theorem3_coupled_system_lower_bound`: **Theorem 3**
  (`\label{thm:main3}`,
  second part: uniform lower bound $\inf_X F_\omega \ge -C'$ when additionally $\theta \le K_3
    \omega$).
* `Papers.arxiv_2207_08983.coupledSystem_intended_domain_witness`: joint intended-domain
  non-vacuity check verifying that all hypotheses of Theorems 1–3 and Lemma 3 hold simultaneously
  on any compact $n$-dimensional Kähler manifold ($n \ge 1$).
* `Papers.arxiv_2207_08983.coupledSystem_fubiniStudy_witness`: unconditional concrete
  intended-domain non-vacuity witness on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$.

## Source correspondence

* `main.tex`: Section 2, Section 4.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2207_08983

private lemma continuous_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ### Part 1: Auxiliary Coupled Barrier and Higher Integrability of `e^{nF}` -/

section CoupledBarrier

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]

/-- **Auxiliary coupled Monge–Ampère barrier (`\label{eqn:3.3}`–`\label{eqn:3.4}`)**:
for $w_0 = -\varphi + \delta F$ with $\delta = 1 / (2 K_2)$, $\theta \ge -K_2 \omega$, and
$\Box_{\omega_\varphi} F = -c_\theta + G^{i\bar{j}} \theta_{i\bar{j}}$, solving the auxiliary
Monge–Ampère equation approximating $(w_0)_+^p c_\omega^n e^{nF}$ yields smooth Kähler potentials
$\psi_k \in \omega.\mathrm{kahlerPotentials}$ and normalizing integrals $A_k \to A_\infty$ such that
$$-\varphi(x) + \delta F(x) \le C_\varepsilon A_k^{\frac{1}{n+p}}
\left(-\psi_k(x) + C_\Lambda A_k^{\frac{1}{p}}\right)^{\frac{n}{n+p}}$$
everywhere on $X$. -/
private theorem exists_aux_mongeAmpere_coupled_bound
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {γ : ℝ}
    (hOp : IsAdmissibleConeOperator n Γ f γ)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E)
    {θ : SmoothTwoForm 𝓘(ℝ, E) X} {K2 : ℝ} (hK2 : 0 < K2)
    (hθ_low : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      -K2 * ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
        θ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v])
    {cω : ℝ} {F : X → ℝ} (hF_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 F)
    {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ)
    (hlam : ∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
      (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ)
    (heqn : ∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
      (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
      cω * Real.exp (F x))
    {cθ : ℝ}
    (heqn_F : ∀ x : X,
      boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
        (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)
        (c2IDelDelBarAt E F x) =
        -cθ + boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
          (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) (θ.1 x))
    {p : ℝ} (hp : 0 < p) :
    let δ : ℝ := 1 / (2 * K2)
    let Mθ : ℝ := max (1 + δ * cθ) 1
    let b : ℝ := (n : ℝ) / ((n : ℝ) + p)
    let Cε : ℝ := (((n : ℝ) + p) * Mθ / ((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)))) ^ b
    let CΛ : ℝ := (2 * (n : ℝ) * Cε / ((n : ℝ) + p)) ^ (((n : ℝ) + p) / p)
    let Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
    let Ainf : ℝ := (cω ^ n / Vω) * ∫ x in {z : X | 0 < -φ z + δ * F z},
      (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
    ∃ (ψ : ℕ → C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯) (Ak : ℕ → ℝ),
      (∀ k : ℕ, ψ k ∈ ω₀.kahlerPotentials) ∧
      (∀ k : ℕ, sSup (Set.range (ψ k)) = 0) ∧
      (∀ k : ℕ, 0 < Ak k) ∧
      Tendsto Ak atTop (𝓝 Ainf) ∧
      (∀ (k : ℕ) (x : X),
        -φ x + δ * F x ≤ Cε * Ak k ^ ((1 : ℝ) / ((n : ℝ) + p)) *
          (-ψ k x + CΛ * Ak k ^ ((1 : ℝ) / p)) ^ b) := by
  intro δ Mθ b Cε CΛ Vω Ainf
  let hH := fun x u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w
  have hcω : 0 < cω := by
    let x₀ : X := Classical.arbitrary X
    have hpos : 0 < cω * Real.exp (F x₀) := heqn x₀ ▸ hOp.pos_on (hlam x₀)
    exact pos_of_mul_pos_left hpos (Real.exp_pos (F x₀)).le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hnp_pos : 0 < (n : ℝ) + p := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hMθ_ge1 : 1 ≤ Mθ := le_max_right _ _
  have hMθ_pos : 0 < Mθ := lt_of_lt_of_le zero_lt_one hMθ_ge1
  have hb_pos : 0 < b := div_pos hn_pos hnp_pos
  have hb_lt1 : b < 1 := (div_lt_one hnp_pos).mpr (by linarith)
  have h1b_pos : 0 < 1 - b := by linarith
  have h1b_eq : 1 - b = p / ((n : ℝ) + p) := by
    dsimp only [b]; field_simp [hnp_pos.ne']; ring
  have hγ_pos : 0 < γ := hOp.gamma_pos
  have hCε_pos : 0 < Cε := Real.rpow_pos_of_pos (by positivity) b
  have hCΛ_pos : 0 < CΛ := Real.rpow_pos_of_pos (by positivity) _
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  let w₀ : X → ℝ := fun x ↦ -φ x + δ * F x
  have hw₀_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 w₀ :=
    hφ.neg.add (contMDiff_const.mul hF_c2)
  let h : X → ℝ := fun x ↦
    (max (w₀ x) 0) ^ p * (cω ^ n * Real.exp ((n : ℝ) * F x))
  have hh_cont : Continuous h :=
    ((hw₀_c2.continuous.max continuous_const).rpow_const (fun _ ↦ Or.inr hp.le)).mul
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)))
  have hh_nn : ∀ x : X, 0 ≤ h x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (le_max_right _ _) p) (by positivity)
  let maω : X → ℝ := hωX.maRatio ω₀ hn
  have hmaω_cont : Continuous maω := (hωX.contMDiff_maRatio ω₀ hn).continuous
  have hmaω_pos : ∀ x : X, 0 < maω x := fun x ↦ hωX.maRatio_pos hω hn x
  let h₀ : X → ℝ := fun x ↦ h x * (maω x)⁻¹
  have hh₀_cont : Continuous h₀ := hh_cont.mul (hmaω_cont.inv₀ fun x ↦ (hmaω_pos x).ne')
  have hh₀_nn : ∀ x : X, 0 ≤ h₀ x := fun x ↦ mul_nonneg (hh_nn x) (inv_nonneg.mpr (hmaω_pos x).le)
  choose gk hgk_pos hgk_gt hgk_le using fun k : ℕ ↦
    exists_smooth_pos_density_approx (E := E) hh₀_cont hh₀_nn k
  let ρk : ℕ → X → ℝ := fun k x ↦ maω x * gk k x
  have hρk_cont : ∀ k : ℕ, Continuous (ρk k) := fun k ↦ hmaω_cont.mul (gk k).contMDiff.continuous
  have hρk_pos : ∀ k : ℕ, ∀ x : X, 0 < ρk k x := fun k x ↦ mul_pos (hmaω_pos x) (hgk_pos k x)
  have hρk_gt : ∀ k : ℕ, ∀ x : X, h x < ρk k x := fun k x ↦ by
    have h1 := mul_lt_mul_of_pos_left (hgk_gt k x) (hmaω_pos x)
    have heq : maω x * h₀ x = h x := by
      dsimp only [h₀]; rw [mul_left_comm, mul_inv_cancel₀ (hmaω_pos x).ne', mul_one]
    rwa [heq] at h1
  have hρk_le : ∀ k : ℕ, ∀ x : X, ρk k x ≤ h x + maω x * (2 : ℝ)⁻¹ ^ (k + 1) := fun k x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hgk_le k x) (hmaω_pos x).le
    have heq : maω x * (h₀ x + (2 : ℝ)⁻¹ ^ (k + 1)) = h x + maω x * (2 : ℝ)⁻¹ ^ (k + 1) := by
      dsimp only [h₀]; rw [mul_add, mul_left_comm, mul_inv_cancel₀ (hmaω_pos x).ne', mul_one]
    rwa [heq] at h1
  let Ak : ℕ → ℝ := fun k ↦ Vω⁻¹ * ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure
  have hAk_pos : ∀ k : ℕ, 0 < Ak k := fun k ↦ by
    have hint_pos : 0 < ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure := by
      have := hωX.isOpenPosMeasure_kahlerVolMeasure
      exact (integral_pos_iff_support_of_nonneg (fun x ↦ (hρk_pos k x).le)
        (continuous_integrable (hρk_cont k))).mpr (by
          have hsupp : Function.support (ρk k) = Set.univ := by
            ext x; simp [(hρk_pos k x).ne']
          rw [hsupp]; exact hωX.kahlerVolMeasure_univ_pos)
    exact mul_pos (inv_pos.mpr hVω_pos) hint_pos
  have hgk_int : ∀ k : ℕ, ∫ x : X, gk k x ∂hω.kahlerVolMeasure = Vω * Ak k := fun k ↦ by
    have hdens : (fun x : X ↦ ENNReal.ofReal (hωX.maRatio ω₀ hn x)) =
        fun x : X ↦ ((hωX.maRatio ω₀ hn x).toNNReal : ℝ≥0∞) := rfl
    rw [hωX.kahlerVolMeasure_eq_withDensity_maRatio hω hn, hdens,
      integral_withDensity_eq_integral_smul hmaω_cont.measurable.real_toNNReal]
    simp only [NNReal.smul_def, smul_eq_mul]
    simp_rw [Real.coe_toNNReal _ (hmaω_pos _).le]
    change ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure = _
    dsimp only [Ak]; rw [← mul_assoc, mul_inv_cancel₀ hVω_pos.ne', one_mul]
  let fk : ℕ → C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ, ℝ), ℝ⟯ := fun k ↦ (Ak k)⁻¹ • gk k
  have hfk_pos : ∀ k : ℕ, ∀ x : X, 0 < fk k x := fun k x ↦
    mul_pos (inv_pos.mpr (hAk_pos k)) (hgk_pos k x)
  have hfk_int : ∀ k : ℕ,
      ∫ x : X, fk k x ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal := fun k ↦ by
    change ∫ x : X, (Ak k)⁻¹ * gk k x ∂hω.kahlerVolMeasure = Vω
    rw [integral_const_mul, hgk_int k, mul_left_comm, inv_mul_cancel₀ (hAk_pos k).ne', mul_one]
  choose ψ hψ_mem hψ_sup hψ_ma using fun k : ℕ ↦
    hω.smoothYau_exists hn hn0 (fk k) (hfk_pos k) (hfk_int k)
  refine ⟨ψ, Ak, hψ_mem, hψ_sup, hAk_pos, ?_, ?_⟩
  · have hdom_int : Integrable (fun x : X ↦ h x + maω x) hωX.kahlerVolMeasure :=
      continuous_integrable (hh_cont.add hmaω_cont)
    have htend : Tendsto (fun k ↦ ∫ x : X, ρk k x ∂hωX.kahlerVolMeasure) atTop
        (𝓝 (∫ x : X, h x ∂hωX.kahlerVolMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ h x + maω x)
        (fun k ↦ (hρk_cont k).aestronglyMeasurable) hdom_int (fun k ↦ Eventually.of_forall fun x ↦
          ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (hρk_pos k x).le]
        have hpow_le : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith [hρk_le k x, mul_le_mul_of_nonneg_left hpow_le (hmaω_pos x).le]
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by
            have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
                (tendsto_add_atTop_nat 1)
            simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0))
          (fun k ↦ (hρk_gt k x).le) (fun k ↦ hρk_le k x)
    let Ω : Set X := {z : X | 0 < w₀ z}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const hw₀_c2.continuous
    have hset_eq : ∫ x : X, h x ∂hωX.kahlerVolMeasure =
        ∫ x in Ω, (w₀ x) ^ p * (cω ^ n * Real.exp ((n : ℝ) * F x)) ∂hωX.kahlerVolMeasure := by
      rw [← setIntegral_univ, ← Set.union_compl_self Ω,
        setIntegral_union disjoint_compl_right hΩ_open.measurableSet.compl
          (continuous_integrable hh_cont).integrableOn
          (continuous_integrable hh_cont).integrableOn]
      have h1 : ∫ x in Ω, h x ∂hωX.kahlerVolMeasure =
          ∫ x in Ω, (w₀ x) ^ p * (cω ^ n * Real.exp ((n : ℝ) * F x)) ∂hωX.kahlerVolMeasure := by
        refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
        have hpos : 0 < w₀ x := hx
        simp [h, max_eq_left hpos.le]
      have h2 : ∫ x in Ωᶜ, h x ∂hωX.kahlerVolMeasure = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hle : w₀ x ≤ 0 := not_lt.mp hx
        simp [h, max_eq_right hle, Real.zero_rpow hp.ne']
      rw [h1, h2, add_zero]
    have hAinf_eq : Ainf = Vω⁻¹ * ∫ x : X, h x ∂hωX.kahlerVolMeasure := by
      rw [hset_eq]; dsimp only [Ainf, w₀]
      have hmul_fn : (fun x : X ↦ (-φ x + δ * F x) ^ p * (cω ^ n * Real.exp ((n : ℝ) * F x))) =
          fun x : X ↦ cω ^ n * ((-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x)) := by
        funext x; ring
      rw [hmul_fn, MeasureTheory.integral_const_mul]; ring
    rw [hAinf_eq]; exact tendsto_const_nhds.mul htend
  · intro k x
    let ε : ℝ := Cε * Ak k ^ ((1 : ℝ) / ((n : ℝ) + p))
    let Λ : ℝ := CΛ * Ak k ^ ((1 : ℝ) / p)
    have hε_pos : 0 < ε := mul_pos hCε_pos (Real.rpow_pos_of_pos (hAk_pos k) _)
    have hΛ_pos : 0 < Λ := mul_pos hCΛ_pos (Real.rpow_pos_of_pos (hAk_pos k) _)
    have hψ_np : ∀ y : X, ψ k y ≤ 0 := by
      intro y
      have hbdd : BddAbove (Set.range (ψ k)) := by
        rw [← Set.image_univ]; exact (isCompact_univ.image (ψ k).contMDiff.continuous).bddAbove
      rw [← hψ_sup k]; exact le_csSup hbdd ⟨y, rfl⟩
    let Ψ : X → ℝ := fun y ↦ -ε * (-ψ k y + Λ) ^ b + w₀ y
    suffices hΨ_np : ∀ y : X, Ψ y ≤ 0 by
      have hy := hΨ_np x
      dsimp only [Ψ, w₀, ε, Λ] at hy
      linarith
    have hΨ_cont : Continuous Ψ :=
      (continuous_const.mul (((ψ k).contMDiff.continuous.neg.add continuous_const).rpow_const
        fun y ↦ Or.inl (by
          simp only [Pi.add_apply, Pi.neg_apply]
          dsimp only [Λ] at hΛ_pos
          linarith [hψ_np y]))).add hw₀_c2.continuous
    obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΨ_cont.continuousOn
    have hmax_all : ∀ y : X, Ψ y ≤ Ψ x₀ := fun y ↦ isMaxOn_iff.1 hx₀_max y (mem_univ y)
    by_cases hx₀_w : w₀ x₀ ≤ 0
    · intro y
      have hterm1 : -ε * (-ψ k x₀ + Λ) ^ b ≤ 0 := by
        have : 0 ≤ ε * (-ψ k x₀ + Λ) ^ b :=
          mul_nonneg hε_pos.le (Real.rpow_nonneg (by linarith [hψ_np x₀]) b)
        linarith
      exact (hmax_all y).trans (by dsimp only [Ψ]; linarith)
    · push Not at hx₀_w
      have hΨ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 Ψ := by
        have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ -ψ k y + Λ) :=
          ((ψ k).contMDiff.of_le (by simp)).neg.add contMDiff_const
        have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ (-ψ k y + Λ) ^ b) := by
          intro y
          have hy_pos : 0 < -ψ k y + Λ := by linarith [hψ_np y]
          exact ((Real.contDiffAt_rpow_const_of_ne hy_pos.ne').contMDiffAt).comp y (h1 y)
        exact (contMDiff_const.mul h2).add hw₀_c2
      have hbox_Ψ_nonpos :
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (c2IDelDelBarAt E Ψ x₀) ≤ 0 :=
            by
        have hzero : boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) 0 = 0 := by
          simp
        rw [← hzero]
        exact boxOp_mono hωX hn hOp x₀ _ (hH x₀) (hlam x₀) fun v ↦
          c2IDelDelBarAt_nonpos_of_isMax (E := E) hΨ_c2 hmax_all v
      let η : X → ℝ := fun y ↦ -ε * (-ψ k y + Λ) ^ b
      have hη_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 η := by
        have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ -ψ k y + Λ) :=
          ((ψ k).contMDiff.of_le (by simp)).neg.add contMDiff_const
        have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y : X ↦ (-ψ k y + Λ) ^ b) := by
          intro y
          have hy_pos : 0 < -ψ k y + Λ := by linarith [hψ_np y]
          exact ((Real.contDiffAt_rpow_const_of_ne hy_pos.ne').contMDiffAt).comp y (h1 y)
        exact contMDiff_const.mul h2
      have hΨ_split : c2IDelDelBarAt E Ψ x₀ =
          c2IDelDelBarAt E η x₀ +
            (δ • c2IDelDelBarAt E F x₀ - c2IDelDelBarAt E φ x₀) := by
        have h1 : Ψ = fun y ↦ η y + w₀ y := rfl
        have hδF_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y ↦ δ * F y) :=
          contMDiff_const.mul hF_c2
        have hnegφ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y ↦ (-1 : ℝ) * φ y) :=
          contMDiff_const.mul hφ
        have hw₀_dd : c2IDelDelBarAt E w₀ x₀ =
            δ • c2IDelDelBarAt E F x₀ - c2IDelDelBarAt E φ x₀ := by
          have h2 : w₀ = fun y ↦ δ * F y + (-1 : ℝ) * φ y := by
            funext y; dsimp only [w₀]; ring
          rw [h2, c2IDelDelBarAt_add hδF_c2 hnegφ_c2 x₀, c2IDelDelBarAt_smul δ x₀,
            c2IDelDelBarAt_smul (-1) x₀, neg_one_smul]
          ext v; simp [sub_eq_add_neg]
        rw [h1, c2IDelDelBarAt_add hη_c2 hw₀_c2 x₀, hw₀_dd]
      have hshift_x₀ : 0 < -ψ k x₀ + Λ := by linarith [hψ_np x₀]
      have hbar := boxOp_neg_rpow_shift_ge hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀)
        (hlam x₀) ((ψ k).contMDiff.of_le (by simp)) hε_pos hb_pos hb_lt1 hshift_x₀
      have hself := boxOp_perturbed_self_eq_one hωX hn hOp x₀ (hH x₀) (hlam x₀)
      have hpot := boxOp_smooth_potential_ge hωX hn hn0 hOp hω x₀ (hH x₀) (hlam x₀)
        (heqn x₀) (hψ_mem k)
      have hθ_box : -K2 * boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) ≤
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (θ.1 x₀) := by
        have h1 := boxOp_mono hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (hlam x₀)
          (B₁ := (-K2) • ω₀.1 x₀) (B₂ := θ.1 x₀) (fun v ↦ by
            simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
            exact hθ_low x₀ v)
        rwa [boxOp_smul] at h1
      have hma_comp : hωX.maRatio (ω₀.perturbedForm (ψ k)) hn x₀ = ρk k x₀ / Ak k := by
        refine hωX.maRatio_eq_of_wedgePow_eq hn (f := fun y ↦ ρk k y / Ak k) (fun y ↦ ?_) x₀
        rw [hω.wedgePow_eq_maRatio_smul (ω₀.perturbedForm (ψ k)) hn y, hψ_ma k y,
          hωX.wedgePow_eq_maRatio_smul ω₀ hn y, smul_smul]
        congr 1; dsimp only [fk, ρk, maω]
        change (Ak k)⁻¹ * gk k y * hωX.maRatio ω₀ hn y = hωX.maRatio ω₀ hn y * gk k y / Ak k
        ring
      have hratio_ge : (w₀ x₀) ^ p / Ak k ≤
          hωX.maRatio (ω₀.perturbedForm (ψ k)) hn x₀ / (cω ^ n * Real.exp ((n : ℝ) * F x₀)) := by
        rw [hma_comp]
        have hnum : (w₀ x₀) ^ p * (cω ^ n * Real.exp ((n : ℝ) * F x₀)) ≤ ρk k x₀ := by
          have hh_x₀ : h x₀ = (w₀ x₀) ^ p * (cω ^ n * Real.exp ((n : ℝ) * F x₀)) := by
            simp [h, max_eq_left hx₀_w.le]
          rw [← hh_x₀]; exact (hρk_gt k x₀).le
        have hden_pos : 0 < cω ^ n * Real.exp ((n : ℝ) * F x₀) := by positivity
        rw [div_div, div_le_div_iff₀ (hAk_pos k) (mul_pos (hAk_pos k) hden_pos)]
        calc (w₀ x₀) ^ p * (Ak k * (cω ^ n * Real.exp ((n : ℝ) * F x₀)))
            = ((w₀ x₀) ^ p * (cω ^ n * Real.exp ((n : ℝ) * F x₀))) * Ak k := by ring
          _ ≤ ρk k x₀ * Ak k := mul_le_mul_of_nonneg_right hnum (hAk_pos k).le
      have hpot' : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) *
            ((w₀ x₀) ^ p / Ak k) ^ ((1 : ℝ) / (n : ℝ)) -
            boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) ≤
          boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (c2IDelDelBarAt E (ψ k) x₀) :=
            by
        refine le_trans ?_ hpot
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hx₀_w.le p) (hAk_pos k).le)
            hratio_ge (div_nonneg zero_le_one hn_pos.le))
          (mul_nonneg hn_pos.le (Real.rpow_nonneg hγ_pos.le _))) _
      -- Check `ε * b * (-ψ k x₀ + Λ)^(b - 1) ≤ 1 / 2`.
      have hcoef_le_half : ε * b * (-ψ k x₀ + Λ) ^ (b - 1) ≤ (2 : ℝ)⁻¹ := by
        have hshift_ge : Λ ≤ -ψ k x₀ + Λ := by linarith [hψ_np x₀]
        have hpow_le : (-ψ k x₀ + Λ) ^ (b - 1) ≤ Λ ^ (b - 1) :=
          Real.rpow_le_rpow_of_nonpos hΛ_pos hshift_ge (by linarith)
        have hΛ_id : ε * b * Λ ^ (b - 1) = (2 : ℝ)⁻¹ := by
          dsimp only [Λ]
          rw [Real.mul_rpow hCΛ_pos.le (Real.rpow_nonneg (hAk_pos k).le _),
            ← Real.rpow_mul (hAk_pos k).le]
          dsimp only [CΛ]
          rw [← Real.rpow_mul (by positivity)]
          have hb_sub : b - 1 = -(1 - b) := by ring
          have he1 : (((n : ℝ) + p) / p) * (b - 1) = -1 := by
            rw [hb_sub, h1b_eq]; field_simp [hp.ne', hnp_pos.ne']
          have he2 : (1 : ℝ) / p * (b - 1) = -((1 : ℝ) / ((n : ℝ) + p)) := by
            rw [hb_sub, h1b_eq]; field_simp [hp.ne', hnp_pos.ne']
          rw [he1, he2, Real.rpow_neg_one, Real.rpow_neg (hAk_pos k).le]
          dsimp only [ε, b]
          have hCε_ne : Cε ≠ 0 := hCε_pos.ne'
          have hAk_ne : Ak k ^ ((1 : ℝ) / ((n : ℝ) + p)) ≠ 0 :=
            (Real.rpow_pos_of_pos (hAk_pos k) _).ne'
          field_simp [hCε_ne, hAk_ne, hn_pos.ne', hnp_pos.ne']
        calc ε * b * (-ψ k x₀ + Λ) ^ (b - 1)
            ≤ ε * b * Λ ^ (b - 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (2 : ℝ)⁻¹ := hΛ_id
      have hbox_ω_pos :
          0 < boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) :=
        boxOp_pos_of_tames hωX hn hn0 hOp x₀ _ (hH x₀) (hlam x₀) (fun v hv ↦ by
          have h := SmoothTwoForm.tames_iff.mp hω.tames x₀ v hv
          rwa [SmoothBundleForm.eval₂_apply] at h)
      rw [hΨ_split, boxOp_add, boxOp_sub, boxOp_smul, heqn_F x₀, hself] at hbox_Ψ_nonpos
      have hcomb : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b) * (-ψ k x₀ + Λ) ^ (b - 1) *
          ((w₀ x₀) ^ p / Ak k) ^ ((1 : ℝ) / (n : ℝ)) ≤ Mθ := by
        have hmul_pot := mul_le_mul_of_nonneg_left hpot'
          (show 0 ≤ ε * b * (-ψ k x₀ + Λ) ^ (b - 1) by positivity)
        have hmul_θ := mul_le_mul_of_nonneg_left hθ_box hδ_pos.le
        have hω_nn : 0 ≤ (1 - δ * K2 - ε * b * (-ψ k x₀ + Λ) ^ (b - 1)) *
            boxOp hωX hn hOp x₀ (c2PerturbedFormAt E ω₀ φ x₀) (hH x₀) (ω₀.1 x₀) := by
          have hδK : δ * K2 = (2 : ℝ)⁻¹ := by dsimp only [δ]; field_simp [hK2.ne']
          have hcoef_nn : 0 ≤ 1 - δ * K2 - ε * b * (-ψ k x₀ + Λ) ^ (b - 1) := by
            linarith [hδK, hcoef_le_half]
          exact mul_nonneg hcoef_nn hbox_ω_pos.le
        have hMθ_ge : 1 + δ * cθ ≤ Mθ := le_max_left _ _
        linarith
      -- Raise to `n`-th power and conclude `w₀ x₀ ≤ ε * (-ψ k x₀ + Λ)^b`.
      have hlhs_nn : 0 ≤ (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b) *
          (-ψ k x₀ + Λ) ^ (b - 1) * ((w₀ x₀) ^ p / Ak k) ^ ((1 : ℝ) / (n : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg hγ_pos.le _))
          (mul_nonneg hε_pos.le hb_pos.le)) (Real.rpow_nonneg hshift_x₀.le _))
          (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hx₀_w.le p) (hAk_pos k).le) _)
      have hpow_n := Real.rpow_le_rpow hlhs_nn hcomb hn_pos.le
      rw [Real.mul_rpow
            (mul_nonneg (mul_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg hγ_pos.le _))
              (mul_nonneg hε_pos.le hb_pos.le)) (Real.rpow_nonneg hshift_x₀.le _))
            (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hx₀_w.le p) (hAk_pos k).le) _),
        Real.mul_rpow
            (mul_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg hγ_pos.le _))
              (mul_nonneg hε_pos.le hb_pos.le))
            (Real.rpow_nonneg hshift_x₀.le _),
        ← Real.rpow_mul hshift_x₀.le,
        ← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hx₀_w.le p) (hAk_pos k).le),
        one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow_n
      have hpow_n' : ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b)) ^ (n : ℝ) *
          (-ψ k x₀ + Λ) ^ ((b - 1) * (n : ℝ)) * (w₀ x₀) ^ p ≤ Mθ ^ (n : ℝ) * Ak k := by
        have h1_base : ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b)) ^ (n : ℝ) *
            (-ψ k x₀ + Λ) ^ ((b - 1) * (n : ℝ)) * ((w₀ x₀) ^ p / Ak k) ≤ Mθ ^ (n : ℝ) := by
          simpa only [one_div] using hpow_n
        have h1 := mul_le_mul_of_nonneg_right h1_base (hAk_pos k).le
        rwa [mul_assoc _ ((w₀ x₀) ^ p / Ak k), div_mul_cancel₀ _ (hAk_pos k).ne'] at h1
      have hε_id : ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b)) ^ (n : ℝ) * ε ^ p =
          Mθ ^ (n : ℝ) * Ak k := by
        have hinner : (n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b) =
            (((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ))) / ((n : ℝ) + p)) * ε := by
          dsimp only [b]; ring
        rw [hinner, Real.mul_rpow (by positivity) hε_pos.le, mul_assoc, ← Real.rpow_add hε_pos]
        dsimp only [ε]
        rw [Real.mul_rpow hCε_pos.le (Real.rpow_nonneg (hAk_pos k).le _),
          ← Real.rpow_mul (hAk_pos k).le]
        have he_ak : (1 : ℝ) / ((n : ℝ) + p) * ((n : ℝ) + p) = 1 :=
          one_div_mul_cancel hnp_pos.ne'
        rw [he_ak, Real.rpow_one]
        dsimp only [Cε]
        rw [← Real.rpow_mul (by positivity)]
        have he_cε : b * ((n : ℝ) + p) = (n : ℝ) := by dsimp only [b]; field_simp [hnp_pos.ne']
        rw [he_cε]
        calc (((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ))) / ((n : ℝ) + p)) ^ (n : ℝ) *
              ((((n : ℝ) + p) * Mθ / ((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)))) ^ (n : ℝ) * Ak k)
            = (((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ))) / ((n : ℝ) + p)) ^ (n : ℝ) *
                ((((n : ℝ) + p) / ((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)))) ^ (n : ℝ) *
                  (Mθ ^ (n : ℝ) * Ak k)) := by
                have hsplit :
                    (((n : ℝ) + p) * Mθ / ((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)))) ^ (n : ℝ) =
                    (((n : ℝ) + p) / ((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)))) ^ (n : ℝ) *
                      Mθ ^ (n : ℝ) := by
                  rw [mul_div_right_comm,
                    Real.mul_rpow (div_nonneg hnp_pos.le (by positivity)) hMθ_pos.le]
                rw [hsplit]
                ring
          _ = Mθ ^ (n : ℝ) * Ak k := by
                rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
                  div_mul_div_cancel₀ hnp_pos.ne', div_self (by positivity),
                  Real.one_rpow, one_mul]
      rw [← hε_id] at hpow_n'
      have hb_exp : (b - 1) * (n : ℝ) = -b * p := by
        dsimp only [b]; field_simp [hn_pos.ne', hnp_pos.ne']; ring
      rw [hb_exp] at hpow_n'
      have hcancel : (-ψ k x₀ + Λ) ^ (-b * p) * (w₀ x₀) ^ p ≤ ε ^ p := by
        have hpos_fac : 0 < ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b)) ^ (n : ℝ) := by positivity
        have h1 : ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b)) ^ (n : ℝ) *
            ((-ψ k x₀ + Λ) ^ (-b * p) * (w₀ x₀) ^ p) ≤
            ((n : ℝ) * γ ^ ((1 : ℝ) / (n : ℝ)) * (ε * b)) ^ (n : ℝ) * ε ^ p := by linarith
        exact le_of_mul_le_mul_left h1 hpos_fac
      have hpow_p := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hshift_x₀.le _) (Real.rpow_nonneg hx₀_w.le p))
        hcancel (div_nonneg zero_le_one hp.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hshift_x₀.le _) (Real.rpow_nonneg hx₀_w.le p),
        ← Real.rpow_mul hshift_x₀.le, ← Real.rpow_mul hx₀_w.le, ← Real.rpow_mul hε_pos.le,
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one,
        show -b * p * ((1 : ℝ) / p) = -b by field_simp [hp.ne'],
        Real.rpow_neg hshift_x₀.le] at hpow_p
      have hw_le_bar : w₀ x₀ ≤ ε * (-ψ k x₀ + Λ) ^ b := by
        rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hshift_x₀ b)] at hpow_p
        linarith
      intro y
      have hmy := hmax_all y
      dsimp only [Ψ] at hmy
      rw [neg_mul] at hmy
      linarith

end CoupledBarrier

/-! ### Part 2: Proof of Theorem 3 and Intended-Domain Non-Vacuity -/

section Theorem3Main

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]

omit [T2Space X] [ConnectedSpace X] [Nonempty X] in
/-- **Higher entropy bound from $L^2(X, \omega_X^n)$ bound on $e^{nF}$**:
if $\int_X e^{2 n F} \omega_X^n \le M_2$, then $\mathrm{Ent}_{n+1}(e^{nF}) = \int_X e^{nF} |F|^{n+1}
\omega_X^n \le (n+1)! \, (V_{\omega_X} + M_2)$. -/
private lemma ent_succ_le_of_l2_exp
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn0 : 0 < n)
    {F : X → ℝ} (hF : Continuous F) {M2 : ℝ}
    (hL2 : ∫ x : X, Real.exp (2 * (n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ M2) :
    ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1) ∂hωX.kahlerVolMeasure ≤
      ((n + 1).factorial : ℝ) * ((hωX.kahlerVolMeasure Set.univ).toReal + M2) := by
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
  have hb_cont : Continuous (fun x : X ↦ Real.exp (2 * (n : ℝ) * F x)) :=
    Real.continuous_exp.comp (continuous_const.mul hF)
  have hlhs_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul hF)).mul
      ((continuous_abs.comp hF).rpow_const fun _ ↦ Or.inr (by positivity))
  have hfac_pos : (0 : ℝ) < (n + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1) ∂hωX.kahlerVolMeasure
      ≤ ∫ x : X, ((n + 1).factorial : ℝ) *
          (1 + Real.exp (2 * (n : ℝ) * F x)) ∂hωX.kahlerVolMeasure := by
        refine integral_mono (continuous_integrable hlhs_cont)
          ((continuous_integrable (continuous_const.add hb_cont)).const_mul
            ((n + 1).factorial : ℝ)) fun x ↦ ?_
        have hpow_nat : |F x| ^ ((n : ℝ) + 1) = |F x| ^ (n + 1) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        have hfact : |F x| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp |F x| :=
          Real.pow_div_factorial_le_exp |F x| (abs_nonneg _) (n + 1)
        have hfact' : |F x| ^ ((n : ℝ) + 1) ≤ ((n + 1).factorial : ℝ) * Real.exp |F x| := by
          rw [hpow_nat]; exact (div_le_iff₀' hfac_pos).mp hfact
        rcases le_total (F x) 0 with hle | hge
        · have hexp_le : Real.exp ((n : ℝ) * F x) ≤ Real.exp (F x) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h1 : Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1) ≤
              ((n + 1).factorial : ℝ) * 1 := by
            calc Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1)
                ≤ Real.exp (F x) * (((n + 1).factorial : ℝ) * Real.exp |F x|) :=
                  mul_le_mul hexp_le hfact' (Real.rpow_nonneg (abs_nonneg _) _)
                    (Real.exp_pos _).le
              _ = ((n + 1).factorial : ℝ) * (Real.exp (F x) * Real.exp (-F x)) := by
                  rw [abs_of_nonpos hle]; ring
              _ = ((n + 1).factorial : ℝ) * 1 := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h2 : ((n + 1).factorial : ℝ) * 1 ≤
              ((n + 1).factorial : ℝ) * (1 + Real.exp (2 * (n : ℝ) * F x)) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (2 * (n : ℝ) * F x)]) hfac_pos.le
          exact h1.trans h2
        · have hexp_n : Real.exp |F x| ≤ Real.exp ((n : ℝ) * F x) := by
            rw [abs_of_nonneg hge]; exact Real.exp_le_exp.mpr (by nlinarith)
          have h1 : Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1) ≤
              ((n + 1).factorial : ℝ) * Real.exp (2 * (n : ℝ) * F x) := by
            calc Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1)
                ≤ Real.exp ((n : ℝ) * F x) *
                    (((n + 1).factorial : ℝ) * Real.exp ((n : ℝ) * F x)) :=
                  mul_le_mul_of_nonneg_left (hfact'.trans
                    (mul_le_mul_of_nonneg_left hexp_n hfac_pos.le)) (Real.exp_pos _).le
              _ = ((n + 1).factorial : ℝ) *
                    (Real.exp ((n : ℝ) * F x) * Real.exp ((n : ℝ) * F x)) := by ring
              _ = ((n + 1).factorial : ℝ) * Real.exp (2 * (n : ℝ) * F x) := by
                  rw [← Real.exp_add, show (n : ℝ) * F x + (n : ℝ) * F x = 2 * (n : ℝ) * F x by
                    ring]
          have h2 : ((n + 1).factorial : ℝ) * Real.exp (2 * (n : ℝ) * F x) ≤
              ((n + 1).factorial : ℝ) * (1 + Real.exp (2 * (n : ℝ) * F x)) :=
            mul_le_mul_of_nonneg_left (by linarith) hfac_pos.le
          exact h1.trans h2
    _ = ((n + 1).factorial : ℝ) *
          (VX + ∫ x : X, Real.exp (2 * (n : ℝ) * F x) ∂hωX.kahlerVolMeasure) := by
        rw [integral_const_mul, integral_add (continuous_integrable continuous_const)
          (continuous_integrable hb_cont), integral_const, smul_eq_mul, mul_one]
        rfl
    _ ≤ ((n + 1).factorial : ℝ) * (VX + M2) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hL2 VX) hfac_pos.le

/-- **Uniform $L^2(X, \omega_X^n)$ bound on $e^{nF}$ for the coupled system**:
under the assumptions of Theorem 3, $\int_X e^{2 n F} \omega_X^n \le M_2$
for a uniform constant $M_2 > 0$ depending only on $(n, p, \omega_X, \kappa, \gamma,
  M_{\mathrm{vol}},
c_\theta, K_1, K_2)$. -/
private theorem coupledSystem_exp_l2_bound
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {p Mvol K1 K2 : ℝ} (hp : 0 < p)
    (hMvol : 0 < Mvol) (hK1 : 0 < K1) (hK2 : 0 < K2) (cθ : ℝ) :
    ∃ M2 : ℝ, 0 < M2 ∧
      ∀ {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ),
        ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
          (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
            ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
              κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
          ∀ {θ : SmoothTwoForm 𝓘(ℝ, E) X},
            (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
              -K2 * ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
                θ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
            ∀ {cω : ℝ} {F : X → ℝ} {φ : X → ℝ},
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 F →
              cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal ≤ Mvol →
              ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure =
                (hωX.kahlerVolMeasure Set.univ).toReal →
              ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K1 →
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
              sSup (Set.range φ) = 0 →
              (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
                (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ) →
              (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
                (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
                  cω * Real.exp (F x)) →
              (∀ x : X,
                boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
                  (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)
                  (c2IDelDelBarAt E F x) =
                  -cθ + boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
                    (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) (θ.1 x)) →
              ∫ x : X, Real.exp (2 * (n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ M2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
  have hVX_pos : 0 < VX :=
    ENNReal.toReal_pos (hωX.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  let q : ℝ := if p < (n : ℝ) then (n : ℝ) / ((n : ℝ) - p) else 2
  have hq_gt1 : 1 < q := by
    dsimp only [q]
    split_ifs with hlt
    · rw [one_lt_div (by linarith)]; linarith
    · norm_num
  have hq_pos : 0 < q := lt_trans zero_lt_one hq_gt1
  obtain ⟨_, _, Ce, _, _, hCe, hT1⟩ :=
    theorem1_trudinger_and_energy hωX hn hn0 hγ hκ hp hq_pos
      (fun hlt ↦ by simp [q, hlt]) hMvol hK1
  obtain ⟨β, CX, hβ, hCX, hTian⟩ := exists_uniform_tian_alpha_of_le_smul hωX hn hκ
  let δ : ℝ := 1 / (2 * K2)
  have hδ_pos : 0 < δ := by positivity
  let Mθ : ℝ := max (1 + δ * cθ) 1
  have hMθ_pos : 0 < Mθ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b : ℝ := (n : ℝ) / ((n : ℝ) + p)
  have hb_pos : 0 < b := by positivity
  have hb_lt1 : b < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1b_pos : 0 < 1 - b := by linarith
  let Cε : ℝ := (((n : ℝ) + p) * Mθ / ((n : ℝ) ^ 2 * γ ^ ((1 : ℝ) / (n : ℝ)))) ^ b
  let CΛ : ℝ := (2 * (n : ℝ) * Cε / ((n : ℝ) + p)) ^ (((n : ℝ) + p) / p)
  have hCε_pos : 0 < Cε := Real.rpow_pos_of_pos (by positivity) b
  have hCΛ_pos : 0 < CΛ := Real.rpow_pos_of_pos (by positivity) _
  let Cφp : ℝ := Ce ^ (1 / q) * VX ^ (1 - 1 / q)
  have hCφp_pos : 0 < Cφp := by positivity
  let Abd : ℝ := Mvol * ((2 : ℝ) ^ p * (Cφp + δ ^ p * K1)) + 1
  have hAbd_pos : 0 < Abd := by positivity
  let Cbar : ℝ := Cε * Abd ^ ((1 : ℝ) / ((n : ℝ) + p))
  have hCbar_pos : 0 < Cbar := by positivity
  -- Choose `η > 0` small so that `(2 * n / δ) * Cbar * η ≤ β`, and bound `t^b ≤ η * t + C_η`.
  let η : ℝ := β * δ / (2 * (n : ℝ) * Cbar)
  have hη_pos : 0 < η := by positivity
  let Cη : ℝ := (1 - b) * (η / b) ^ (-b / (1 - b))
  have hCη_pos : 0 < Cη := by positivity
  let Cshift : ℝ := (2 * (n : ℝ) / δ) * Cbar * (η * (CΛ * Abd ^ ((1 : ℝ) / p)) + Cη)
  let M2 : ℝ := max VX (Real.exp Cshift * CX)
  have hM2_pos : 0 < M2 := lt_of_lt_of_le hVX_pos (le_max_left _ _)
  refine ⟨M2, hM2_pos, ?_⟩
  intro Γ f hOp ω₀ hω hω_le θ hθ_low cω F φ hF_c2 hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn
    heqn_F
  have hcω : 0 < cω := by
    let x₀ : X := Classical.arbitrary X
    have hpos : 0 < cω * Real.exp (F x₀) := heqn x₀ ▸ hOp.pos_on (hlam x₀)
    exact pos_of_mul_pos_left hpos (Real.exp_pos (F x₀)).le
  have := hωX.isOpenPosMeasure_kahlerVolMeasure
  have hφ_np : ∀ x : X, φ x ≤ 0 := by
    intro x
    have hbdd : BddAbove (Set.range φ) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image hφ_c2.continuous).bddAbove
    rw [← hφ_sup]; exact le_csSup hbdd ⟨x, rfl⟩
  let w₀ : X → ℝ := fun x ↦ -φ x + δ * F x
  let Ω : Set X := {z : X | 0 < w₀ z}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const
    (hφ_c2.continuous.neg.add (continuous_const.mul hF_c2.continuous))
  by_cases hΩ_empty : Ω = ∅
  · -- When `Ω = ∅`, `δ * F x ≤ φ x ≤ 0`, so `e^{2 n F x} ≤ 1` everywhere.
    have ha_cont : Continuous (fun x : X ↦ Real.exp (2 * (n : ℝ) * F x)) :=
      Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)
    calc ∫ x : X, Real.exp (2 * (n : ℝ) * F x) ∂hωX.kahlerVolMeasure
        ≤ ∫ _ : X, (1 : ℝ) ∂hωX.kahlerVolMeasure := by
          refine integral_mono (continuous_integrable ha_cont)
            (continuous_integrable continuous_const) fun x ↦ ?_
          have hnot : x ∉ Ω := by rw [hΩ_empty]; exact notMem_empty x
          have hw_le : -φ x + δ * F x ≤ 0 := not_lt.mp hnot
          have hF_le : F x ≤ 0 := by nlinarith [hφ_np x]
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = VX := by
          rw [integral_const, smul_eq_mul, mul_one]; rfl
      _ ≤ M2 := le_max_left _ _
  · -- When `Ω ≠ ∅`, bound `Ainf` by Theorem 1 + Hölder and apply the auxiliary barrier.
    obtain ⟨x_in, hx_in⟩ := Set.nonempty_iff_ne_empty.mpr hΩ_empty
    have hEn_pq :=
      (hT1 hOp hω hω_le hF_c2.continuous hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn).2
    -- Deduce `∫ (-φ)^p e^{nF} ω_X^n ≤ Cφp` by Hölder's inequality with exponent `q > 1`.
    have hφp_int :
        ∫ x : X, (-φ x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤ Cφp := by
      let μF : Measure X :=
        hωX.kahlerVolMeasure.withDensity (fun x ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x)))
      have hF_meas : Measurable (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
        (Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)).measurable
      have hF_nn : ∀ x : X, 0 ≤ Real.exp ((n : ℝ) * F x) := fun _ ↦ (Real.exp_pos _).le
      have : IsFiniteMeasure μF := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        have hexpF_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x)) :=
          Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)
        have hfin := (continuous_integrable (μ := hωX.kahlerVolMeasure) hexpF_cont).2
        simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hF_nn _)] using hfin
      let u_fn : X → ℝ := fun x ↦ (-φ x) ^ p
      have hu_cont : Continuous u_fn :=
        (hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr hp.le
      have huq_cont : Continuous (fun x : X ↦ u_fn x ^ q) :=
        hu_cont.rpow_const fun _ ↦ Or.inr hq_pos.le
      have hhol := holder_rpow_one (μ := μF)
        (fun x ↦ Real.rpow_nonneg (by linarith [hφ_np x]) p)
        (continuous_integrable (μ := μF) hu_cont) hq_gt1
        (continuous_integrable (μ := μF) huq_cont)
      have hrew_lhs : ∫ x, u_fn x ∂μF =
          ∫ x : X, (-φ x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure := by
        have hdens : (fun x : X ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x))) =
            fun x : X ↦ ((Real.exp ((n : ℝ) * F x)).toNNReal : ℝ≥0∞) := rfl
        simp only [μF]
        rw [hdens, integral_withDensity_eq_integral_smul hF_meas.real_toNNReal]
        simp only [NNReal.smul_def, smul_eq_mul]
        simp_rw [Real.coe_toNNReal _ (hF_nn _)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [u_fn, mul_comm])
      have hrew_u : (∫ x, u_fn x ^ q ∂μF) ^ (1 / q) =
          (∫ x : X, (-φ x) ^ (p * q) * Real.exp ((n : ℝ) * F x)
            ∂hωX.kahlerVolMeasure) ^ (1 / q) := by
        congr 1
        have hdens : (fun x : X ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * F x))) =
            fun x : X ↦ ((Real.exp ((n : ℝ) * F x)).toNNReal : ℝ≥0∞) := rfl
        dsimp only [μF]
        rw [hdens, integral_withDensity_eq_integral_smul hF_meas.real_toNNReal]
        simp only [NNReal.smul_def, smul_eq_mul]
        simp_rw [Real.coe_toNNReal _ (hF_nn _)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hx_nn : 0 ≤ -φ x := by linarith [hφ_np x]
        simp only [u_fn, ← Real.rpow_mul hx_nn, mul_comm]
      have hrew_v : (μF Set.univ).toReal ^ (1 - 1 / q) = VX ^ (1 - 1 / q) := by
        congr 1
        simp only [μF, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn)
          hF_meas.aestronglyMeasurable, hF_norm]
      rw [hrew_lhs, hrew_u, hrew_v] at hhol
      have hEn_nn : 0 ≤ ∫ x : X, (-φ x) ^ (p * q) * Real.exp ((n : ℝ) * F x)
          ∂hωX.kahlerVolMeasure :=
        integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hφ_np x]) _)
          (Real.exp_pos _).le
      exact hhol.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hEn_nn hEn_pq (by positivity))
        (Real.rpow_nonneg hVX_pos.le _))
    -- Bound `Ainf ≤ Abd - 1`.
    let Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
    have hVω_pos : 0 < Vω :=
      ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
    let Ainf : ℝ := (cω ^ n / Vω) * ∫ x in Ω,
      (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
    have hAinf_le : Ainf ≤ Abd - 1 := by
      have hpt : ∀ x ∈ Ω,
          (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x) ≤
            (2 : ℝ) ^ p * ((-φ x) ^ p * Real.exp ((n : ℝ) * F x) +
              δ ^ p * (Real.exp ((n : ℝ) * F x) * |F x| ^ p)) := by
        intro x hx
        have hx_pos : 0 < -φ x + δ * F x := hx
        have hφ_nn : 0 ≤ -φ x := by linarith [hφ_np x]
        have hpow_sum : (-φ x + δ * F x) ^ p ≤ (2 : ℝ) ^ p * ((-φ x) ^ p + (δ * |F x|) ^ p) := by
          have h1 : -φ x + δ * F x ≤ 2 * max (-φ x) (δ * |F x|) := by
            have hF_abs : F x ≤ |F x| := le_abs_self _
            have hm1 := le_max_left (-φ x) (δ * |F x|)
            have hm2 := le_max_right (-φ x) (δ * |F x|)
            nlinarith
          calc (-φ x + δ * F x) ^ p ≤ (2 * max (-φ x) (δ * |F x|)) ^ p :=
                Real.rpow_le_rpow hx_pos.le h1 hp.le
            _ = (2 : ℝ) ^ p * (max (-φ x) (δ * |F x|)) ^ p :=
                Real.mul_rpow zero_le_two (le_trans hφ_nn (le_max_left _ _))
            _ ≤ (2 : ℝ) ^ p * ((-φ x) ^ p + (δ * |F x|) ^ p) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total (-φ x) (δ * |F x|) with h12 | h12
                · rw [max_eq_right h12]; linarith [Real.rpow_nonneg hφ_nn p]
                · rw [max_eq_left h12]; linarith [Real.rpow_nonneg (mul_nonneg hδ_pos.le
                  (abs_nonneg (F x))) p]
        rw [Real.mul_rpow hδ_pos.le (abs_nonneg _)] at hpow_sum
        calc (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x)
            ≤ ((2 : ℝ) ^ p * ((-φ x) ^ p + δ ^ p * |F x| ^ p)) * Real.exp ((n : ℝ) * F x) :=
              mul_le_mul_of_nonneg_right hpow_sum (Real.exp_pos _).le
          _ = (2 : ℝ) ^ p * ((-φ x) ^ p * Real.exp ((n : ℝ) * F x) +
                δ ^ p * (Real.exp ((n : ℝ) * F x) * |F x| ^ p)) := by ring
      have hlhs_cont : Continuous
          (fun x : X ↦ (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x)) :=
        ((hφ_c2.continuous.neg.add (continuous_const.mul hF_c2.continuous)).rpow_const
          fun _ ↦ Or.inr hp.le).mul
          (Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous))
      have ha_cont : Continuous (fun x : X ↦ (-φ x) ^ p * Real.exp ((n : ℝ) * F x)) :=
        ((hφ_c2.continuous.neg).rpow_const fun _ ↦ Or.inr hp.le).mul
          (Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous))
      have hb_cont : Continuous (fun x : X ↦ Real.exp ((n : ℝ) * F x) * |F x| ^ p) :=
        (Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)).mul
          ((continuous_abs.comp hF_c2.continuous).rpow_const fun _ ↦ Or.inr hp.le)
      have hint_le :
          ∫ x in Ω, (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
            (2 : ℝ) ^ p * (Cφp + δ ^ p * K1) := by
        calc ∫ x in Ω, (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure
            ≤ ∫ x in Ω, (2 : ℝ) ^ p * ((-φ x) ^ p * Real.exp ((n : ℝ) * F x) +
                δ ^ p * (Real.exp ((n : ℝ) * F x) * |F x| ^ p)) ∂hωX.kahlerVolMeasure :=
              setIntegral_mono_on (continuous_integrable hlhs_cont).integrableOn
                (((continuous_integrable ha_cont).integrableOn.add
                  ((continuous_integrable hb_cont).integrableOn.const_mul (δ ^ p))).const_mul
                  ((2 : ℝ) ^ p))
                hΩ_open.measurableSet hpt
          _ = (2 : ℝ) ^ p *
                ((∫ x in Ω, (-φ x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure) +
                  δ ^ p * (∫ x in Ω, Real.exp ((n : ℝ) * F x) * |F x| ^ p
                    ∂hωX.kahlerVolMeasure)) := by
              rw [MeasureTheory.integral_const_mul,
                integral_add (continuous_integrable ha_cont).integrableOn
                  ((continuous_integrable hb_cont).integrableOn.const_mul (δ ^ p)),
                MeasureTheory.integral_const_mul]
          _ ≤ (2 : ℝ) ^ p * (Cφp + δ ^ p * K1) := by
              have h1 : ∫ x in Ω, (-φ x) ^ p * Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure ≤
                Cφp :=
                (setIntegral_le_integral (continuous_integrable ha_cont)
                  (Eventually.of_forall fun x ↦ mul_nonneg
                    (Real.rpow_nonneg (by linarith [hφ_np x]) p) (Real.exp_pos _).le)).trans hφp_int
              have h2 : ∫ x in Ω, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K1 :=
                (setIntegral_le_integral (continuous_integrable hb_cont)
                  (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le
                    (Real.rpow_nonneg (abs_nonneg _) p))).trans hF_ent
              exact mul_le_mul_of_nonneg_left
                (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
      dsimp only [Ainf, Abd]
      have hlhs_nn : 0 ≤ ∫ x in Ω, (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x)
          ∂hωX.kahlerVolMeasure :=
        setIntegral_nonneg hΩ_open.measurableSet fun x (hx : 0 < -φ x + δ * F x) ↦
          mul_nonneg (Real.rpow_nonneg hx.le p) (Real.exp_pos _).le
      calc (cω ^ n / Vω) * ∫ x in Ω, (-φ x + δ * F x) ^ p * Real.exp ((n : ℝ) * F x)
            ∂hωX.kahlerVolMeasure
          ≤ Mvol * ((2 : ℝ) ^ p * (Cφp + δ ^ p * K1)) :=
            mul_le_mul hMvol_le hint_le hlhs_nn hMvol.le
        _ = Mvol * ((2 : ℝ) ^ p * (Cφp + δ ^ p * K1)) + 1 - 1 := by ring
    -- Apply auxiliary coupled barrier and pick `k` large so `Ak k ≤ Abd`.
    obtain ⟨ψ, Ak, hψ_mem, hψ_sup, hAk_pos, hAk_lim, hbar_pt⟩ :=
      exists_aux_mongeAmpere_coupled_bound hωX hn hn0 hOp hω hK2 hθ_low hF_c2 hφ_c2 hlam
        heqn heqn_F hp
    obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hAk_lim 1 zero_lt_one)
    have hAk0_le : Ak k₀ ≤ Abd := by
      have hd := Real.dist_eq (Ak k₀) Ainf ▸ hk₀ k₀ le_rfl
      linarith [(abs_lt.mp hd).2]
    have hψ_np : ∀ x : X, ψ k₀ x ≤ 0 := by
      intro x
      have hbdd : BddAbove (Set.range (ψ k₀)) := by
        rw [← Set.image_univ]; exact (isCompact_univ.image (ψ k₀).contMDiff.continuous).bddAbove
      rw [← hψ_sup k₀]; exact le_csSup hbdd ⟨x, rfl⟩
    -- Young's inequality `t^b ≤ η * t + Cη` for `t ≥ 0`, `0 < b < 1`.
    have hyoung_b : ∀ {t : ℝ}, 0 ≤ t → t ^ b ≤ η * t + Cη := by
      intro t ht
      have hconj : (1 / b).HolderConjugate (1 / (1 - b)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div hb_pos).mpr hb_lt1, ?_⟩
        field_simp [hb_pos.ne', h1b_pos.ne']; ring
      have hy := Real.young_inequality_of_nonneg (a := (η / b) ^ b * t ^ b)
        (b := (η / b) ^ (-b)) (by positivity) (by positivity) hconj
      have hlhs_y : ((η / b) ^ b * t ^ b) * (η / b) ^ (-b) = t ^ b := by
        calc ((η / b) ^ b * t ^ b) * (η / b) ^ (-b)
            = t ^ b * ((η / b) ^ b * (η / b) ^ (-b)) := by ring
          _ = t ^ b * (η / b) ^ (b + -b) := by rw [← Real.rpow_add (by positivity)]
          _ = t ^ b := by simp
      have hrhs_y1 : ((η / b) ^ b * t ^ b) ^ (1 / b) / (1 / b) = η * t := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht b),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul ht,
          mul_one_div_cancel hb_pos.ne', Real.rpow_one, Real.rpow_one]
        field_simp [hb_pos.ne']
      have hrhs_y2 : ((η / b) ^ (-b)) ^ (1 / (1 - b)) / (1 / (1 - b)) = Cη := by
        rw [← Real.rpow_mul (by positivity)]
        dsimp only [Cη]
        have hexp : -b * (1 / (1 - b)) = -b / (1 - b) := by ring
        rw [hexp, one_div, div_inv_eq_mul, mul_comm]
      linarith
    have hpt_exp : ∀ x : X, Real.exp (2 * (n : ℝ) * F x) ≤ Real.exp Cshift * Real.exp (-β * ψ k₀
      x) := by
      intro x
      have hψ_nn : 0 ≤ -ψ k₀ x := by linarith [hψ_np x]
      have hshift_nn : 0 ≤ -ψ k₀ x + CΛ * Ak k₀ ^ ((1 : ℝ) / p) :=
        add_nonneg hψ_nn (mul_nonneg hCΛ_pos.le (Real.rpow_nonneg (hAk_pos k₀).le _))
      have hb_x := hbar_pt k₀ x
      have hAk_pow1 : Ak k₀ ^ ((1 : ℝ) / ((n : ℝ) + p)) ≤ Abd ^ ((1 : ℝ) / ((n : ℝ) + p)) :=
        Real.rpow_le_rpow (hAk_pos k₀).le hAk0_le (by positivity)
      have hAk_pow2 : Ak k₀ ^ ((1 : ℝ) / p) ≤ Abd ^ ((1 : ℝ) / p) :=
        Real.rpow_le_rpow (hAk_pos k₀).le hAk0_le (by positivity)
      have hδF_le : δ * F x ≤ Cbar * (η * (-ψ k₀ x + CΛ * Abd ^ ((1 : ℝ) / p)) + Cη) := by
        calc δ * F x ≤ -φ x + δ * F x := by linarith [hφ_np x]
          _ ≤ Cε * Ak k₀ ^ ((1 : ℝ) / ((n : ℝ) + p)) *
                (-ψ k₀ x + CΛ * Ak k₀ ^ ((1 : ℝ) / p)) ^ b := hb_x
          _ ≤ Cbar * (-ψ k₀ x + CΛ * Ak k₀ ^ ((1 : ℝ) / p)) ^ b := by
                dsimp only [Cbar]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hAk_pow1 hCε_pos.le)
                  (Real.rpow_nonneg hshift_nn b)
          _ ≤ Cbar * (η * (-ψ k₀ x + CΛ * Ak k₀ ^ ((1 : ℝ) / p)) + Cη) :=
                mul_le_mul_of_nonneg_left (hyoung_b hshift_nn) hCbar_pos.le
          _ ≤ Cbar * (η * (-ψ k₀ x + CΛ * Abd ^ ((1 : ℝ) / p)) + Cη) := by
                have h1 : CΛ * Ak k₀ ^ ((1 : ℝ) / p) ≤ CΛ * Abd ^ ((1 : ℝ) / p) :=
                  mul_le_mul_of_nonneg_left hAk_pow2 hCΛ_pos.le
                have h2 : -ψ k₀ x + CΛ * Ak k₀ ^ ((1 : ℝ) / p) ≤
                    -ψ k₀ x + CΛ * Abd ^ ((1 : ℝ) / p) := add_le_add_right h1 _
                have h3 : η * (-ψ k₀ x + CΛ * Ak k₀ ^ ((1 : ℝ) / p)) + Cη ≤
                    η * (-ψ k₀ x + CΛ * Abd ^ ((1 : ℝ) / p)) + Cη :=
                  add_le_add_left (mul_le_mul_of_nonneg_left h2 hη_pos.le) _
                exact mul_le_mul_of_nonneg_left h3 hCbar_pos.le
      have hcoef_η : (2 * (n : ℝ) / δ) * Cbar * η = β := by
        dsimp only [η]; field_simp [hδ_pos.ne', hn_pos.ne', hCbar_pos.ne']
      have h2nF : 2 * (n : ℝ) * F x ≤ Cshift + (-β * ψ k₀ x) := by
        calc 2 * (n : ℝ) * F x = (2 * (n : ℝ) / δ) * (δ * F x) := by field_simp [hδ_pos.ne']
          _ ≤ (2 * (n : ℝ) / δ) * (Cbar * (η * (-ψ k₀ x + CΛ * Abd ^ ((1 : ℝ) / p)) + Cη)) :=
                mul_le_mul_of_nonneg_left hδF_le (by positivity)
          _ = Cshift + ((2 * (n : ℝ) / δ) * Cbar * η) * (-ψ k₀ x) := by dsimp only [Cshift]; ring
          _ = Cshift + (-β * ψ k₀ x) := by rw [hcoef_η]; ring
      calc Real.exp (2 * (n : ℝ) * F x) ≤ Real.exp (Cshift + (-β * ψ k₀ x)) :=
            Real.exp_le_exp.mpr h2nF
        _ = Real.exp Cshift * Real.exp (-β * ψ k₀ x) := Real.exp_add _ _
    have ha_cont : Continuous (fun x : X ↦ Real.exp (2 * (n : ℝ) * F x)) :=
      Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)
    have hrhs_cont : Continuous (fun x : X ↦ Real.exp (-β * ψ k₀ x)) :=
      Real.continuous_exp.comp (continuous_const.mul (ψ k₀).contMDiff.continuous)
    calc ∫ x : X, Real.exp (2 * (n : ℝ) * F x) ∂hωX.kahlerVolMeasure
        ≤ ∫ x : X, Real.exp Cshift * Real.exp (-β * ψ k₀ x) ∂hωX.kahlerVolMeasure :=
          integral_mono (continuous_integrable ha_cont) ((continuous_integrable
            hrhs_cont).const_mul (Real.exp Cshift)) hpt_exp
      _ = Real.exp Cshift * ∫ x : X, Real.exp (-β * ψ k₀ x) ∂hωX.kahlerVolMeasure :=
          integral_const_mul _ _
      _ ≤ Real.exp Cshift * CX :=
          mul_le_mul_of_nonneg_left (hTian hω hω_le (hψ_mem k₀) (hψ_sup k₀)) (by positivity)
      _ ≤ M2 := le_max_right _ _

/-- **Theorem 3 (first part: uniform $C^0$ bound on $\varphi$ and upper bound on $F_\omega$)**
(`\label{thm:main3}` in `main.tex` Sections 2 and 4):
For any $p > 0$ (in particular $p \in (0, n]$), smooth $(1,1)$-form $\theta$ with
$\theta \ge -K_2 \omega$ ($K_2 > 0$), and $C^2$ solution $(\varphi, F_\omega)$ with
$F_\omega \in C^2(X, \mathbb{R})$ of the coupled system `\label{eqn:3.1}`,
$$|\varphi(x)| \le C \quad \text{and} \quad F_\omega(x) \le C \quad \text{for all } x \in X,$$
where $C > 0$ depends only on $(n, p, \omega_X, \kappa, \gamma, c_\omega^n / V_\omega, c_\theta,
K_1, K_2)$. -/
theorem theorem3_coupled_system_estimate
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {p Mvol K1 K2 : ℝ} (hp : 0 < p)
    (hMvol : 0 < Mvol) (hK1 : 0 < K1) (hK2 : 0 < K2) (cθ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ),
        ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
          (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
            ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
              κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
          ∀ {θ : SmoothTwoForm 𝓘(ℝ, E) X},
            (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
              -K2 * ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
                θ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
            ∀ {cω : ℝ} {F : X → ℝ} {φ : X → ℝ},
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 F →
              cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal ≤ Mvol →
              ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure =
                (hωX.kahlerVolMeasure Set.univ).toReal →
              ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K1 →
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
              sSup (Set.range φ) = 0 →
              (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
                (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ) →
              (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
                (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
                  cω * Real.exp (F x)) →
              (∀ x : X,
                boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
                  (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)
                  (c2IDelDelBarAt E F x) =
                  -cθ + boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
                    (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) (θ.1 x)) →
              (∀ x : X, |φ x| ≤ C) ∧ (∀ x : X, F x ≤ C) := by
  let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
  have hVX_pos : 0 < VX :=
    ENNReal.toReal_pos (hωX.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  obtain ⟨M2, hM2, hExpL2⟩ :=
    coupledSystem_exp_l2_bound hωX hn hn0 hγ hκ hp hMvol hK1 hK2 cθ
  let Knext : ℝ := ((n + 1).factorial : ℝ) * (VX + M2)
  have hKnext_pos : 0 < Knext := by positivity
  obtain ⟨Cφ, hCφ, hT2⟩ :=
    theorem2_linfty_estimate hωX hn hn0 hγ hκ (p := (n : ℝ) + 1) (by linarith) hMvol hKnext_pos
  let a : ℝ := max (cθ + K2) 0
  have ha_nn : 0 ≤ a := le_max_right _ _
  obtain ⟨CL3, hCL3, hL3⟩ :=
    lemma3_mean_value_inequality hωX hn hn0 hγ hκ (r := (n : ℝ) + 1) (by linarith)
      hMvol hKnext_pos hCφ.le ha_nn
  let C_F : ℝ := CL3 * (1 + Mvol * (VX + Knext + K2 * Cφ * VX))
  let C : ℝ := max Cφ C_F
  have hC_pos : 0 < C := lt_of_lt_of_le hCφ (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Γ f hOp ω₀ hω hω_le θ hθ_low cω F φ hF_c2 hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn
    heqn_F
  let hH := fun x u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w
  have hEnt_next :
      ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1) ∂hωX.kahlerVolMeasure ≤ Knext :=
    ent_succ_le_of_l2_exp hωX hn0 hF_c2.continuous
      (hExpL2 hOp hω hω_le hθ_low hF_c2 hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn heqn_F)
  have hφ_bd : ∀ x : X, |φ x| ≤ Cφ :=
    hT2 hOp hω hω_le hF_c2.continuous hMvol_le hF_norm hEnt_next hφ_c2 hφ_sup hlam heqn
  have hφ_np : ∀ x : X, φ x ≤ 0 := by
    intro x
    have hbdd : BddAbove (Set.range φ) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image hφ_c2.continuous).bddAbove
    rw [← hφ_sup]; exact le_csSup hbdd ⟨x, rfl⟩
  -- Apply Lemma 3 to `u := F - K2 * φ`.
  let u : X → ℝ := fun x ↦ F x - K2 * φ x
  have hu_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u :=
    hF_c2.sub (contMDiff_const.mul hφ_c2)
  have hbox_u : ∀ x : X,
      -a ≤ boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (c2IDelDelBarAt E u x) := by
    intro x
    have hK2φ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y ↦ K2 * φ y) :=
      contMDiff_const.mul hφ_c2
    have hdd : c2IDelDelBarAt E u x =
        c2IDelDelBarAt E F x - K2 • c2IDelDelBarAt E φ x := by
      have h1 : u = fun y ↦ F y - K2 * φ y := rfl
      rw [h1, c2IDelDelBarAt_sub hF_c2 hK2φ_c2 x, c2IDelDelBarAt_smul K2 x]
    rw [hdd, boxOp_sub, boxOp_smul, heqn_F x,
      boxOp_perturbed_self_eq_one hωX hn hOp x (hH x) (hlam x)]
    have hθ_box : -K2 * boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (ω₀.1 x) ≤
        boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (θ.1 x) := by
      have h1 := boxOp_mono hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (hlam x)
        (B₁ := (-K2) • ω₀.1 x) (B₂ := θ.1 x) (fun v ↦ by
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
          exact hθ_low x v)
      rwa [boxOp_smul] at h1
    have ha_ge : cθ + K2 ≤ a := le_max_left _ _
    linarith
  have hu_L1 :
      ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure ≤
        VX + Knext + K2 * Cφ * VX := by
    have h1_cont : Continuous (fun y : X ↦ |u y| * Real.exp ((n : ℝ) * F y)) :=
      (continuous_abs.comp hu_c2.continuous).mul
        (Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous))
    have ha_cont : Continuous (fun y : X ↦ Real.exp ((n : ℝ) * F y)) :=
      Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)
    have hb_cont : Continuous (fun y : X ↦ Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1)) :=
      ha_cont.mul ((continuous_abs.comp hF_c2.continuous).rpow_const fun _ ↦ Or.inr (by
        positivity))
    calc ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure
        ≤ ∫ y : X, ((1 + K2 * Cφ) * Real.exp ((n : ℝ) * F y) +
            Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1)) ∂hωX.kahlerVolMeasure := by
          refine integral_mono (continuous_integrable h1_cont)
            (((continuous_integrable ha_cont).const_mul (1 + K2 * Cφ)).add
              (continuous_integrable hb_cont)) fun y ↦ ?_
          have habs_u : |u y| ≤ 1 + |F y| ^ ((n : ℝ) + 1) + K2 * Cφ := by
            have htri : |F y - K2 * φ y| ≤ |F y| + |K2 * φ y| := abs_sub _ _
            rw [abs_mul, abs_of_pos hK2] at htri
            have hFy : |F y| ≤ 1 + |F y| ^ ((n : ℝ) + 1) := by
              rcases le_total |F y| 1 with hle1 | hgt1
              · linarith [Real.rpow_nonneg (abs_nonneg (F y)) ((n : ℝ) + 1)]
              · calc |F y| = |F y| ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ |F y| ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hgt1 (by linarith)
                  _ ≤ 1 + |F y| ^ ((n : ℝ) + 1) := by linarith
            have hK2φ : K2 * |φ y| ≤ K2 * Cφ := mul_le_mul_of_nonneg_left (hφ_bd y) hK2.le
            change |F y - K2 * φ y| ≤ _
            linarith
          calc |u y| * Real.exp ((n : ℝ) * F y)
              ≤ (1 + |F y| ^ ((n : ℝ) + 1) + K2 * Cφ) * Real.exp ((n : ℝ) * F y) :=
                mul_le_mul_of_nonneg_right habs_u (Real.exp_pos _).le
            _ = (1 + K2 * Cφ) * Real.exp ((n : ℝ) * F y) +
                  Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1) := by ring
      _ = (1 + K2 * Cφ) * VX +
            ∫ y : X, Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1) ∂hωX.kahlerVolMeasure := by
          rw [integral_add ((continuous_integrable ha_cont).const_mul (1 + K2 * Cφ))
            (continuous_integrable hb_cont), integral_const_mul, hF_norm]
      _ ≤ VX + Knext + K2 * Cφ * VX := by linarith
  have hu_sup :=
    hL3 hOp hω hω_le hF_c2.continuous hMvol_le hF_norm hEnt_next hφ_c2 hφ_bd hlam heqn hu_c2 hbox_u
  refine ⟨fun x ↦ (hφ_bd x).trans (le_max_left _ _), fun x ↦ ?_⟩
  have hx_u := hu_sup x
  have hVω_pos : 0 < (hω.kahlerVolMeasure Set.univ).toReal :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  have hN_le : (cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal) *
      ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure ≤
      Mvol * (VX + Knext + K2 * Cφ * VX) :=
    mul_le_mul hMvol_le hu_L1
      (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hMvol.le
  have hFx_le : F x ≤ C_F := by
    have hK2φ_nn : 0 ≤ K2 * (-φ x) := mul_nonneg hK2.le (by linarith [hφ_np x])
    have h1 : F x ≤ u x := by dsimp only [u]; linarith
    have h2 : CL3 * (1 + (cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal) *
        ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure) ≤ C_F := by
      dsimp only [C_F]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hN_le 1) hCL3.le
    exact h1.trans (hx_u.trans h2)
  exact hFx_le.trans (le_max_right _ _)

/-- **Theorem 3 (second part: uniform lower bound on $F_\omega$ under $\theta \le K_3 \omega$)**
(`\label{thm:main3}`, equation `\label{eqn:K3}` in `main.tex` Sections 2 and 4):
For any $p > 0$ (in particular $p \in (0, n]$), under the hypotheses of
`theorem3_coupled_system_estimate` (with $F_\omega \in C^2(X, \mathbb{R})$), if in addition
$\theta \le K_3 \omega$ for some constant $K_3 \in \mathbb{R}$, then there exists a uniform constant
$C' > 0$ depending only on $(n, p, \omega_X, \kappa, \gamma, c_\omega^n / V_\omega, c_\theta,
K_1, K_2, K_3)$ such that
$$-C' \le F_\omega(x) \quad \text{for all } x \in X.$$ -/
theorem theorem3_coupled_system_lower_bound
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ)
    {p Mvol K1 K2 : ℝ} (hp : 0 < p)
    (hMvol : 0 < Mvol) (hK1 : 0 < K1) (hK2 : 0 < K2) (K3 cθ : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hOp : IsAdmissibleConeOperator n Γ f γ),
        ∀ {ω₀ : SmoothTwoForm 𝓘(ℝ, E) X} (hω : ω₀.IsKahler E),
          (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
            ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
              κ * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
          ∀ {θ : SmoothTwoForm 𝓘(ℝ, E) X},
            (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
              -K2 * ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
                θ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
            (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
              θ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
                K3 * ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) →
            ∀ {cω : ℝ} {F : X → ℝ} {φ : X → ℝ},
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 F →
              cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal ≤ Mvol →
              ∫ x : X, Real.exp ((n : ℝ) * F x) ∂hωX.kahlerVolMeasure =
                (hωX.kahlerVolMeasure Set.univ).toReal →
              ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ p ∂hωX.kahlerVolMeasure ≤ K1 →
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ →
              sSup (Set.range φ) = 0 →
              (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
                (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) ∈ Γ) →
              (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ω₀ φ x)
                (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)) =
                  cω * Real.exp (F x)) →
              (∀ x : X,
                boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
                  (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w)
                  (c2IDelDelBarAt E F x) =
                  -cθ + boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x)
                    (fun u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w) (θ.1 x)) →
              ∀ x : X, -C' ≤ F x := by
  let K3' : ℝ := max K3 1
  have hK3' : 0 < K3' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let VX : ℝ := (hωX.kahlerVolMeasure Set.univ).toReal
  have hVX_pos : 0 < VX :=
    ENNReal.toReal_pos (hωX.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  obtain ⟨M2, hM2, hExpL2⟩ :=
    coupledSystem_exp_l2_bound hωX hn hn0 hγ hκ hp hMvol hK1 hK2 cθ
  let Knext : ℝ := ((n + 1).factorial : ℝ) * (VX + M2)
  have hKnext_pos : 0 < Knext := by positivity
  obtain ⟨Cφ, hCφ, hT2⟩ :=
    theorem2_linfty_estimate hωX hn hn0 hγ hκ (p := (n : ℝ) + 1) (by linarith) hMvol hKnext_pos
  let a' : ℝ := max (-cθ + K3') 0
  have ha'_nn : 0 ≤ a' := le_max_right _ _
  obtain ⟨CL3, hCL3, hL3⟩ :=
    lemma3_mean_value_inequality hωX hn hn0 hγ hκ (r := (n : ℝ) + 1) (by linarith)
      hMvol hKnext_pos hCφ.le ha'_nn
  let C' : ℝ := CL3 * (1 + Mvol * (VX + Knext + K3' * Cφ * VX)) + K3' * Cφ
  have hC'_pos : 0 < C' := by positivity
  refine ⟨C', hC'_pos, ?_⟩
  intro Γ f hOp ω₀ hω hω_le θ hθ_low hθ_high cω F φ hF_c2 hMvol_le hF_norm hF_ent hφ_c2 hφ_sup
    hlam heqn heqn_F
  have hθ_high' : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      θ.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
        K3' * ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] := by
    intro x v
    have hω_nn : 0 ≤ ω₀.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] := by
      by_cases hv : v = 0
      · subst hv
        have h0 : (ω₀.1 x) ![0, SmoothAlmostComplexStructure.ofComplexManifold E X x 0] = 0 :=
          (ω₀.1 x).toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
        linarith
      · have hpos := (SmoothTwoForm.tames_iff.mp hω.tames) x v hv
        rw [SmoothBundleForm.eval₂_apply] at hpos
        exact hpos.le
    exact (hθ_high x v).trans (mul_le_mul_of_nonneg_right (le_max_left K3 1) hω_nn)
  let hH := fun x u w ↦ c2PerturbedFormAt_invariant hω.invariant φ x u w
  have hEnt_next :
      ∫ x : X, Real.exp ((n : ℝ) * F x) * |F x| ^ ((n : ℝ) + 1) ∂hωX.kahlerVolMeasure ≤ Knext :=
    ent_succ_le_of_l2_exp hωX hn0 hF_c2.continuous
      (hExpL2 hOp hω hω_le hθ_low hF_c2 hMvol_le hF_norm hF_ent hφ_c2 hφ_sup hlam heqn heqn_F)
  have hφ_bd : ∀ x : X, |φ x| ≤ Cφ :=
    hT2 hOp hω hω_le hF_c2.continuous hMvol_le hF_norm hEnt_next hφ_c2 hφ_sup hlam heqn
  -- Apply Lemma 3 to `u := -F - K3' * φ`.
  let u : X → ℝ := fun x ↦ -F x - K3' * φ x
  have hu_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u :=
    hF_c2.neg.sub (contMDiff_const.mul hφ_c2)
  have hbox_u : ∀ x : X,
      -a' ≤ boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (c2IDelDelBarAt E u x) := by
    intro x
    have hnegF_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y ↦ (-1 : ℝ) * F y) :=
      contMDiff_const.mul hF_c2
    have hK3φ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y ↦ K3' * φ y) :=
      contMDiff_const.mul hφ_c2
    have hdd : c2IDelDelBarAt E u x =
        -(c2IDelDelBarAt E F x) - K3' • c2IDelDelBarAt E φ x := by
      have h1 : u = fun y ↦ (-1 : ℝ) * F y - K3' * φ y := by
        funext y; dsimp only [u]; ring
      rw [h1, c2IDelDelBarAt_sub hnegF_c2 hK3φ_c2 x,
        c2IDelDelBarAt_smul (-1) x, neg_one_smul, c2IDelDelBarAt_smul K3' x]
    have hbox_neg :
        boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (-(c2IDelDelBarAt E F x)) =
          -boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (c2IDelDelBarAt E F x) := by
      have h1 : -(c2IDelDelBarAt E F x) = (-1 : ℝ) • c2IDelDelBarAt E F x := by simp
      rw [h1, boxOp_smul]; ring
    rw [hdd, boxOp_sub, hbox_neg, boxOp_smul, heqn_F x,
      boxOp_perturbed_self_eq_one hωX hn hOp x (hH x) (hlam x)]
    have hθ_box : boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (θ.1 x) ≤
        K3' * boxOp hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (ω₀.1 x) := by
      have h1 := boxOp_mono hωX hn hOp x (c2PerturbedFormAt E ω₀ φ x) (hH x) (hlam x)
        (B₁ := θ.1 x) (B₂ := K3' • ω₀.1 x) (fun v ↦ by
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
          exact hθ_high' x v)
      rwa [boxOp_smul] at h1
    have ha'_ge : -cθ + K3' ≤ a' := le_max_left _ _
    linarith
  have hu_L1 :
      ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure ≤
        VX + Knext + K3' * Cφ * VX := by
    have h1_cont : Continuous (fun y : X ↦ |u y| * Real.exp ((n : ℝ) * F y)) :=
      (continuous_abs.comp hu_c2.continuous).mul
        (Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous))
    have ha_cont : Continuous (fun y : X ↦ Real.exp ((n : ℝ) * F y)) :=
      Real.continuous_exp.comp (continuous_const.mul hF_c2.continuous)
    have hb_cont : Continuous (fun y : X ↦ Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1)) :=
      ha_cont.mul ((continuous_abs.comp hF_c2.continuous).rpow_const fun _ ↦ Or.inr (by
        positivity))
    calc ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure
        ≤ ∫ y : X, ((1 + K3' * Cφ) * Real.exp ((n : ℝ) * F y) +
            Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1)) ∂hωX.kahlerVolMeasure := by
          refine integral_mono (continuous_integrable h1_cont)
            (((continuous_integrable ha_cont).const_mul (1 + K3' * Cφ)).add
              (continuous_integrable hb_cont)) fun y ↦ ?_
          have habs_u : |u y| ≤ 1 + |F y| ^ ((n : ℝ) + 1) + K3' * Cφ := by
            have htri : |-F y - K3' * φ y| ≤ |-F y| + |K3' * φ y| := abs_sub _ _
            rw [abs_neg, abs_mul, abs_of_pos hK3'] at htri
            have hFy : |F y| ≤ 1 + |F y| ^ ((n : ℝ) + 1) := by
              rcases le_total |F y| 1 with hle1 | hgt1
              · linarith [Real.rpow_nonneg (abs_nonneg (F y)) ((n : ℝ) + 1)]
              · calc |F y| = |F y| ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ |F y| ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hgt1 (by linarith)
                  _ ≤ 1 + |F y| ^ ((n : ℝ) + 1) := by linarith
            have hK3φ : K3' * |φ y| ≤ K3' * Cφ := mul_le_mul_of_nonneg_left (hφ_bd y) hK3'.le
            change |-F y - K3' * φ y| ≤ _
            linarith
          calc |u y| * Real.exp ((n : ℝ) * F y)
              ≤ (1 + |F y| ^ ((n : ℝ) + 1) + K3' * Cφ) * Real.exp ((n : ℝ) * F y) :=
                mul_le_mul_of_nonneg_right habs_u (Real.exp_pos _).le
            _ = (1 + K3' * Cφ) * Real.exp ((n : ℝ) * F y) +
                  Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1) := by ring
      _ = (1 + K3' * Cφ) * VX +
            ∫ y : X, Real.exp ((n : ℝ) * F y) * |F y| ^ ((n : ℝ) + 1) ∂hωX.kahlerVolMeasure := by
          rw [integral_add ((continuous_integrable ha_cont).const_mul (1 + K3' * Cφ))
            (continuous_integrable hb_cont), integral_const_mul, hF_norm]
      _ ≤ VX + Knext + K3' * Cφ * VX := by linarith
  have hu_sup :=
    hL3 hOp hω hω_le hF_c2.continuous hMvol_le hF_norm hEnt_next hφ_c2 hφ_bd hlam heqn hu_c2 hbox_u
  intro x
  have hx_u := hu_sup x
  have hVω_pos : 0 < (hω.kahlerVolMeasure Set.univ).toReal :=
    ENNReal.toReal_pos (hω.kahlerVolMeasure_univ_pos).ne' (measure_ne_top _ _)
  have hN_le : (cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal) *
      ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure ≤
      Mvol * (VX + Knext + K3' * Cφ * VX) :=
    mul_le_mul hMvol_le hu_L1
      (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hMvol.le
  have hφ_np : φ x ≤ 0 := by
    have hbdd : BddAbove (Set.range φ) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image hφ_c2.continuous).bddAbove
    rw [← hφ_sup]; exact le_csSup hbdd ⟨x, rfl⟩
  have hK3φ_nn : 0 ≤ K3' * (-φ x) := mul_nonneg hK3'.le (by linarith)
  have h1 : -F x ≤ u x := by
    dsimp only [u]
    have heq : -F x - K3' * φ x = -F x + K3' * (-φ x) := by ring
    rw [heq]; linarith
  have h2 : CL3 * (1 + (cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal) *
      ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure) ≤ C' := by
    dsimp only [C']
    have hle1 : CL3 * (1 + (cω ^ n / (hω.kahlerVolMeasure Set.univ).toReal) *
        ∫ y : X, |u y| * Real.exp ((n : ℝ) * F y) ∂hωX.kahlerVolMeasure) ≤
        CL3 * (1 + Mvol * (VX + Knext + K3' * Cφ * VX)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hN_le 1) hCL3.le
    linarith [mul_nonneg hK3'.le hCφ.le]
  exact neg_le.mp (h1.trans (hx_u.trans h2))

end Theorem3Main

/-! ### Part 3: Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [MeasurableSpace X] [CompactSpace X] [Nonempty X]

/-- **Intended-domain joint non-vacuity check**: on any compact $n$-dimensional Kähler manifold
$(X, \omega_X)$ with $n \ge 1$, the complex Monge–Ampère operator $f(\lambda) =
(\prod_{j=1}^n \lambda_j)^{1/n}$ on $\Gamma_n$ (`mongeAmpere_isAdmissibleConeOperator`) with
$\omega = \omega_X$, $c_\omega = 1$, $F = 0$, $\varphi = 0$, $\theta = \omega_X$, $c_\theta = 1$,
and $K_1 = K_2 = K_3 = 1$ simultaneously satisfies all hypotheses of Theorems 1–3 and Lemma 3. -/
theorem coupledSystem_intended_domain_witness
    {ωX : SmoothTwoForm 𝓘(ℝ, E) X} (hωX : ωX.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {p : ℝ} (hp : 0 < p) :
    let Γ := GardingCone n n
    let f : (Fin n → ℝ) → ℝ := fun lam ↦ (∏ j : Fin n, lam j) ^ ((1 : ℝ) / (n : ℝ))
    let γ : ℝ := (n : ℝ)⁻¹ ^ n
    let θ0 : SmoothTwoForm 𝓘(ℝ, E) X := ωX
    let F0 : X → ℝ := fun _ ↦ 0
    let φ0 : X → ℝ := fun _ ↦ 0
    IsAdmissibleConeOperator n Γ f γ ∧
    (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
        (1 : ℝ) * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) ∧
    (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      -(1 : ℝ) * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
        θ0.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) ∧
    (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      θ0.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
        (1 : ℝ) * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]) ∧
    (1 : ℝ) ^ n / (hωX.kahlerVolMeasure Set.univ).toReal ≤
      1 / (hωX.kahlerVolMeasure Set.univ).toReal + 1 ∧
    ∫ x : X, Real.exp ((n : ℝ) * F0 x) ∂hωX.kahlerVolMeasure =
      (hωX.kahlerVolMeasure Set.univ).toReal ∧
    ∫ x : X, Real.exp ((n : ℝ) * F0 x) * |F0 x| ^ p ∂hωX.kahlerVolMeasure ≤ 1 ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 F0 ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ0 ∧
    sSup (Set.range φ0) = 0 ∧
    (∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ωX φ0 x)
      (fun u w ↦ c2PerturbedFormAt_invariant hωX.invariant φ0 x u w) ∈ Γ) ∧
    (∀ x : X, f (relEigenvalues hωX hn x (c2PerturbedFormAt E ωX φ0 x)
      (fun u w ↦ c2PerturbedFormAt_invariant hωX.invariant φ0 x u w)) =
        (1 : ℝ) * Real.exp (F0 x)) ∧
    (∀ x : X,
      boxOp hωX hn (mongeAmpere_isAdmissibleConeOperator hn0) x
        (c2PerturbedFormAt E ωX φ0 x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωX.invariant φ0 x u w)
        (c2IDelDelBarAt E F0 x) =
        -(1 : ℝ) + boxOp hωX hn (mongeAmpere_isAdmissibleConeOperator hn0) x
          (c2PerturbedFormAt E ωX φ0 x)
          (fun u w ↦ c2PerturbedFormAt_invariant hωX.invariant φ0 x u w) (θ0.1 x)) := by
  intro Γ f γ θ0 F0 φ0
  have hOp := mongeAmpere_isAdmissibleConeOperator hn0
  have hform_eq : ∀ x : X, c2PerturbedFormAt E ωX φ0 x = ωX.1 x := fun x ↦ by
    change ωX.1 x + c2IDelDelBarAt E (fun _ ↦ 0) x = ωX.1 x
    rw [c2IDelDelBarAt_const 0 x, add_zero]
  have heig_one : ∀ x : X,
      relEigenvalues hωX hn x (c2PerturbedFormAt E ωX φ0 x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωX.invariant φ0 x u w) = fun _ ↦ 1 := by
    intro x
    have hωX_inv : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
        (ωX.1 x) ![SmoothAlmostComplexStructure.ofComplexManifold E X x u,
          SmoothAlmostComplexStructure.ofComplexManifold E X x w] = (ωX.1 x) ![u, w] :=
      fun u w ↦ by
        simpa only [SmoothBundleForm.eval₂_apply] using
          SmoothTwoForm.invariant_iff.mp hωX.invariant x u w
    refine (relEigenvalues_congr hωX hn x _ hωX_inv (hform_eq x)).trans ?_
    let _ := kahlerRiemannianBundle hωX
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hωX x
    let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hωX x
    let hnT := finrank_complex_tangent hωX hn x
    let hsymm := relEndo_isSymmetric hωX x (ωX.1 x) hωX_inv
    let e := hsymm.eigenvectorBasis hnT
    have hid : ∀ u : TangentSpace 𝓘(ℝ, E) x, relEndo hωX x (ωX.1 x) hωX_inv u = u := fun u ↦
      ext_inner_right ℝ fun v ↦ by
        rw [relEndo_inner_real]
        change _ = hωX.toContMDiffRiemannianMetric.inner x u v
        rw [hωX.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply]
    ext i
    have heig := hsymm.apply_eigenvectorBasis hnT i
    change relEndo hωX x (ωX.1 x) hωX_inv (e i) =
      (relEigenvalues hωX hn x (ωX.1 x) hωX_inv i : ℂ) • e i at heig
    rw [hid (e i)] at heig
    have hsub : ((relEigenvalues hωX hn x (ωX.1 x) hωX_inv i - 1 : ℝ) : ℂ) • e i = 0 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, ← heig, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hv
    · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hc)
    · exact absurd hv (e.orthonormal.ne_zero i)
  have hlam0 : ∀ x : X, relEigenvalues hωX hn x (c2PerturbedFormAt E ωX φ0 x)
      (fun u w ↦ c2PerturbedFormAt_invariant hωX.invariant φ0 x u w) ∈ Γ := by
    intro x
    rw [heig_one x, TauCeti.mem_gardingCone_self_iff]
    intro _; exact zero_lt_one
  have hωX_diag_nn : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      0 ≤ ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] := fun x v ↦ by
    by_cases hv : v = 0
    · subst hv
      have h0 : (ωX.1 x) ![0, SmoothAlmostComplexStructure.ofComplexManifold E X x 0] = 0 :=
        (ωX.1 x).toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
      linarith
    · have hpos := (SmoothTwoForm.tames_iff.mp hωX.tames) x v hv
      rw [SmoothBundleForm.eval₂_apply] at hpos
      exact hpos.le
  refine ⟨hOp, fun _ _ ↦ by simp, fun x v ↦ ?_, fun _ _ ↦ by dsimp only [θ0]; simp,
    by rw [one_pow]; linarith, ?_, ?_, contMDiff_const, contMDiff_const, ?_, hlam0, ?_, ?_⟩
  · have hnn := hωX_diag_nn x v
    change -(1 : ℝ) * ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v] ≤
      ωX.1 x ![v, SmoothAlmostComplexStructure.ofComplexManifold E X x v]
    linarith
  · simp [F0, Measure.real]
  · simp [F0, Real.zero_rpow hp.ne']
  · have hr : Set.range φ0 = {(0 : ℝ)} := by
      ext y; simp [φ0]
    rw [hr, csSup_singleton]
  · intro x
    rw [heig_one x]
    simp [f, F0]
  · intro x
    have hF0_dd : c2IDelDelBarAt E F0 x = 0 := c2IDelDelBarAt_const 0 x
    have hθ0_eq : θ0.1 x = c2PerturbedFormAt E ωX φ0 x := (hform_eq x).symm
    rw [hF0_dd, boxOp_zero, hθ0_eq,
      boxOp_self_eq_one hωX hn hOp x (c2PerturbedFormAt E ωX φ0 x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωX.invariant φ0 x u w) (hlam0 x)]
    ring

/-- **Unconditional concrete intended-domain witness on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$**:
instantiates the joint hypotheses of Theorems 1–3 and Lemma 3 on the Riemann sphere
`OnePoint ℂ` equipped with the Fubini–Study Kähler form `OnePoint.fubiniStudyForm` with zero
unproved local hypotheses. -/
theorem coupledSystem_fubiniStudy_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
    ∃ hωFS : OnePoint.fubiniStudyForm.IsKahler ℂ,
      let Γ := GardingCone 1 1
      let f : (Fin 1 → ℝ) → ℝ := fun lam ↦ (∏ j : Fin 1, lam j) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))
      let γ : ℝ := ((1 : ℕ) : ℝ)⁻¹ ^ (1 : ℕ)
      let F0 : OnePoint ℂ → ℝ := fun _ ↦ 0
      let φ0 : OnePoint ℂ → ℝ := fun _ ↦ 0
      IsAdmissibleConeOperator 1 Γ f γ ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 F0 ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ0 ∧
      sSup (Set.range φ0) = 0 ∧
      (∀ x : OnePoint ℂ, relEigenvalues hωFS (Module.finrank_self ℂ) x
        (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ0 x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ0 x u w) ∈ Γ) ∧
      (∀ x : OnePoint ℂ, f (relEigenvalues hωFS (Module.finrank_self ℂ) x
        (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ0 x)
        (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ0 x u w)) =
          (1 : ℝ) * Real.exp (F0 x)) ∧
      (∀ x : OnePoint ℂ,
        boxOp hωFS (Module.finrank_self ℂ) (mongeAmpere_isAdmissibleConeOperator Nat.zero_lt_one) x
          (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ0 x)
          (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ0 x u w)
          (c2IDelDelBarAt ℂ F0 x) =
          -(1 : ℝ) + boxOp hωFS (Module.finrank_self ℂ)
            (mongeAmpere_isAdmissibleConeOperator Nat.zero_lt_one) x
            (c2PerturbedFormAt ℂ OnePoint.fubiniStudyForm φ0 x)
            (fun u w ↦ c2PerturbedFormAt_invariant hωFS.invariant φ0 x u w)
            (OnePoint.fubiniStudyForm.1 x)) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  let _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  have hωFS := OnePoint.isKahler_fubiniStudyForm
  have hw := coupledSystem_intended_domain_witness hωFS (Module.finrank_self ℂ) Nat.zero_lt_one
    (p := 1) zero_lt_one
  exact ⟨hωFS, hw.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2207_08983
end
