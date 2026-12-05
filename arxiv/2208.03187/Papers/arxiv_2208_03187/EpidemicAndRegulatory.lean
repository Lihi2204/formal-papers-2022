module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hillel Sanhedrai, Shlomo Havlin, "External
   field and critical exponents in controlling dynamics on complex networks", arXiv:2208.03187
   (v1), https://arxiv.org/abs/2208.03187, DOI: https://doi.org/10.1088/1367-2630/acb45a.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03187.EquilibriumExponents
public import Papers.arxiv_2208_03187.TransientExponents

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications: SIS Epidemic and Michaelis–Menten Regulatory Dynamics

This module instantiates `IsContinuousControlSystem` and verifies the steady-state branches,
critical thresholds, all six Table 1 critical exponents ($\beta$, $\delta$, $\gamma$, $\varphi$,
$\phi$, $\theta$), and asymptotic scaling laws for the first two dynamical models in Section 6
of `ArticleExternal.tex`:

1. Susceptible–Infectious–Susceptible (SIS) epidemic dynamics;
2. Michaelis–Menten (MM) gene regulatory dynamics, including the $a$ vs. $h$
   phase-transition trichotomy and the non-divergent susceptibility regime $a = 1/2$ ($\gamma = 0$).

## Main declarations

* `Papers.arxiv_2208_03187.sisM₀`, `sisM₁`, `sisM₂`: SIS dynamic functions
  $M_0(x) = -x$, $M_1(x) = 1 - x$, $M_2(x) = x$.
* `Papers.arxiv_2208_03187.sis_isContinuousControlSystem`, `sis_critical_exponents`,
  `sis_asymptotic_laws`: verification of $\mathcal{S}_c = 1$ and Table 1 exponents
  $(\beta, \delta, \gamma, \varphi, \phi, \theta) = (1, 2, 1, 1, 1, 1/2)$.
* `Papers.arxiv_2208_03187.mmM₀`, `mmM₁`, `mmM₂`: Michaelis–Menten dynamic functions
  $M_0(x) = -x^a$, $M_1(x) = 1$, $M_2(x) = x^h / (1 + x^h)$.
* `Papers.arxiv_2208_03187.mm_isContinuousControlSystem`, `mm_critical_exponents`,
  `mm_half_susceptibility_nondivergent`: verification of $\mathcal{S}_c = 1$, Table 1 exponents
  $(\beta, \delta, \gamma, \varphi, \phi, \theta) = (1/a, 2a, 2 - 1/a, 1/(2a - 1),
  2 - 1/a, 1 - 1/(2a))$, and non-divergence of $\chi$ at $a = 1/2$ ($\gamma = 0$).

## Source correspondence

* `ArticleExternal.tex` (`arXiv:2208.03187v1`), Section 6 ("Applications", ),
  Subsections 6.1 ("Epidemic", ), 6.2 ("Regulatory", ), and Table 1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_03187

open Asymptotics Filter Topology

public section

section SharedDerivativeHelpers

private lemma hasDerivAt_linear_quad (c₀ c₁ c₂ : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c₀ + c₁ * y + c₂ * y ^ 2) (c₁ + 2 * c₂ * x) x := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 x := hasDerivAt_const x c₀
  have h1 : HasDerivAt (fun y : ℝ ↦ c₁ * y) c₁ x := by
    simpa using (hasDerivAt_id x).const_mul c₁
  have h2 : HasDerivAt (fun y : ℝ ↦ c₂ * y ^ 2) (c₂ * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul c₂
  convert (h0.add h1).add h2 using 1
  ring

private lemma hasDerivAt_rpow_const_nhdsGT {α : ℝ} :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x := by
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private lemma isLittleO_mul_rpow_of_tendsto_zero {g : ℝ → ℝ} {p : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    (fun x : ℝ ↦ g x * x ^ p) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ p) := by
  have ho : g =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
    isLittleO_of_tendsto (fun _ h ↦ absurd h one_ne_zero) (by simpa using hg)
  simpa using ho.mul_isBigO (isBigO_refl (fun x : ℝ ↦ x ^ p) (𝓝[>] 0))

end SharedDerivativeHelpers

section SISEpidemicModel

/-- Self-dynamics function $M_0(x) = -x$ for the normalized SIS epidemic model. -/
noncomputable def sisM₀ (x : ℝ) : ℝ := -x

/-- Target-susceptibility factor $M_1(x) = 1 - x$ for the SIS epidemic model. -/
noncomputable def sisM₁ (x : ℝ) : ℝ := 1 - x

/-- Infectious-neighbor factor $M_2(x) = x$ for the SIS epidemic model. -/
noncomputable def sisM₂ (x : ℝ) : ℝ := x

lemma sisM₀_def (x : ℝ) : sisM₀ x = -x := by unfold sisM₀; rfl

lemma sisM₁_def (x : ℝ) : sisM₁ x = 1 - x := by unfold sisM₁; rfl

lemma sisM₂_def (x : ℝ) : sisM₂ x = x := by unfold sisM₂; rfl

/-- On a finite graph $G$, the normalized SIS ODE right-hand side
$-x_i + \omega \sum_j A_{ij} (1 - x_i) x_j$ coincides with
`barzelBarabasiRhs G sisM₀ sisM₁ sisM₂`. -/
theorem sis_barzelBarabasi_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : ℝ) (x : V → ℝ) (i : V) :
    barzelBarabasiRhs G sisM₀ sisM₁ sisM₂ ω x i =
      -x i + ω * ∑ j ∈ G.neighborFinset i, (1 - x i) * x j := by
  simp [barzelBarabasiRhs_def, sisM₀_def, sisM₁_def, sisM₂_def]

/-- Exact active steady-state branch $\bar{\mathbf{x}}(\mathcal{S}) = 1 - 1 / \mathcal{S}$ for the
unforced SIS epidemic model. -/
theorem sis_freeSteadyState_branch {S : ℝ} (hS : 1 < S) :
    0 < 1 - 1 / S ∧ freeSteadyStateConnectivity sisM₀ sisM₁ sisM₂ (1 - 1 / S) = S := by
  have hS0 : 0 < S := lt_trans zero_lt_one hS
  have hx_pos : 0 < 1 - 1 / S := sub_pos.mpr ((div_lt_one hS0).mpr hS)
  refine ⟨hx_pos, ?_⟩
  rw [freeSteadyStateConnectivity_def, sisM₀_def, sisM₁_def, sisM₂_def]
  have hx_ne : 1 - 1 / S ≠ 0 := hx_pos.ne'
  have h1x : 1 - (1 - 1 / S) = 1 / S := by ring
  rw [h1x]
  field_simp [hS0.ne', hx_ne]

private lemma sis_hahn_expansions :
    HasHahnLeadingTerms sisM₀ (-1) 1 0 3 ∧
      HasHahnLeadingTerms (fun x ↦ sisM₁ x * sisM₂ x) 1 1 (-1) 2 ∧
      HasHahnLeadingTerms sisM₁ 1 0 (-1) 1 ∧
      HasDerivHahnLeadingTerms sisM₀ (-1) 1 0 3 ∧
      HasDerivHahnLeadingTerms (fun x ↦ sisM₁ x * sisM₂ x) 1 1 (-1) 2 ∧
      HasDerivHahnLeadingTerms sisM₁ 1 0 (-1) 1 := by
  have hM₀ : HasHahnLeadingTerms sisM₀ (-1) 1 0 3 := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨zero_le_one, by norm_num, by norm_num, ?_⟩
    have hzero : (fun x ↦ sisM₀ x - (-1 * x ^ (1 : ℝ) + 0 * x ^ (3 : ℝ))) =ᶠ[𝓝[>] 0]
        (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [sisM₀_def, Real.rpow_one]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hQ : HasHahnLeadingTerms (fun x ↦ sisM₁ x * sisM₂ x) 1 1 (-1) 2 := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨zero_le_one, one_lt_two, one_ne_zero, ?_⟩
    have hzero :
        (fun x ↦ sisM₁ x * sisM₂ x - (1 * x ^ (1 : ℝ) + -1 * x ^ (2 : ℝ))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [sisM₁_def, sisM₂_def, Real.rpow_one, Real.rpow_two]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hM₁ : HasHahnLeadingTerms sisM₁ 1 0 (-1) 1 := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨le_rfl, zero_lt_one, one_ne_zero, ?_⟩
    have hzero :
        (fun x ↦ sisM₁ x - (1 * x ^ (0 : ℝ) + -1 * x ^ (1 : ℝ))) =ᶠ[𝓝[>] 0] (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [sisM₁_def, Real.rpow_zero, Real.rpow_one]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hdM₀ : HasDerivHahnLeadingTerms sisM₀ (-1) 1 0 3 := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ x : ℝ, HasDerivAt sisM₀ (-1) x := by
      intro x
      have h := hasDerivAt_linear_quad 0 (-1) 0 x
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by ring)
      rw [sisM₀_def]
      ring
    refine ⟨Eventually.of_forall fun x ↦ by rw [(hd x).deriv]; exact hd x, ?_⟩
    have hzero :
        (fun x ↦
          deriv sisM₀ x - (-1 * 1 * x ^ ((1 : ℝ) - 1) + 0 * 3 * x ^ ((3 : ℝ) - 1))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [(hd x).deriv, sub_self, Real.rpow_zero]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hdQ : HasDerivHahnLeadingTerms (fun x ↦ sisM₁ x * sisM₂ x) 1 1 (-1) 2 := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ sisM₁ y * sisM₂ y) (1 - 2 * x) x := by
      intro x
      have h := hasDerivAt_linear_quad 0 1 (-1) x
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by ring)
      rw [sisM₁_def, sisM₂_def]
      ring
    refine ⟨Eventually.of_forall fun x ↦ by rw [(hd x).deriv]; exact hd x, ?_⟩
    have hzero :
        (fun x ↦
          deriv (fun y ↦ sisM₁ y * sisM₂ y) x -
            (1 * 1 * x ^ ((1 : ℝ) - 1) + -1 * 2 * x ^ ((2 : ℝ) - 1))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [(hd x).deriv, sub_self, Real.rpow_zero, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hdM₁ : HasDerivHahnLeadingTerms sisM₁ 1 0 (-1) 1 := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ x : ℝ, HasDerivAt sisM₁ (-1) x := by
      intro x
      have h := hasDerivAt_linear_quad 1 (-1) 0 x
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by ring)
      rw [sisM₁_def]
      ring
    refine ⟨Eventually.of_forall fun x ↦ by rw [(hd x).deriv]; exact hd x, ?_⟩
    have hzero :
        (fun x ↦
          deriv sisM₁ x - (1 * 0 * x ^ ((0 : ℝ) - 1) + -1 * 1 * x ^ ((1 : ℝ) - 1))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [(hd x).deriv, sub_self, Real.rpow_zero]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  exact ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁⟩

/-- The normalized SIS epidemic model (`ArticleExternal.tex` §6.1, Eq. ) satisfies
`IsContinuousControlSystem` for every positive forcing level $\Delta > 0$, with leading
exponents $(\Gamma_0, \Pi_0, \Lambda_0) = (1, 1, 0)$ and $m = \min(\Gamma_1, \Pi_1) = 2$. -/
theorem sis_isContinuousControlSystem {Δ : ℝ} (hΔ : 0 < Δ) :
    IsContinuousControlSystem sisM₀ sisM₁ sisM₂ Δ (-1) 1 0 3 1 (-1) 2 1 0 (-1) 1 := by
  obtain ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁⟩ := sis_hahn_expansions
  have hcomb : 0 < combinedLeadCoeff ((0 : ℝ) / -1) 3 (-(-1 : ℝ) / 1) 2 := by
    rw [combinedLeadCoeff_of_gt (by norm_num : (2 : ℝ) < 3)]
    norm_num
  rw [isContinuousControlSystem_def]
  refine ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁, zero_lt_one, by norm_num, one_pos, ?_, hcomb⟩
  rw [sisM₂_def]
  linarith

/-- Critical threshold and all six Table 1 exponents for the SIS epidemic model
(`ArticleExternal.tex` §6.1 & Table 1): $\mathcal{S}_c = 1$, $\beta = 1$, $\delta = 2$,
$\gamma = 1$, $\varphi = 1$, $\phi = 1$, and $\theta = 1 / 2$. -/
theorem sis_critical_exponents :
    criticalConnectivity (-1) 1 = 1 ∧
      secondOrderExponent 3 2 = 2 ∧
      betaExp 1 3 2 = 1 ∧
      deltaExp 3 2 0 = 2 ∧
      gammaExp 1 3 2 0 = 1 ∧
      varphiExp 3 2 = 1 ∧
      phiExp 1 3 2 = 1 ∧
      thetaExp 3 2 0 = 1 / 2 := by
  rw [criticalConnectivity_def, betaExp_def, deltaExp_def, gammaExp_def,
    varphiExp_def, phiExp_def, thetaExp_def, secondOrderExponent_def]
  norm_num

/-- Order-parameter branch scaling $\bar{\mathbf{x}}(\mathcal{S}) \sim (\mathcal{S} - 1)^1$
and threshold limit $\mathcal{S}_0(\bar{\mathbf{x}}) \to 1$ for the SIS epidemic model. -/
theorem sis_branch_asymptotics {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (freeSteadyStateConnectivity sisM₀ sisM₁ sisM₂) (𝓝[>] 0) (𝓝 1) ∧
      ((fun S ↦ (1 : ℝ) - 1 / S) ~[𝓝[>] 1] fun S ↦ (S - 1) ^ (1 : ℝ)) := by
  have hsys := sis_isContinuousControlSystem hΔ
  rcases (isContinuousControlSystem_def ..).mp hsys with ⟨hM₀, hQ, _⟩
  have hSc : criticalConnectivity (-1) 1 = 1 := by rw [criticalConnectivity_def]; norm_num
  refine ⟨?_, ?_⟩
  · simpa [hSc] using free_critical_threshold hM₀ hQ
  · have hx_lim : Tendsto (fun S : ℝ ↦ 1 - 1 / S) (𝓝[>] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hdiv : Tendsto (fun S : ℝ ↦ (1 : ℝ) - 1 / S) (𝓝 1) (𝓝 (1 - 1 / 1)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div tendsto_id one_ne_zero)
        simpa using hdiv.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with S (hS : 1 < S)
        exact (sis_freeSteadyState_branch hS).1
    have hx_lim' : Tendsto (fun S : ℝ ↦ 1 - 1 / S) (𝓝[>] criticalConnectivity (-1) 1) (𝓝[>] 0) := by
      rwa [hSc]
    have hx_eq : ∀ᶠ S in 𝓝[>] criticalConnectivity (-1) 1,
        freeSteadyStateConnectivity sisM₀ sisM₁ sisM₂ (1 - 1 / S) = S := by
      rw [hSc]
      filter_upwards [self_mem_nhdsWithin] with S (hS : 1 < S)
      exact (sis_freeSteadyState_branch hS).2
    have hcurve := free_order_param_curve_asymptotic hsys hx_lim' hx_eq
    have hcomb : combinedLeadCoeff 0 3 1 2 = 1 :=
      combinedLeadCoeff_of_gt (by norm_num : (2 : ℝ) < 3)
    have hbeta : betaExp 1 3 2 = 1 := sis_critical_exponents.2.2.1
    simpa [hSc, hcomb, hbeta] using hcurve

end SISEpidemicModel

section MichaelisMentenRegulatoryModel

/-- Self-dynamics function $M_0(x) = -x^a$ for the normalized Michaelis–Menten gene regulatory
model. -/
noncomputable def mmM₀ (a x : ℝ) : ℝ := -(x ^ a)

/-- Target factor $M_1(x) = 1$ for the Michaelis–Menten gene regulatory model. -/
noncomputable def mmM₁ (_x : ℝ) : ℝ := 1

/-- Hill activation factor $M_2(x) = x^h / (1 + x^h)$ for the Michaelis–Menten gene regulatory
model. -/
noncomputable def mmM₂ (h x : ℝ) : ℝ := x ^ h / (1 + x ^ h)

lemma mmM₀_def (a x : ℝ) : mmM₀ a x = -(x ^ a) := by unfold mmM₀; rfl

lemma mmM₁_def (x : ℝ) : mmM₁ x = 1 := by unfold mmM₁; rfl

lemma mmM₂_def (h x : ℝ) : mmM₂ h x = x ^ h / (1 + x ^ h) := by unfold mmM₂; rfl

/-- On a finite graph $G$, the normalized Michaelis–Menten ODE right-hand side
$-x_i^a + \omega \sum_j A_{ij} \frac{x_j^h}{1 + x_j^h}$ coincides with
`barzelBarabasiRhs G (mmM₀ a) mmM₁ (mmM₂ h)`. -/
theorem mm_barzelBarabasi_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a h ω : ℝ) (x : V → ℝ) (i : V) :
    barzelBarabasiRhs G (mmM₀ a) mmM₁ (mmM₂ h) ω x i =
      -(x i ^ a) + ω * ∑ j ∈ G.neighborFinset i, x j ^ h / (1 + x j ^ h) := by
  simp [barzelBarabasiRhs_def, mmM₀_def, mmM₁_def, mmM₂_def]

/-- Exact active steady-state branch $\bar{\mathbf{x}}(\mathcal{S}) = (\mathcal{S} - 1)^{1/a}$
for the unforced balanced ($h = a$) Michaelis–Menten regulatory model. -/
theorem mm_freeSteadyState_branch {a S : ℝ} (ha : 0 < a) (hS : 1 < S) :
    0 < (S - 1) ^ (1 / a) ∧
      freeSteadyStateConnectivity (mmM₀ a) mmM₁ (mmM₂ a) ((S - 1) ^ (1 / a)) = S := by
  have hS1 : 0 < S - 1 := sub_pos.mpr hS
  have hx_pos : 0 < (S - 1) ^ (1 / a) := Real.rpow_pos_of_pos hS1 (1 / a)
  refine ⟨hx_pos, ?_⟩
  rw [freeSteadyStateConnectivity_def, mmM₀_def, mmM₁_def, mmM₂_def]
  have hpow : ((S - 1) ^ (1 / a)) ^ a = S - 1 := by
    rw [← Real.rpow_mul hS1.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  rw [hpow, one_mul]
  have hden : 1 + (S - 1) ≠ 0 := by linarith
  field_simp [hS1.ne', hden]
  ring

private lemma mm_hahn_expansions {a : ℝ} (ha : 0 < a) :
    HasHahnLeadingTerms (mmM₀ a) (-1) a 0 (3 * a) ∧
      HasHahnLeadingTerms (fun x ↦ mmM₁ x * mmM₂ a x) 1 a (-1) (2 * a) ∧
      HasHahnLeadingTerms mmM₁ 1 0 0 a ∧
      HasDerivHahnLeadingTerms (mmM₀ a) (-1) a 0 (3 * a) ∧
      HasDerivHahnLeadingTerms (fun x ↦ mmM₁ x * mmM₂ a x) 1 a (-1) (2 * a) ∧
      HasDerivHahnLeadingTerms mmM₁ 1 0 0 a := by
  have ha3 : a < 3 * a := by linarith
  have ha2 : a < 2 * a := by linarith
  have hpow0 : Tendsto (fun x : ℝ ↦ x ^ a) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ a) 0 :=
      Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
    simpa [Real.zero_rpow ha.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hM₀ : HasHahnLeadingTerms (mmM₀ a) (-1) a 0 (3 * a) := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨ha.le, ha3, by norm_num, ?_⟩
    have hzero :
        (fun x ↦ mmM₀ a x - (-1 * x ^ a + 0 * x ^ (3 * a))) =ᶠ[𝓝[>] 0] (fun _ ↦ 0) := by
      filter_upwards with x
      rw [mmM₀_def]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hQ : HasHahnLeadingTerms (fun x ↦ mmM₁ x * mmM₂ a x) 1 a (-1) (2 * a) := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨ha.le, ha2, one_ne_zero, ?_⟩
    have hrem :
        (fun x : ℝ ↦ mmM₁ x * mmM₂ a x - (1 * x ^ a + -1 * x ^ (2 * a))) =ᶠ[𝓝[>] 0]
          fun x ↦ (x ^ a / (1 + x ^ a)) * x ^ (2 * a) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [mmM₁_def, mmM₂_def]
      have h2a : x ^ (2 * a) = x ^ a * x ^ a := by
        rw [← Real.rpow_add hx, show a + a = 2 * a by ring]
      have hden : 1 + x ^ a ≠ 0 := by positivity
      rw [h2a]
      field_simp [hden]
      ring
    have hlim : Tendsto (fun x : ℝ ↦ x ^ a / (1 + x ^ a)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ ↦ x ^ a / (1 + x ^ a)) (𝓝[>] 0) (𝓝 (0 / (1 + 0))) :=
        hpow0.div (tendsto_const_nhds.add hpow0) (by norm_num)
      simpa only [zero_add, zero_div] using hdiv
    exact hrem.trans_isLittleO (isLittleO_mul_rpow_of_tendsto_zero hlim)
  have hM₁ : HasHahnLeadingTerms mmM₁ 1 0 0 a := by
    rw [hasHahnLeadingTerms_def]
    refine ⟨le_rfl, ha, one_ne_zero, ?_⟩
    have hzero :
        (fun x ↦ mmM₁ x - (1 * x ^ (0 : ℝ) + 0 * x ^ a)) =ᶠ[𝓝[>] 0] (fun _ ↦ 0) := by
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [mmM₁_def, Real.rpow_zero]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hdM₀ : HasDerivHahnLeadingTerms (mmM₀ a) (-1) a 0 (3 * a) := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt (mmM₀ a) (-1 * (a * x ^ (a - 1))) x := by
      filter_upwards [hasDerivAt_rpow_const_nhdsGT (α := a)] with x hx
      refine hx.const_mul (-1) |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      rw [mmM₀_def]
      ring
    refine ⟨?_, ?_⟩
    · filter_upwards [hd] with x hx
      rw [hx.deriv]
      exact hx
    · have hzero :
          (fun x ↦ deriv (mmM₀ a) x -
            (-1 * a * x ^ (a - 1) + 0 * (3 * a) * x ^ (3 * a - 1))) =ᶠ[𝓝[>] 0]
            (fun _ ↦ 0) := by
        filter_upwards [hd] with x hx
        rw [hx.deriv]
        ring
      exact hzero.trans_isLittleO (isLittleO_zero _ _)
  have hdQ : HasDerivHahnLeadingTerms (fun x ↦ mmM₁ x * mmM₂ a x) 1 a (-1) (2 * a) := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd :
        ∀ᶠ x in 𝓝[>] (0 : ℝ),
          HasDerivAt (fun y ↦ mmM₁ y * mmM₂ a y)
            ((a * x ^ (a - 1)) / (1 + x ^ a) ^ 2) x := by
      filter_upwards [self_mem_nhdsWithin, hasDerivAt_rpow_const_nhdsGT (α := a)] with
        x (hx : 0 < x) hxa
      have hden : 1 + x ^ a ≠ 0 := by positivity
      have hq := hxa.div ((hasDerivAt_const x 1).add hxa) hden
      refine hq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
      · simp [mmM₁_def, mmM₂_def]
      · dsimp only [Pi.add_apply]
        field_simp [hden]
        ring
    refine ⟨?_, ?_⟩
    · filter_upwards [hd] with x hx
      rw [hx.deriv]
      exact hx
    · have hrem :
          (fun x ↦
            deriv (fun y ↦ mmM₁ y * mmM₂ a y) x -
              (1 * a * x ^ (a - 1) + -1 * (2 * a) * x ^ (2 * a - 1))) =ᶠ[𝓝[>] 0]
            fun x ↦
              ((a * x ^ a * (3 + 2 * x ^ a)) / (1 + x ^ a) ^ 2) * x ^ (2 * a - 1) := by
        filter_upwards [self_mem_nhdsWithin, hd] with x (hx : 0 < x) hxderiv
        rw [hxderiv.deriv]
        have hden : 1 + x ^ a ≠ 0 := by positivity
        have hsq : (x ^ a) ^ 2 = x ^ (2 * a) := by
          rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx.le]; congr 1; ring
        have hp1 : x ^ a * x ^ (2 * a - 1) = x ^ (3 * a - 1) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        have hp2 : x ^ (2 * a) * x ^ (2 * a - 1) = x ^ (4 * a - 1) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        have hp3 : x ^ a * x ^ (3 * a - 1) = x ^ (4 * a - 1) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        have hpa1 : x ^ (a - 1) * x ^ a = x ^ (2 * a - 1) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        have hpa2 : x ^ (a - 1) * x ^ (2 * a) = x ^ (3 * a - 1) := by
          rw [← Real.rpow_add hx]; congr 1; ring
        have hgoal :
            x ^ (a - 1) - (1 + x ^ a) ^ 2 * (x ^ (a - 1) + -(2 * x ^ (a * 2 - 1))) =
              x ^ a * x ^ (a * 2 - 1) * (3 + x ^ a * 2) := by
          have ha21 : a * 2 - 1 = 2 * a - 1 := by ring
          rw [ha21]
          have h1 :
              x ^ (a - 1) - (1 + x ^ a) ^ 2 * (x ^ (a - 1) + -(2 * x ^ (2 * a - 1))) =
                4 * (x ^ a * x ^ (2 * a - 1)) + 2 * ((x ^ a) ^ 2 * x ^ (2 * a - 1)) -
                  2 * (x ^ (a - 1) * x ^ a) - x ^ (a - 1) * (x ^ a) ^ 2 +
                  2 * x ^ (2 * a - 1) := by ring
          have h2 :
              x ^ a * x ^ (2 * a - 1) * (3 + x ^ a * 2) =
                3 * (x ^ a * x ^ (2 * a - 1)) + 2 * ((x ^ a) ^ 2 * x ^ (2 * a - 1)) := by ring
          rw [h1, h2, hsq, hp1, hp2, hpa1, hpa2]
          ring
        field_simp [hden]
        exact hgoal
      have hlim :
          Tendsto (fun x : ℝ ↦ (a * x ^ a * (3 + 2 * x ^ a)) / (1 + x ^ a) ^ 2)
            (𝓝[>] 0) (𝓝 0) := by
        have hnum : Tendsto (fun x : ℝ ↦ a * x ^ a * (3 + 2 * x ^ a)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hpow0).mul
            (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow0))
        have hden : Tendsto (fun x : ℝ ↦ (1 + x ^ a) ^ 2) (𝓝[>] 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hpow0).pow 2
        have hdiv : Tendsto (fun x : ℝ ↦ (a * x ^ a * (3 + 2 * x ^ a)) / (1 + x ^ a) ^ 2)
            (𝓝[>] 0) (𝓝 (0 / 1)) := hnum.div hden one_ne_zero
        simpa only [zero_div] using hdiv
      exact hrem.trans_isLittleO (isLittleO_mul_rpow_of_tendsto_zero hlim)
  have hdM₁ : HasDerivHahnLeadingTerms mmM₁ 1 0 0 a := by
    rw [hasDerivHahnLeadingTerms_def]
    have hd : ∀ x : ℝ, HasDerivAt mmM₁ 0 x := by
      intro x
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (mmM₁_def y).symm)
    refine ⟨Eventually.of_forall fun x ↦ by rw [(hd x).deriv]; exact hd x, ?_⟩
    have hzero :
        (fun x ↦ deriv mmM₁ x - (1 * 0 * x ^ ((0 : ℝ) - 1) + 0 * a * x ^ (a - 1))) =ᶠ[𝓝[>] 0]
          (fun _ ↦ 0) := by
      filter_upwards with x
      rw [(hd x).deriv]
      ring
    exact hzero.trans_isLittleO (isLittleO_zero _ _)
  exact ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁⟩

/-- The normalized Michaelis–Menten regulatory model (`ArticleExternal.tex` §6.2, Eq. )
with $h = a > 0$ satisfies `IsContinuousControlSystem` for every positive forcing level
$\Delta > 0$, with $(\Gamma_0, \Pi_0, \Lambda_0) = (a, a, 0)$ and $m = 2a$. -/
theorem mm_isContinuousControlSystem {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) :
    IsContinuousControlSystem (mmM₀ a) mmM₁ (mmM₂ a) Δ (-1) a 0 (3 * a) 1 (-1) (2 * a) 1 0 0 a := by
  obtain ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁⟩ := mm_hahn_expansions ha
  have hcomb : 0 < combinedLeadCoeff ((0 : ℝ) / -1) (3 * a) (-(-1 : ℝ) / 1) (2 * a) := by
    have hlt : 2 * a < 3 * a := by linarith
    rw [combinedLeadCoeff_of_gt hlt]
    norm_num
  rw [isContinuousControlSystem_def]
  refine ⟨hM₀, hQ, hM₁, hdM₀, hdQ, hdM₁, ha, by norm_num, one_pos, ?_, hcomb⟩
  rw [mmM₂_def]
  have hnum : 0 < Δ ^ a := Real.rpow_pos_of_pos hΔ a
  have hden : 0 < 1 + Δ ^ a := by positivity
  simpa using div_pos hnum hden

/-- Critical threshold and all six Table 1 exponents for the Michaelis–Menten regulatory model
(`ArticleExternal.tex` §6.2 & Table 1, $a > 0$, $2a \neq 1$): $\mathcal{S}_c = 1$,
$\beta = 1/a$, $\delta = 2a$, $\gamma = 2 - 1/a$, $\varphi = 1/(2a - 1)$, $\phi = 2 - 1/a$,
and $\theta = 1 - 1/(2a)$. -/
theorem mm_critical_exponents {a : ℝ} (ha : 0 < a) (ha_half : 2 * a - 1 ≠ 0) :
    criticalConnectivity (-1) 1 = 1 ∧
      secondOrderExponent (3 * a) (2 * a) = 2 * a ∧
      betaExp a (3 * a) (2 * a) = 1 / a ∧
      deltaExp (3 * a) (2 * a) 0 = 2 * a ∧
      gammaExp a (3 * a) (2 * a) 0 = 2 - 1 / a ∧
      varphiExp (3 * a) (2 * a) = 1 / (2 * a - 1) ∧
      phiExp a (3 * a) (2 * a) = 2 - 1 / a ∧
      thetaExp (3 * a) (2 * a) 0 = 1 - 1 / (2 * a) := by
  rw [criticalConnectivity_def, betaExp_def, deltaExp_def, gammaExp_def,
    varphiExp_def, phiExp_def, thetaExp_def, secondOrderExponent_def]
  have hmin : min (3 * a) (2 * a) = 2 * a := min_eq_right (by linarith)
  rw [hmin]
  have h2a_a : 2 * a - a = a := by ring
  have h2a_0 : 2 * a - 0 = 2 * a := by ring
  rw [h2a_a, h2a_0]
  have ha_ne : a ≠ 0 := ha.ne'
  have h2a_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha_ne
  refine ⟨by norm_num, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · field_simp [ha_ne]
  · field_simp [ha_ne]
  · field_simp [h2a_ne]

/-- Non-divergence of susceptibility at $a = 1/2$ (`ArticleExternal.tex` §6.2): for $a = 1/2$,
$\gamma = 0$ and the susceptibility $\chi$ converges to the finite nonzero constant
$2 \Delta^{1/2} / (1 + \Delta^{1/2})$ as $\bar{\mathbf{x}} \to 0^+$. -/
theorem mm_half_susceptibility_nondivergent {Δ : ℝ} (hΔ : 0 < Δ) :
    gammaExp (1 / 2) (3 * (1 / 2)) (2 * (1 / 2)) 0 = 0 ∧
      Tendsto
        (fun x ↦ susceptibilityFormula (mmM₀ (1 / 2)) mmM₁ (mmM₂ (1 / 2))
          (freeSteadyStateConnectivity (mmM₀ (1 / 2)) mmM₁ (mmM₂ (1 / 2)) x) Δ x)
        (𝓝[>] 0)
        (𝓝 (2 * mmM₂ (1 / 2) Δ)) := by
  have hsys := mm_isContinuousControlSystem (a := (1 : ℝ) / 2) (by norm_num) hΔ
  have hgam : gammaExp (1 / 2) (3 * (1 / 2)) (2 * (1 / 2)) 0 = 0 := by
    rw [gammaExp_def, secondOrderExponent_def]
    norm_num
  refine ⟨hgam, ?_⟩
  have hasymp := susceptibility_asymptotic hsys
  have hm : secondOrderExponent (3 * ((1 : ℝ) / 2)) (2 * ((1 : ℝ) / 2)) = 1 := by
    rw [secondOrderExponent_def]; norm_num
  have hcomb : combinedLeadCoeff ((0 : ℝ) / -1) (3 * ((1 : ℝ) / 2))
      (-(-1 : ℝ) / 1) (2 * ((1 : ℝ) / 2)) = 1 := by
    rw [combinedLeadCoeff_of_gt (by norm_num : 2 * ((1 : ℝ) / 2) < 3 * ((1 : ℝ) / 2))]
    norm_num
  have heq :
      (fun x ↦ susceptibilityFormula (mmM₀ (1 / 2)) mmM₁ (mmM₂ (1 / 2))
        (freeSteadyStateConnectivity (mmM₀ (1 / 2)) mmM₁ (mmM₂ (1 / 2)) x) Δ x) ~[𝓝[>] 0]
        fun _ ↦ 2 * mmM₂ (1 / 2) Δ := by
    refine hasymp.congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [hm, hcomb]
    norm_num
    ring
  have hne : 2 * mmM₂ (1 / 2) Δ ≠ 0 := by
    rw [mmM₂_def]
    positivity
  exact (isEquivalent_const_iff_tendsto hne).mp heq

end MichaelisMentenRegulatoryModel

end

end Papers.arxiv_2208_03187
