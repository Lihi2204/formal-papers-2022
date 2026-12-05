module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.Assumptions

import TauCeti.Probability.Kernel.Composition.Power

/-!
# Cross-Level Closeness-Ball Repair and `n = 0` All-Pairs Degeneracy (`arXiv:2206.07202`)

Formalizes the cross-level closeness ball `crossLevelBall` and repaired assumption
`AssumptionA5Cross` resolving Discrepancy 2 in Ruzayqat, Chada, and Jasra, *Unbiased
Estimation Using Underdamped Langevin Dynamics* (`arXiv:2206.07202`,
`ub_under_damped_06_10.tex`), proves the repaired Appendix A Lemma
(`appendix_lemma_of_assumptionA5Cross`, `appendix_lemma_of_diracInit_cross`) and its compatibility
with literal `AssumptionA5` (`appendix_lemma_cross_of_assumptionA5`), and proves that literal
all-pairs `AssumptionA5` (`fourTupleBall`) together with `(A1)`, `(A3)`, `(A4)` and Algorithm 1
lagged deterministic initialization forces $\pi(\varphi) = \varphi(u_1)$, making literal
`AssumptionA5` impossible for the harmonic-oscillator kinetic Boltzmann–Gibbs target
`underdampedGibbsMeasure hmcHarmonicPotential 1 (Real.sqrt 2)`. All proofs use only standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2206_07202.crossLevelBall`,
  `Papers.arxiv_2206_07202.fourTupleBall_subset_crossLevelBall`,
  `Papers.arxiv_2206_07202.measurableSet_crossLevelBall`:
  cross-level closeness set $\mathsf{B}_{\mathrm{cross}}(C, \delta, \tilde{\mathsf{d}})$ and its
  inclusion/measurability properties.
* `Papers.arxiv_2206_07202.AssumptionA5Cross`,
  `Papers.arxiv_2206_07202.measurable_uncurry_of_assumptionA3_A5Cross`:
  repaired hypothesis replacing all-pairs `fourTupleBall` by `crossLevelBall`.
* `Papers.arxiv_2206_07202.appendix_lemma_of_assumptionA5Cross`,
  `Papers.arxiv_2206_07202.appendix_lemma_of_diracInit_cross`,
  `Papers.arxiv_2206_07202.appendix_lemma_cross_of_assumptionA5`:
  cumulative `crossLevelBall` complement bounds and cross-level $(2 + \varepsilon)$-moment bounds.
* `Papers.arxiv_2206_07202.diracInit_assumptionA5_forces_pointEval`,
  `Papers.arxiv_2206_07202.diracInit_assumptionA5_impossible_harmonic_gibbs`:
  proof that literal all-pairs `AssumptionA5` forces $\pi = \delta_{u_1}$ under lagged
  deterministic initialization, refuting it on the harmonic-oscillator Gibbs target.

## Source correspondence

* `ub_under_damped_06_10.tex:525, 587` (`\label{ass:5}`, `fourTupleBall` vs `crossLevelBall`):
  Sections 1–2.
* `ub_under_damped_06_10.tex:875-907` (Appendix A Lemma): Section 1.

## Formalization notes

* Discrepancy 2 (`ub_under_damped_06_10.tex:525, 587`): literal `(A5)` requires all pairs in
  $\mathsf{B}(C, \Delta_l^{\beta_2}, \tilde{\mathsf{d}})$, including $(U_{n,l}, \tilde{U}_{n,l})$
  at $n = 0$ where $U_{0,l} \sim K_l(\tilde{U}_{0,l}, \cdot)$ is a unit-time step away from
  $\tilde{U}_{0,l}$. Replacing `fourTupleBall` with `crossLevelBall` removes this degeneracy while
  preserving all cross-level $(2 + \varepsilon)$-moment estimates; note also that literal
  `AssumptionA5` does not convert syntactically to `AssumptionA5Cross` at $n \ge 1$ because
  $\omega_{n-1} \in \mathsf{B}_{\mathrm{cross}}$ is weaker than $\omega_{n-1} \in \mathsf{B}$, yet
  literal `AssumptionA5` still implies the Appendix A Lemma conclusion via
  `appendix_lemma_cross_of_assumptionA5`.
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Cross-Level Closeness Ball and Repaired Appendix A Lemma -/

section CrossLevelRepair

/-- Cross-level closeness set
$\mathsf{B}_{\mathrm{cross}}(C, \delta, \tilde{\mathsf{d}}) = \{((u_l, \tilde{u}_l),
(u_{l-1}, \tilde{u}_{l-1})) \in \mathsf{U}^4 : \tilde{\mathsf{d}}(u_l, u_{l-1}) \le C\delta
\wedge \tilde{\mathsf{d}}(\tilde{u}_l, \tilde{u}_{l-1}) \le C\delta\}$. -/
def crossLevelBall {U : Type*} (C δ : ℝ) (d : U → U → ℝ) : Set ((U × U) × (U × U)) :=
  {z | d z.1.1 z.2.1 ≤ C * δ ∧ d z.1.2 z.2.2 ≤ C * δ}

lemma crossLevelBall_def {U : Type*} (C δ : ℝ) (d : U → U → ℝ) :
    crossLevelBall C δ d = {z | d z.1.1 z.2.1 ≤ C * δ ∧ d z.1.2 z.2.2 ≤ C * δ} := by rfl

@[simp] lemma mem_crossLevelBall_iff {U : Type*} {C δ : ℝ} {d : U → U → ℝ}
    {z : (U × U) × (U × U)} :
    z ∈ crossLevelBall C δ d ↔ d z.1.1 z.2.1 ≤ C * δ ∧ d z.1.2 z.2.2 ≤ C * δ := by rfl

/-- The all-pairs `fourTupleBall` is contained in `crossLevelBall`. -/
theorem fourTupleBall_subset_crossLevelBall {U : Type*} (C δ : ℝ) (d : U → U → ℝ) :
    fourTupleBall C δ d ⊆ crossLevelBall C δ d :=
  fun _ hz ↦ mem_crossLevelBall_iff.mpr
    ⟨d_primary_le_of_mem_fourTupleBall hz, d_lagged_le_of_mem_fourTupleBall hz⟩

/-- Measurability of `crossLevelBall` whenever $\tilde{\mathsf{d}}$ is jointly measurable. -/
theorem measurableSet_crossLevelBall {U : Type*} [MeasurableSpace U] (C δ : ℝ)
    {d : U → U → ℝ} (hd : Measurable (Function.uncurry d)) :
    MeasurableSet (crossLevelBall C δ d) :=
  (measurableSet_le (hd.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))) measurable_const).inter
    (measurableSet_le (hd.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))) measurable_const)

/-- Repaired cross-level closeness-ball escape and polynomial metric growth hypothesis replacing
`fourTupleBall` in `AssumptionA5` by `crossLevelBall`. -/
structure AssumptionA5Cross {U : Type*} [MeasurableSpace U] (lStar : ℕ)
    (PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))) (dtilde : U → U → ℝ)
    (V : U → ℝ) (β₂ ε : ℝ) : Prop where
  /-- Positive excess moment exponent $\varepsilon > 0$. -/
  ε_pos : 0 < ε
  /-- Positive closeness-ball scaling exponent $\beta_2 > 0$. -/
  β₂_pos : 0 < β₂
  /-- Initial and one-step exit probability bounds from
  $\mathsf{B}_{\mathrm{cross}}(C, \Delta_l^{\beta_2}, \tilde{\mathsf{d}})$ bounded by
  $C \Delta_l^{\beta_2 (2 + \varepsilon)}$ for all $l \ge l_* + 1$ and $n \ge 1$. -/
  ball_escapes : ∃ C : ℝ, 0 < C ∧
    (∀ l : ℕ, lStar + 1 ≤ l →
      (PLevel l).real {ω | ω 0 ∉ crossLevelBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * dyadicStep l ^ (β₂ * (2 + ε))) ∧
    (∀ (l n : ℕ), lStar + 1 ≤ l → 1 ≤ n →
      (PLevel l).real {ω | ω n ∉ crossLevelBall C (dyadicStep l ^ β₂) dtilde ∧
        ω (n - 1) ∈ crossLevelBall C (dyadicStep l ^ β₂) dtilde} ≤
          C * dyadicStep l ^ (β₂ * (2 + ε)))
  /-- Polynomial growth $\tilde{\mathsf{d}}^{4(2 + \varepsilon)} \in
  \mathcal{L}_{\mathscr{V} \otimes \mathscr{V}}$. -/
  dtilde_memLyapunov :
    MemLyapunovWeighted (tensorLyapunov V) (fun p : U × U ↦ dtilde p.1 p.2 ^ (4 * (2 + ε)))

/-- Under `AssumptionA3` and `AssumptionA5Cross`, $\tilde{\mathsf{d}}$ is jointly measurable on
$\mathsf{U} \times \mathsf{U}$. -/
theorem measurable_uncurry_of_assumptionA3_A5Cross {U : Type*} [MeasurableSpace U] {lStar : ℕ}
    {K : ℕ → Kernel U U} {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} {dtilde : U → U → ℝ}
    {V : U → ℝ} {β₂ ε : ℝ} (hA3 : AssumptionA3 lStar K dtilde)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε) :
    Measurable (Function.uncurry dtilde) :=
  measurable_uncurry_of_dtilde_memLyapunov hA3.isMetric hA5.ε_pos hA5.dtilde_memLyapunov

private lemma integrable_dirac_of_meas {U : Type*} [MeasurableSpace U] {f : U → ℝ}
    (hf : Measurable f) (u : U) : Integrable f (Measure.dirac u) := by
  rw [← Measure.map_dirac' (f := fun _ : Unit ↦ u) measurable_const (),
    integrable_map_measure hf.aestronglyMeasurable measurable_const.aemeasurable]
  exact integrable_const (f u)

private lemma integral_dirac_of_meas {U : Type*} [MeasurableSpace U] {f : U → ℝ}
    (hf : Measurable f) (u : U) : ∫ w, f w ∂(Measure.dirac u) = f u := by
  rw [← Measure.map_dirac' (f := fun _ : Unit ↦ u) measurable_const (),
    integral_map measurable_const.aemeasurable hf.aestronglyMeasurable]
  simp

private lemma tendsto_dyadicStep_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun l : ℕ ↦ dyadicStep l ^ r) atTop (𝓝 0) := by
  have heq : (fun l : ℕ ↦ dyadicStep l ^ r) = fun l ↦ (((2 : ℝ)⁻¹) ^ r) ^ l := by
    ext l; rw [dyadicStep_def, ← inv_pow, ← Real.rpow_natCast ((2 : ℝ)⁻¹) l,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (((2 : ℝ)⁻¹) ^ r) l,
      ← Real.rpow_mul (by norm_num), mul_comm r]
  exact heq ▸ tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hr)

private lemma setIntegral_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hf2_int : Integrable (fun ω ↦ f ω ^ 2) μ) {S : Set Ω} :
    ∫ ω in S, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
  let a : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂μ)
  let b : ℝ := Real.sqrt (μ.real S)
  change ∫ ω in S, f ω ∂μ ≤ a * b
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))
  have hb_sq : b ^ 2 = μ.real S := Real.sq_sqrt measureReal_nonneg
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · have hμS0 : μ S = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ S)).mp (by nlinarith)
    rw [Measure.restrict_eq_zero.mpr hμS0, integral_zero_measure, ← hb0, mul_zero]
  · rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have hae0 : (fun ω ↦ f ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg (f ω))
          hf2_int).mp (by nlinarith)
      have hf_ae0 : f =ᵐ[μ.restrict S] (fun _ ↦ (0 : ℝ)) :=
        ae_restrict_of_ae (hae0.mono fun _ hω ↦ sq_eq_zero_iff.mp hω)
      rw [integral_congr_ae hf_ae0, ← ha0]; simp
    · have hpt : ∀ ω : Ω, f ω ≤ (b / (2 * a)) * f ω ^ 2 + a / (2 * b) := fun ω ↦ by
        rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * a * b)]
        have hcalc : (2 * a * b) * ((b / (2 * a)) * f ω ^ 2 + a / (2 * b)) -
            (2 * a * b) * f ω = (b * f ω - a) ^ 2 := by field_simp [ha_pos.ne', hb_pos.ne']; ring
        linarith [sq_nonneg (b * f ω - a)]
      calc ∫ ω in S, f ω ∂μ
          ≤ ∫ ω in S, ((b / (2 * a)) * f ω ^ 2 + a / (2 * b)) ∂μ := integral_mono
              hf_int.integrableOn ((hf2_int.integrableOn.const_mul _).add integrableOn_const) hpt
        _ = (b / (2 * a)) * (∫ ω in S, f ω ^ 2 ∂μ) + (a / (2 * b)) * μ.real S := by
            rw [integral_add (hf2_int.integrableOn.const_mul _) integrableOn_const,
              integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real S)]
        _ ≤ (b / (2 * a)) * (∫ ω, f ω ^ 2 ∂μ) + (a / (2 * b)) * μ.real S := by
            have hle_int := setIntegral_le_integral (s := S) hf2_int
              (Eventually.of_forall fun ω ↦ sq_nonneg (f ω))
            have hcoef_nn : 0 ≤ b / (2 * a) := by positivity
            nlinarith
        _ = a * b := by rw [← ha_sq, ← hb_sq]; field_simp [ha_pos.ne', hb_pos.ne']; ring

private lemma pair_rpow_integrable_and_bound_cross {U Ω : Type*} [MeasurableSpace U]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {dtilde : U → U → ℝ}
    (hd : IsMetricOn dtilde) {V : U → ℝ} (hV : IsLyapunovFun V) {β₂ ε M_d1 M_V C₀ : ℝ}
    (hε : 0 < ε) (hβ₂ : 0 < β₂) (hMd1 : 0 < M_d1) (hC₀ : 0 < C₀)
    (hd_lyap : ∀ p : U × U, dtilde p.1 p.2 ^ (4 * (2 + ε)) ≤ M_d1 * (V p.1 * V p.2))
    (hd_m : Measurable (Function.uncurry dtilde)) {X Y : Ω → U} (hX : Measurable X)
    (hY : Measurable Y) (hXV : Integrable (fun ω ↦ V (X ω)) μ)
    (hYV : Integrable (fun ω ↦ V (Y ω)) μ) (hXV_le : ∫ ω, V (X ω) ∂μ ≤ M_V)
    (hYV_le : ∫ ω, V (Y ω) ∂μ ≤ M_V) {S : Set Ω} (hS : MeasurableSet S) {l n : ℕ}
    (hS_on : ∀ ω ∈ S, dtilde (X ω) (Y ω) ≤ C₀ * dyadicStep l ^ β₂)
    (hSc : μ.real Sᶜ ≤ C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε))) :
    Integrable (fun ω ↦ dtilde (X ω) (Y ω) ^ (2 + ε)) μ ∧
      ∫ ω, dtilde (X ω) (Y ω) ^ (2 + ε) ∂μ ≤ (C₀ ^ (2 + ε) +
        Real.sqrt (Real.sqrt M_d1 * M_V) * Real.sqrt C₀) * (n + 1 : ℝ) *
          dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  let g : Ω → ℝ := fun ω ↦ dtilde (X ω) (Y ω) ^ (2 + ε)
  have hg_m : Measurable g := (hd_m.comp (hX.prodMk hY)).pow_const (2 + ε)
  have hg2_dom : ∀ ω, g ω ^ 2 ≤ Real.sqrt M_d1 * ((V (X ω) + V (Y ω)) / 2) := fun ω ↦ by
    have hnn := hd.nonneg (X ω) (Y ω)
    rw [show g ω ^ 2 = Real.sqrt (dtilde (X ω) (Y ω) ^ (4 * (2 + ε))) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn, show 4 * (2 + ε) * (1 / 2 : ℝ) = (2 + ε) * 2
        by ring, Real.rpow_mul hnn (2 + ε) 2]; exact (Real.rpow_natCast _ 2).symm]
    refine (Real.sqrt_le_sqrt (hd_lyap (X ω, Y ω))).trans ?_
    rw [Real.sqrt_mul hMd1.le, Real.sqrt_mul (hV.nonneg (X ω))]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.sqrt (V (X ω)) -
      Real.sqrt (V (Y ω))), Real.sq_sqrt (hV.nonneg (X ω)), Real.sq_sqrt (hV.nonneg (Y ω))])
      (Real.sqrt_nonneg _)
  have hdom : Integrable (fun ω ↦ Real.sqrt M_d1 * ((V (X ω) + V (Y ω)) / 2)) μ :=
    ((hXV.add hYV).div_const 2).const_mul (Real.sqrt M_d1)
  have hg2_i : Integrable (fun ω ↦ g ω ^ 2) μ := hdom.mono' (hg_m.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hg2_dom ω))
  have hg_i : Integrable g μ := (hg2_i.add (integrable_const 1)).mono' hg_m.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg
      (Real.rpow_nonneg (hd.nonneg _ _) _)).trans_le
      (by change g ω ≤ g ω ^ 2 + 1; nlinarith [sq_nonneg (g ω - 1 / 2)]))
  refine ⟨hg_i, ?_⟩
  have hg2_le : ∫ ω, g ω ^ 2 ∂μ ≤ Real.sqrt M_d1 * M_V := by
    calc ∫ ω, g ω ^ 2 ∂μ
        ≤ ∫ ω, Real.sqrt M_d1 * ((V (X ω) + V (Y ω)) / 2) ∂μ :=
          integral_mono hg2_i hdom hg2_dom
      _ = Real.sqrt M_d1 * (((∫ ω, V (X ω) ∂μ) + (∫ ω, V (Y ω) ∂μ)) / 2) := by
          rw [integral_const_mul, integral_div, integral_add hXV hYV]
      _ ≤ Real.sqrt M_d1 * M_V := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hΔ := dyadicStep_pos l
  have hΔ_le := Real.rpow_le_rpow_of_exponent_ge hΔ (dyadicStep_le_one l)
    (by nlinarith : β₂ * (1 + ε / 2) ≤ β₂ * (2 + ε))
  let B₀ : ℝ := C₀ ^ (2 + ε) * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2))
  have hon_S : ∫ ω in S, g ω ∂μ ≤ B₀ := by
    have h1 := (setIntegral_mono_on hg_i.integrableOn (integrableOn_const (C := B₀)) hS
      fun ω hω ↦ (Real.rpow_le_rpow (hd.nonneg _ _) (hS_on ω hω) (by linarith)).trans <| by
        rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hΔ.le _), ← Real.rpow_mul hΔ.le]
        exact (mul_le_mul_of_nonneg_left hΔ_le (Real.rpow_nonneg hC₀.le _)).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
            (Real.rpow_nonneg hC₀.le _) h1n) (Real.rpow_nonneg hΔ.le _))).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
    have hμS_le : μ.real S ≤ 1 := (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hμS_le (by positivity : 0 ≤ B₀))
  have hsq2 : Real.sqrt (μ.real Sᶜ) ≤ Real.sqrt C₀ * (n + 1 : ℝ) *
      dyadicStep l ^ (β₂ * (1 + ε / 2)) := (Real.sqrt_le_sqrt hSc).trans <| by
    have hsqn : Real.sqrt (n + 1 : ℝ) ≤ (n + 1 : ℝ) := (le_mul_of_one_le_right
      (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr h1n)).trans_eq (Real.mul_self_sqrt (by positivity))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₀.le,
      Real.sqrt_eq_rpow (dyadicStep l ^ _), ← Real.rpow_mul hΔ.le,
      show β₂ * (2 + ε) * (1 / 2 : ℝ) = β₂ * (1 + ε / 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqn (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hΔ.le _)
  have hon_Sc := (setIntegral_le_sqrt_sq hg_i hg2_i (S := Sᶜ)).trans
    (mul_le_mul (Real.sqrt_le_sqrt hg2_le) hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← integral_add_compl hS hg_i]
  exact (add_le_add hon_S hon_Sc).trans_eq (by dsimp only [B₀]; ring)

/-- Repaired Appendix A Lemma under `AssumptionA5Cross`: cumulative `crossLevelBall` complement
bounds and cross-level $(2 + \varepsilon)$-moment bounds for all $l \ge l_* + 1$ and $n \in
\mathbb{N}$. -/
theorem appendix_lemma_of_assumptionA5Cross {U : Type*} [MeasurableSpace U] {lStar : ℕ}
    {K : ℕ → Kernel U U} [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsProbabilityMeasure (PLevel l)]
    {ν : ℕ → Measure U} [∀ s, IsProbabilityMeasure (ν s)]
    {dtilde : U → U → ℝ} {V : U → ℝ} {β₂ ε : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hd : IsMetricOn dtilde)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hmarg : ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).map (fun ω ↦ (ω n).1.1) = (K l ^ (n + 1) : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).1.2) = (K l ^ n : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.1) = (K (l - 1) ^ (n + 1) : Kernel U U) ∘ₘ (ν (l - 1)) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.2) = (K (l - 1) ^ n : Kernel U U) ∘ₘ (ν (l - 1)))
    (hν_mom : ∃ M₀ : ℝ, ∀ s : ℕ, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).real {ω | ω n ∉ crossLevelBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε)) (PLevel l) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε)) (PLevel l) ∧
      max (∫ ω, dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε) ∂(PLevel l))
          (∫ ω, dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε) ∂(PLevel l)) ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  classical
  rcases hν_mom with ⟨M₀, hM₀⟩
  obtain ⟨lam, b, _, _, _, hpow⟩ := hA1.integrable_and_integral_pow_comp_V_le
  have hmV : Measurable V := (isLyapunovFun_iff.mp hA1.isLyapunov).1
  let M_V : ℝ := max M₀ 0 + b / (1 - lam)
  have hpull : ∀ {πc : (ℕ → (U × U) × (U × U)) → U} {l s m : ℕ}, Measurable πc → lStar ≤ s →
      (PLevel l).map πc = (K s ^ m : Kernel U U) ∘ₘ (ν s) →
      Integrable (fun ω ↦ V (πc ω)) (PLevel l) ∧ ∫ ω, V (πc ω) ∂(PLevel l) ≤ M_V := by
    intro πc l s m hm hs hmap; obtain ⟨hi_m, hle1, _⟩ := hpow s hs (ν s) (hM₀ s hs).1 m
    refine ⟨(integrable_map_measure hmV.aestronglyMeasurable hm.aemeasurable).mp (hmap ▸ hi_m), ?_⟩
    rw [← integral_map hm.aemeasurable hmV.aestronglyMeasurable, hmap]
    linarith [(hM₀ s hs).2.trans (le_max_left M₀ 0)]
  rcases hA5.ball_escapes with ⟨C₀, hC₀, hinit, hstep⟩
  rcases (memLyapunovWeighted_iff.mp hA5.dtilde_memLyapunov).2 with ⟨M_d, _, hMd⟩
  let M_d1 : ℝ := max M_d 1; have hMd1 : 0 < M_d1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd_lyap : ∀ p : U × U, dtilde p.1 p.2 ^ (4 * (2 + ε)) ≤ M_d1 * (V p.1 * V p.2) :=
    fun p ↦ by
      have h1 := hMd p
      rw [abs_of_nonneg (Real.rpow_nonneg (hd.nonneg p.1 p.2) _), tensorLyapunov_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (hA1.isLyapunov.nonneg p.1) (hA1.isLyapunov.nonneg p.2)))
  have hd_m := measurable_uncurry_of_dtilde_memLyapunov hd hA5.ε_pos hA5.dtilde_memLyapunov
  let C_mom : ℝ := C₀ ^ (2 + ε) + Real.sqrt (Real.sqrt M_d1 * M_V) * Real.sqrt C₀
  let C : ℝ := max C₀ C_mom
  refine ⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), fun l n hl ↦ ?_⟩
  let B₀ := crossLevelBall C₀ (dyadicStep l ^ β₂) dtilde
  have hSc_C₀ : (PLevel l).real {ω | ω n ∉ B₀} ≤
      C₀ * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) := by
    induction n with
    | zero => simpa [B₀] using hinit l hl
    | succ k ih =>
      have hu := (measureReal_mono (μ := PLevel l) (fun ω hω ↦
        if hp : ω k ∈ B₀ then Or.inl ⟨hω, hp⟩ else Or.inr hp :
        {ω : ℕ → (U × U) × (U × U) | ω (k + 1) ∉ B₀} ⊆
          {ω | ω (k + 1) ∉ B₀ ∧ ω ((k + 1) - 1) ∈ B₀} ∪ {ω | ω k ∉ B₀})).trans
        (measureReal_union_le _ _)
      linarith [hstep l (k + 1) hl (by omega), show C₀ * (↑(k + 1) + 1 : ℝ) *
        dyadicStep l ^ (β₂ * (2 + ε)) = C₀ * dyadicStep l ^ (β₂ * (2 + ε)) +
          C₀ * (↑k + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) by push_cast; ring]
  have hm_n : Measurable (fun ω : ℕ → (U × U) × (U × U) ↦ ω n) := measurable_pi_apply n
  have hS_m : MeasurableSet {ω : ℕ → (U × U) × (U × U) | ω n ∈ B₀} :=
    (measurableSet_crossLevelBall C₀ (dyadicStep l ^ β₂) hd_m).preimage hm_n
  have hsubC : {ω : ℕ → (U × U) × (U × U) |
      ω n ∉ crossLevelBall C (dyadicStep l ^ β₂) dtilde} ⊆ {ω | ω n ∉ B₀} :=
    fun ω hω hω0 ↦ hω <| mem_crossLevelBall_iff.mpr
      ⟨(mem_crossLevelBall_iff.mp hω0).1.trans (mul_le_mul_of_nonneg_right
          (le_max_left C₀ C_mom) (Real.rpow_nonneg (dyadicStep_pos l).le _)),
        (mem_crossLevelBall_iff.mp hω0).2.trans (mul_le_mul_of_nonneg_right
          (le_max_left C₀ C_mom) (Real.rpow_nonneg (dyadicStep_pos l).le _))⟩
  have hball_C := (measureReal_mono (μ := PLevel l) hsubC).trans
    (hSc_C₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ C_mom)
      (by positivity)) (Real.rpow_nonneg (dyadicStep_pos l).le _)))
  rcases hmarg l n hl with ⟨hm11, hm12, hm21, hm22⟩
  obtain ⟨h11_i, h11_b⟩ := hpull (measurable_fst.comp (measurable_fst.comp hm_n)) (by omega) hm11
  obtain ⟨h12_i, h12_b⟩ := hpull (measurable_snd.comp (measurable_fst.comp hm_n)) (by omega) hm12
  obtain ⟨h21_i, h21_b⟩ := hpull (measurable_fst.comp (measurable_snd.comp hm_n)) (by omega) hm21
  obtain ⟨h22_i, h22_b⟩ := hpull (measurable_snd.comp (measurable_snd.comp hm_n)) (by omega) hm22
  have hprim := pair_rpow_integrable_and_bound_cross hd hA1.isLyapunov hA5.ε_pos hA5.β₂_pos hMd1
    hC₀ hd_lyap hd_m (measurable_fst.comp (measurable_fst.comp hm_n))
    (measurable_fst.comp (measurable_snd.comp hm_n)) h11_i h21_i h11_b h21_b hS_m
    (fun _ hω ↦ (mem_crossLevelBall_iff.mp hω).1) hSc_C₀
  have hlag := pair_rpow_integrable_and_bound_cross hd hA1.isLyapunov hA5.ε_pos hA5.β₂_pos hMd1
    hC₀ hd_lyap hd_m (measurable_snd.comp (measurable_fst.comp hm_n))
    (measurable_snd.comp (measurable_snd.comp hm_n)) h12_i h22_i h12_b h22_b hS_m
    (fun _ hω ↦ (mem_crossLevelBall_iff.mp hω).2) hSc_C₀
  have hCmom_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₀ C_mom)
    (by positivity : 0 ≤ (n + 1 : ℝ)))
    (Real.rpow_nonneg (dyadicStep_pos l).le (β₂ * (1 + ε / 2)))
  exact ⟨hball_C, hprim.1, hlag.1, max_le (hprim.2.trans hCmom_le) (hlag.2.trans hCmom_le)⟩

/-- Literal `AssumptionA5` implies the full conclusion of `appendix_lemma_of_assumptionA5Cross` via
`fourTupleBall_subset_crossLevelBall`. -/
theorem appendix_lemma_cross_of_assumptionA5 {U : Type*} [MeasurableSpace U] {lStar : ℕ}
    {K : ℕ → Kernel U U} [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsProbabilityMeasure (PLevel l)]
    {ν : ℕ → Measure U} [∀ s, IsProbabilityMeasure (ν s)]
    {dtilde : U → U → ℝ} {V : U → ℝ} {β₂ ε : ℝ}
    (hA1 : AssumptionA1 lStar K π_lvl V) (hd : IsMetricOn dtilde)
    (hA5 : AssumptionA5 lStar PLevel dtilde V β₂ ε)
    (hmarg : ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).map (fun ω ↦ (ω n).1.1) = (K l ^ (n + 1) : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).1.2) = (K l ^ n : Kernel U U) ∘ₘ (ν l) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.1) = (K (l - 1) ^ (n + 1) : Kernel U U) ∘ₘ (ν (l - 1)) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.2) = (K (l - 1) ^ n : Kernel U U) ∘ₘ (ν (l - 1)))
    (hν_mom : ∃ M₀ : ℝ, ∀ s : ℕ, lStar ≤ s → Integrable V (ν s) ∧ ∫ u, V u ∂(ν s) ≤ M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).real {ω | ω n ∉ crossLevelBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε)) (PLevel l) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε)) (PLevel l) ∧
      max (∫ ω, dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε) ∂(PLevel l))
          (∫ ω, dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε) ∂(PLevel l)) ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  obtain ⟨C, hC, happ⟩ :=
    appendix_lemma_ball_compl_and_cross_level_moment hA1 hd hA5 hmarg hν_mom
  refine ⟨C, hC, fun l n hl ↦ ?_⟩
  obtain ⟨hball, hi1, hi2, hmax⟩ := happ l n hl
  have hsub : {ω : ℕ → (U × U) × (U × U) |
      ω n ∉ crossLevelBall C (dyadicStep l ^ β₂) dtilde} ⊆
      {ω | ω n ∉ fourTupleBall C (dyadicStep l ^ β₂) dtilde} :=
    fun _ hω hf ↦ hω (fourTupleBall_subset_crossLevelBall C (dyadicStep l ^ β₂) dtilde hf)
  exact ⟨(measureReal_mono hsub).trans hball, hi1, hi2, hmax⟩

/-- Deterministic-initialization specialization of `appendix_lemma_of_assumptionA5Cross`. -/
theorem appendix_lemma_of_diracInit_cross {U : Type*} [MeasurableSpace U] {lStar : ℕ}
    {K : ℕ → Kernel U U} [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))} [∀ l, IsProbabilityMeasure (PLevel l)]
    {dtilde : U → U → ℝ} {V : U → ℝ} {β₂ ε : ℝ} (u₀ u₁ : U)
    (hA1 : AssumptionA1 lStar K π_lvl V) (hd : IsMetricOn dtilde)
    (hA5 : AssumptionA5Cross lStar PLevel dtilde V β₂ ε)
    (hmarg : ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).map (fun ω ↦ (ω n).1.1) = (K l ^ (n + 1)) u₁ ∧
      (PLevel l).map (fun ω ↦ (ω n).1.2) = (K l ^ n) u₁ ∧
      (PLevel l).map (fun ω ↦ (ω n).2.1) =
        (K (l - 1) ^ (n + 1)) (if l - 1 = lStar then u₀ else u₁) ∧
      (PLevel l).map (fun ω ↦ (ω n).2.2) =
        (K (l - 1) ^ n) (if l - 1 = lStar then u₀ else u₁)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l n : ℕ), lStar + 1 ≤ l →
      (PLevel l).real {ω | ω n ∉ crossLevelBall C (dyadicStep l ^ β₂) dtilde} ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (2 + ε)) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε)) (PLevel l) ∧
      Integrable (fun ω ↦ dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε)) (PLevel l) ∧
      max (∫ ω, dtilde (ω n).1.1 (ω n).2.1 ^ (2 + ε) ∂(PLevel l))
          (∫ ω, dtilde (ω n).1.2 (ω n).2.2 ^ (2 + ε) ∂(PLevel l)) ≤
        C * (n + 1 : ℝ) * dyadicStep l ^ (β₂ * (1 + ε / 2)) := by
  have hmV : Measurable V := (isLyapunovFun_iff.mp hA1.isLyapunov).1
  let ν : ℕ → Measure U := fun s ↦ Measure.dirac (if s = lStar then u₀ else u₁)
  refine appendix_lemma_of_assumptionA5Cross (ν := ν) hA1 hd hA5 (fun l n hl ↦ ?_)
    ⟨max (V u₀) (V u₁), fun s _ ↦ ⟨integrable_dirac_of_meas hmV _, ?_⟩⟩
  · rcases hmarg l n hl with ⟨h11, h12, h21, h22⟩
    have hcd : ∀ (κ : Kernel U U) u, κ ∘ₘ Measure.dirac u = κ u := fun κ u ↦ by
      ext t ht; rw [Measure.bind_apply ht κ.aemeasurable, lintegral_dirac' u (κ.measurable_coe ht)]
    simp only [ν, show l ≠ lStar by omega, ↓reduceIte, hcd]; exact ⟨h11, h12, h21, h22⟩
  · rw [integral_dirac_of_meas hmV]
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

/-! ### 2. All-Pairs `n = 0` Degeneracy of Literal `AssumptionA5` -/

/-- **All-pairs `n = 0` degeneracy theorem (Discrepancy 2)**: under `(A1)`, `(A3)`, `(A4)` and
literal all-pairs `AssumptionA5` together with Algorithm 1 deterministic initialization at `u₁`,
the target measure $\pi$ must evaluate every $\varphi \in \mathcal{B}_b \cap
\mathrm{Lip}_{\tilde{\mathsf{d}}}$ to $\varphi(u_1)$. -/
theorem diracInit_assumptionA5_forces_pointEval {U : Type*} [MeasurableSpace U] {lStar : ℕ}
    {K : ℕ → Kernel U U} [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure U} {π : Measure U}
    {PLevel : ℕ → Measure (ℕ → (U × U) × (U × U))}
    [∀ l, IsProbabilityMeasure (PLevel l)] {dtilde : U → U → ℝ} {V : U → ℝ} {β₁ β₂ ε : ℝ}
    (u₁ : U) (hA1 : AssumptionA1 lStar K π_lvl V) (hA3 : AssumptionA3 lStar K dtilde)
    (hA4 : AssumptionA4 lStar K π_lvl π β₁) (hA5 : AssumptionA5 lStar PLevel dtilde V β₂ ε)
    (hmarg0 : ∀ l : ℕ, lStar + 1 ≤ l →
      (PLevel l).map (fun ω ↦ (ω 0).1.1) = K l u₁ ∧
      (PLevel l).map (fun ω ↦ (ω 0).1.2) = Measure.dirac u₁) :
    ∀ φ : U → ℝ, IsBoundedLipschitz dtilde φ → measureEval π φ = φ u₁ := by
  rcases hA1.ergodic with ⟨ρ₁, C₁, hρ₁0, hρ₁1, hC₁0, herg⟩
  rcases hA3.lip_kernelEval with ⟨C₃, hC₃0, hlip⟩
  rcases hA4.weak_error with ⟨C₄, _, hbias, _⟩
  rcases hA5.ball_escapes with ⟨C₅, hC₅0, h0_esc, _⟩
  have hd_m := measurable_uncurry_of_assumptionA3_A5 hA3 hA5
  have hpow_succ : ∀ (κ : Kernel U U) [IsMarkovKernel κ] {ψ : U → ℝ}, IsBoundedMeasurable ψ →
      ∀ j u, kernelEval (κ ^ (j + 1)) ψ u = kernelEval κ (kernelEval (κ ^ j) ψ) u :=
    fun κ _ ψ hψ j u ↦ by
      rw [kernelEval_apply, Kernel.pow_add, pow_one, Kernel.comp_apply,
        ← measureKernelComp_eq_bind, ← measureEval_apply,
        measureEval_measureKernelComp (κ u) (κ ^ j) hψ, measureEval_apply, kernelEval_apply]
  have hstep_bl : ∀ l : ℕ, lStar + 1 ≤ l → ∀ ψ : U → ℝ, IsBoundedLipschitz dtilde ψ →
      IsBoundedLipschitz dtilde (kernelEval (K l) ψ) ∧
      blNorm dtilde (kernelEval (K l) ψ) ≤ max 1 C₃ * blNorm dtilde ψ := fun l hl ψ hψ ↦ by
    have hψ_b := (isBoundedLipschitz_iff.mp hψ).1
    have hlipK := isLipschitzWRT_iff.mpr
      ⟨mul_nonneg hC₃0.le (blNorm_nonneg _ _), hlip l (by omega) ψ hψ⟩
    refine ⟨isBoundedLipschitz_iff.mpr ⟨isBoundedMeasurable_kernelEval (K l) hψ_b,
      isLipschitz_iff.mpr ⟨_, hlipK⟩⟩, ?_⟩
    rw [blNorm_def]; exact max_le
      ((supNorm_le_of_forall_le (supNorm_nonneg ψ) (abs_kernelEval_le_supNorm (K l) hψ_b)).trans
        ((supNorm_le_blNorm dtilde ψ).trans (le_mul_of_one_le_left (blNorm_nonneg _ _)
          (le_max_left 1 C₃))))
      ((lipSeminorm_le_of_isLipschitzWRT hlipK).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₃) (blNorm_nonneg _ _)))
  have hone : ∀ (l : ℕ), lStar + 1 ≤ l → ∀ ψ : U → ℝ, IsBoundedLipschitz dtilde ψ →
      |kernelEval (K l) ψ u₁ - ψ u₁| ≤ blNorm dtilde ψ *
        (C₅ * dyadicStep l ^ β₂ + 2 * C₅ * dyadicStep l ^ (β₂ * (2 + ε))) := fun l hl ψ hψ ↦ by
    obtain ⟨hψ_b, hψ_l⟩ := isBoundedLipschitz_iff.mp hψ; obtain ⟨hm11, hm12⟩ := hmarg0 l hl
    have hm1 : Measurable (fun ω : ℕ → (U × U) × (U × U) ↦ (ω 0).1.1) :=
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))
    have hm2 : Measurable (fun ω : ℕ → (U × U) × (U × U) ↦ (ω 0).1.2) :=
      measurable_snd.comp (measurable_fst.comp (measurable_pi_apply 0))
    have hi1 : Integrable (fun ω ↦ ψ (ω 0).1.1) (PLevel l) :=
      (integrable_map_measure hψ_b.measurable.aestronglyMeasurable hm1.aemeasurable).mp
        (hm11 ▸ hψ_b.integrable (K l u₁))
    have hi2 : Integrable (fun ω ↦ ψ (ω 0).1.2) (PLevel l) :=
      (integrable_map_measure hψ_b.measurable.aestronglyMeasurable hm2.aemeasurable).mp
        (hm12 ▸ hψ_b.integrable (Measure.dirac u₁))
    let S : Set (ℕ → (U × U) × (U × U)) := {ω | ω 0 ∈ fourTupleBall C₅ (dyadicStep l ^ β₂) dtilde}
    have hS : MeasurableSet S :=
      (measurableSet_fourTupleBall C₅ (dyadicStep l ^ β₂) hd_m).preimage (measurable_pi_apply 0)
    have hf_i : Integrable (fun ω ↦ |ψ (ω 0).1.1 - ψ (ω 0).1.2|) (PLevel l) :=
      (hi1.sub hi2).abs
    let B_S : ℝ := blNorm dtilde ψ * (C₅ * dyadicStep l ^ β₂)
    have hS_bd := setIntegral_mono_on hf_i.integrableOn (integrableOn_const (C := B_S)) hS
      fun ω hω ↦ (hψ_l.abs_sub_le_lipSeminorm hA3.isMetric _ _).trans (mul_le_mul
        (lipSeminorm_le_blNorm dtilde ψ) (by simpa using (mem_fourTupleBall_iff.mp hω) 0 1)
        (hA3.isMetric.nonneg _ _) (blNorm_nonneg dtilde ψ))
    rw [setIntegral_const, smul_eq_mul] at hS_bd
    have hSc_bd := setIntegral_mono_on hf_i.integrableOn
      (integrableOn_const (C := 2 * blNorm dtilde ψ)) hS.compl fun ω _ ↦
        (abs_sub _ _).trans ((add_le_add
          ((hψ_b.abs_le_supNorm (ω 0).1.1).trans (supNorm_le_blNorm dtilde ψ))
          ((hψ_b.abs_le_supNorm (ω 0).1.2).trans (supNorm_le_blNorm dtilde ψ))).trans_eq
          (two_mul _).symm)
    rw [setIntegral_const, smul_eq_mul] at hSc_bd
    have hΔ0 := (dyadicStep_pos l).le
    have hPL_le : (PLevel l).real S ≤ 1 :=
      (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
    have hB_S_nn : 0 ≤ B_S := mul_nonneg (blNorm_nonneg dtilde ψ)
      (mul_nonneg hC₅0.le (Real.rpow_nonneg hΔ0 _))
    have hS_le : ∫ ω in S, |ψ (ω 0).1.1 - ψ (ω 0).1.2| ∂(PLevel l) ≤ B_S :=
      hS_bd.trans (by simpa using mul_le_mul_of_nonneg_right hPL_le hB_S_nn)
    have hSc_le : ∫ ω in Sᶜ, |ψ (ω 0).1.1 - ψ (ω 0).1.2| ∂(PLevel l) ≤
        blNorm dtilde ψ * (2 * C₅ * dyadicStep l ^ (β₂ * (2 + ε))) :=
      hSc_bd.trans ((mul_le_mul_of_nonneg_right (h0_esc l hl)
        (mul_nonneg zero_le_two (blNorm_nonneg dtilde ψ))).trans_eq (by ring))
    have hadd : ∫ ω, |ψ (ω 0).1.1 - ψ (ω 0).1.2| ∂(PLevel l) ≤
        B_S + blNorm dtilde ψ * (2 * C₅ * dyadicStep l ^ (β₂ * (2 + ε))) := by
      rw [← integral_add_compl hS hf_i]; exact add_le_add hS_le hSc_le
    rw [kernelEval_apply, ← hm11,
      integral_map hm1.aemeasurable hψ_b.measurable.aestronglyMeasurable,
      ← integral_dirac_of_meas hψ_b.measurable u₁, ← hm12,
      integral_map hm2.aemeasurable hψ_b.measurable.aestronglyMeasurable]
    change |∫ ω, ψ (ω 0).1.1 ∂(PLevel l) - ∫ ω, ψ (ω 0).1.2 ∂(PLevel l)| ≤ _
    rw [← integral_sub hi1 hi2]
    exact abs_integral_le_integral_abs.trans (hadd.trans_eq (by dsimp only [B_S]; ring))
  intro φ hφ; have hφ_b := (isBoundedLipschitz_iff.mp hφ).1
  have hK0 : ∀ (l : ℕ) (u : U), kernelEval (K l ^ 0) φ u = φ u := fun l u ↦ by
    rw [kernelEval_apply, pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac_of_meas hφ_b.measurable u]
  have hiter_bl : ∀ (l : ℕ), lStar + 1 ≤ l → ∀ j : ℕ,
      IsBoundedLipschitz dtilde (kernelEval (K l ^ j) φ) ∧
      blNorm dtilde (kernelEval (K l ^ j) φ) ≤ (max 1 C₃) ^ j * blNorm dtilde φ := fun l hl j ↦ by
    induction j with
    | zero =>
      rw [show kernelEval (K l ^ 0) φ = φ from funext (hK0 l), pow_zero, one_mul]
      exact ⟨hφ, le_rfl⟩
    | succ j ih =>
      rw [show kernelEval (K l ^ (j + 1)) φ = kernelEval (K l) (kernelEval (K l ^ j) φ) from
        funext (hpow_succ (K l) hφ_b j)]
      obtain ⟨hbl_n, hn_n⟩ := hstep_bl l hl _ ih.1
      exact ⟨hbl_n, hn_n.trans ((mul_le_mul_of_nonneg_left ih.2
        (le_trans zero_le_one (le_max_left 1 C₃))).trans_eq (by rw [pow_succ', mul_assoc]))⟩
  have hkern_tend : ∀ n : ℕ, Tendsto (fun l ↦ kernelEval (K l ^ n) φ u₁) atTop (𝓝 (φ u₁)) := by
    intro n; induction n with
    | zero => simp_rw [hK0]; exact tendsto_const_nhds
    | succ n ih =>
      have hlim := (((tendsto_dyadicStep_rpow_zero hA5.β₂_pos).const_mul C₅).add
        ((tendsto_dyadicStep_rpow_zero (mul_pos hA5.β₂_pos
          (add_pos zero_lt_two hA5.ε_pos))).const_mul (2 * C₅))).const_mul
        ((max 1 C₃) ^ n * blNorm dtilde φ)
      rw [mul_zero, mul_zero, add_zero, mul_zero] at hlim
      have hstep : Tendsto (fun l ↦ kernelEval (K l ^ (n + 1)) φ u₁ - kernelEval (K l ^ n) φ u₁)
          atTop (𝓝 0) :=
        squeeze_zero_norm' (eventually_atTop.mpr ⟨lStar + 1, fun l hl ↦ by
          have hΔ0 := (dyadicStep_pos l).le
          rw [Real.norm_eq_abs, hpow_succ (K l) hφ_b n u₁]
          exact (hone l hl _ (hiter_bl l hl n).1).trans (mul_le_mul_of_nonneg_right
            (hiter_bl l hl n).2 (by positivity))⟩) hlim
      simpa using hstep.add ih
  have hbound_n : ∀ n : ℕ, 1 ≤ n →
      |φ u₁ - measureEval π φ| ≤ C₁ * lyapunovNorm V φ * V u₁ * ρ₁ ^ n := fun n hn ↦ by
    have hle_l : ∀ᶠ l in atTop, |kernelEval (K l ^ n) φ u₁ - measureEval π φ| ≤
        C₁ * lyapunovNorm V φ * V u₁ * ρ₁ ^ n + C₄ * supNorm φ * dyadicStep l ^ β₁ :=
      eventually_atTop.mpr ⟨lStar, fun l hl ↦ by
        have h1 := (div_le_iff₀ (hA1.isLyapunov.pos u₁)).mp
          (herg n hn l hl u₁ φ (hφ_b.memLyapunovWeighted_and_norm_le hA1.isLyapunov).1)
        have htri := abs_add_le (kernelEval (K l ^ n) φ u₁ - measureEval (π_lvl l) φ)
          (measureEval (π_lvl l) φ - measureEval π φ)
        ring_nf at htri ⊢; linarith [hbias l hl φ hφ_b]⟩
    have hlimR : Tendsto (fun l : ℕ ↦ C₁ * lyapunovNorm V φ * V u₁ * ρ₁ ^ n +
        C₄ * supNorm φ * dyadicStep l ^ β₁) atTop
        (𝓝 (C₁ * lyapunovNorm V φ * V u₁ * ρ₁ ^ n)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_dyadicStep_rpow_zero hA4.β₁_pos).const_mul (C₄ * supNorm φ))
    exact le_of_tendsto_of_tendsto ((hkern_tend n).sub tendsto_const_nhds).abs hlimR hle_l
  have hlim0 : Tendsto (fun n : ℕ ↦ C₁ * lyapunovNorm V φ * V u₁ * ρ₁ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₁0.le hρ₁1).const_mul
      (C₁ * lyapunovNorm V φ * V u₁)
  have hle0 : |φ u₁ - measureEval π φ| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun n ↦ by
      rcases n with _ | k
      · refine (hbound_n 1 le_rfl).trans ?_; rw [pow_one, pow_zero, mul_one]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hC₁0.le
          (lyapunovNorm_nonneg hA1.isLyapunov φ)) (hA1.isLyapunov.nonneg u₁)) hρ₁1.le
      · exact hbound_n (k + 1) (by omega)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle0)).symm

/-- For the harmonic-oscillator kinetic Boltzmann–Gibbs target
`underdampedGibbsMeasure hmcHarmonicPotential 1 (Real.sqrt 2)` on `PhaseSpace (Fin 2)` and any
initial point `u₁`, literal all-pairs `AssumptionA5` together with `(A1)`, `(A3)`, `(A4)` and
Algorithm 1 initialization is impossible. -/
theorem diracInit_assumptionA5_impossible_harmonic_gibbs (u₁ : PhaseSpace (Fin 2)) :
    let π := underdampedGibbsMeasure (ι := Fin 2) hmcHarmonicPotential 1 (Real.sqrt 2)
    ∃ φ₀ : PhaseSpace (Fin 2) → ℝ, IsBoundedLipschitz dist φ₀ ∧ measureEval π φ₀ ≠ φ₀ u₁ ∧
      ∀ {lStar : ℕ} {K : ℕ → Kernel (PhaseSpace (Fin 2)) (PhaseSpace (Fin 2))}
        [∀ l, IsMarkovKernel (K l)] {π_lvl : ℕ → Measure (PhaseSpace (Fin 2))}
        {PLevel : ℕ → Measure (ℕ → (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)) ×
          (PhaseSpace (Fin 2) × PhaseSpace (Fin 2)))}
        [∀ l, IsProbabilityMeasure (PLevel l)] {V : PhaseSpace (Fin 2) → ℝ} {β₁ β₂ ε : ℝ},
        AssumptionA1 lStar K π_lvl V → AssumptionA3 lStar K dist →
        AssumptionA4 lStar K π_lvl π β₁ → AssumptionA5 lStar PLevel dist V β₂ ε →
        (∀ l : ℕ, lStar + 1 ≤ l →
          (PLevel l).map (fun ω ↦ (ω 0).1.1) = K l u₁ ∧
          (PLevel l).map (fun ω ↦ (ω 0).1.2) = Measure.dirac u₁) → False := by
  intro π; have hκ : (0 : ℝ) < 1 := zero_lt_one; have hσ := Real.sqrt_pos.mpr zero_lt_two
  have hint := integrable_positionGibbsDensity_hmcHarmonicPotential (ι := Fin 2) hκ hσ
  have _ := isProbabilityMeasure_underdampedGibbsMeasure hκ hσ hint
  let φ₀ : PhaseSpace (Fin 2) → ℝ := fun u ↦ min 1 (dist u u₁)
  have hφ₀_nn : ∀ u, 0 ≤ φ₀ u := fun u ↦ le_min zero_le_one dist_nonneg
  have hφ₀_b : IsBoundedMeasurable φ₀ := isBoundedMeasurable_iff.mpr
    ⟨(continuous_const.min (continuous_id.dist continuous_const)).measurable, 1,
      fun u ↦ (abs_of_nonneg (hφ₀_nn u)).trans_le (min_le_left _ _)⟩
  have hφ₀_l : IsLipschitz dist φ₀ := isLipschitz_iff.mpr ⟨1, isLipschitzWRT_iff.mpr
    ⟨zero_le_one, fun x y ↦ by
      have hs : ∀ a b : PhaseSpace (Fin 2), φ₀ a - φ₀ b ≤ dist a b := fun a b ↦ by
        dsimp only [φ₀]; rcases le_total 1 (dist b u₁) with hb | hb
        · rw [min_eq_left hb]
          linarith [min_le_left (1 : ℝ) (dist a u₁), dist_nonneg (x := a) (y := b)]
        · rw [min_eq_right hb]
          linarith [min_le_right (1 : ℝ) (dist a u₁), dist_triangle a b u₁]
      rw [one_mul, abs_sub_le_iff]; exact ⟨hs x y, by rw [dist_comm] at *; exact hs y x⟩⟩⟩
  have hφ₀_bl := isBoundedLipschitz_iff.mpr ⟨hφ₀_b, hφ₀_l⟩
  have hπ_pos : 0 < measureEval π φ₀ := by
    let S : Set (PhaseSpace (Fin 2)) := {u | 1 < dist u u₁}
    have hS_o : IsOpen S := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hS_ne : S.Nonempty := ⟨(u₁.1 + EuclideanSpace.single 0 2, u₁.2), by
      change 1 < dist (u₁.1 + EuclideanSpace.single (0 : Fin 2) 2, u₁.2) u₁
      rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)),
        le_max_left ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ (0 : ℝ)]⟩
    have hm_d : Measurable fun p : PhaseSpace (Fin 2) ↦ ENNReal.ofReal
        (underdampedGibbsDensity hmcHarmonicPotential 1 (Real.sqrt 2) p) :=
      ((Real.continuous_exp.comp ((continuous_const.mul ((continuous_const.mul
        (continuous_const.mul (continuous_fst.norm.pow 2))).add
          (continuous_snd.norm.pow 2))).div_const _)).measurable).ennreal_ofReal
    have hlint_pos : 0 < ∫⁻ p in S, ENNReal.ofReal
        (underdampedGibbsDensity hmcHarmonicPotential 1 (Real.sqrt 2) p) ∂volume := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ (hS_o.measure_pos volume hS_ne).ne' ?_
      rw [setLIntegral_eq_zero_iff' hS_o.measurableSet hm_d.aemeasurable] at h0
      simpa using ae_iff.mp (h0.mono fun p hp hS ↦
        (ENNReal.ofReal_pos.mpr (underdampedGibbsDensity_pos _ 1 (Real.sqrt 2) p)).ne' (hp hS))
    have hZ_ne0 : (∫⁻ p, ENNReal.ofReal
        (underdampedGibbsDensity hmcHarmonicPotential 1 (Real.sqrt 2) p))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr <| by
        rw [show (fun p : PhaseSpace (Fin 2) ↦ ENNReal.ofReal
            (underdampedGibbsDensity hmcHarmonicPotential 1 (Real.sqrt 2) p)) =
            fun p ↦ ‖underdampedGibbsDensity hmcHarmonicPotential 1 (Real.sqrt 2) p‖ₑ from
          funext fun p ↦ (Real.eNorm_eq_ofReal (underdampedGibbsDensity_nonneg _ 1 _ p)).symm]
        exact (integrable_underdampedGibbsDensity (ι := Fin 2) hκ hσ hint).2.ne
    have hπS : 0 < π.real S := by
      rw [measureReal_def]; refine ENNReal.toReal_pos ?_ (measure_ne_top π S)
      dsimp only [π]; rw [underdampedGibbsMeasure_apply _ _ _ hS_o.measurableSet]
      exact (ENNReal.mul_pos hZ_ne0 hlint_pos.ne').ne'
    have hSi : ∫ u in S, φ₀ u ∂π = π.real S := by
      rw [setIntegral_congr_fun hS_o.measurableSet (fun _ hu ↦ min_eq_left hu.le),
        setIntegral_const, smul_eq_mul, mul_one]
    have hle_i := setIntegral_le_integral (s := S) (hφ₀_b.integrable π)
      (Eventually.of_forall hφ₀_nn)
    rw [measureEval_apply]; linarith
  have hφ₀_u₁ : φ₀ u₁ = 0 := by simp [φ₀]
  exact ⟨φ₀, hφ₀_bl, by linarith, fun hA1 hA3 hA4 hA5 hmarg0 ↦ by
    have := diracInit_assumptionA5_forces_pointEval u₁ hA1 hA3 hA4 hA5 hmarg0 φ₀ hφ₀_bl
    linarith⟩

end CrossLevelRepair

end Papers.arxiv_2206_07202
