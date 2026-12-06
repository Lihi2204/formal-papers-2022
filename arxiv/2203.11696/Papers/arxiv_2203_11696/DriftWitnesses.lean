module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_11696.DriftAsymptotics
public import Papers.arxiv_2203_11696.DriftExtraction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2203_11696.BasicExactExtraction

/-!
# Non-Degenerate Non-Vacuity Witnesses for Bundled Drift Extraction and Residual Theorems

Constructs explicit non-degenerate ($q_0 > 0$, $\delta > 0$, $\epsilon > 0$) parameter and
trajectory witnesses satisfying every hypothesis of the four bundled-hypothesis drift theorems
`drift_corollary_extractL_riccati_isBigO_delta`, `drift_corollary_extractL_riccati_on_horizon`,
`drift_corollary_extractL_full_loop_bound`, and
`drift_first_order_implicit_law_full_loop_residual_bound` from Metsch, Neuhauser, Jouffroy,
Laleg-Kirati, and Reger (`arXiv:2203.11696v1`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2203_11696.drift_corollary_extractL_riccati_isBigO_delta_witness`
- `Papers.arxiv_2203_11696.drift_corollary_extractL_riccati_on_horizon_witness`
- `Papers.arxiv_2203_11696.drift_corollary_extractL_full_loop_bound_witness`
- `Papers.arxiv_2203_11696.drift_first_order_implicit_law_full_loop_residual_bound_witness`
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Private Auxiliary Lemmas -/

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private theorem linearDitherSolution_sin_eq_basicBernoulliZ (ε : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (z₀_init t : ℝ) :
    linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t =
      basicBernoulliZ ε 1 ω z₀_init t := by
  symm
  have hode : ∀ s : ℝ, deriv (basicBernoulliZ ε 1 ω z₀_init) s -
      2 * ε * Real.sin (ω * s) ^ 2 * basicBernoulliZ ε 1 ω z₀_init s = Real.sin (ω * s) := by
    intro s
    rw [(hasDerivAt_basicBernoulliZ ε 1 hω z₀_init s).deriv]
    have hcos : Real.cos (2 * ω * s) = 1 - 2 * Real.sin (ω * s) ^ 2 := by
      rw [show 2 * ω * s = 2 * (ω * s) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (ω * s)]
    rw [hcos]
    ring
  have heq := eq_linearDitherSolution_of_ode ε hω (by fun_prop)
    (fun s ↦ (hasDerivAt_basicBernoulliZ ε 1 hω z₀_init s).differentiableAt) hode t
  rwa [basicBernoulliZ_zero] at heq

private theorem driftExtractL_denom_eq_neg_mul {A h₀ h₁ h₂ : ℝ} (hA : A ≠ 0) :
    -h₂ + (1 + A) * h₁ - A * h₀ = -A * (h₀ - (1 + A⁻¹) * h₁ + A⁻¹ * h₂) := by
  field_simp [hA]
  ring

private theorem bernoulli_samples_and_denom_ne_zero {ε ω z₀_init t : ℝ} (L : ℝ)
    (hε : 0 < ε) (hω : 0 < ω) (ht : 0 ≤ t)
    (hC : 1 / ε * Real.exp (ε / (2 * ω)) < z₀_init) :
    let T : ℝ := 2 * Real.pi / ω
    let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
    (∀ s : ℝ, 0 ≤ s → 0 < z₀ s) ∧
      z₀ t ≠ 0 ∧ z₀ (t + T) ≠ 0 ∧ z₀ (t + 2 * T) ≠ 0 ∧
      (-(L + (z₀ (t + 2 * T))⁻¹) + (1 + Real.exp (ε * T)) * (L + (z₀ (t + T))⁻¹) -
          Real.exp (ε * T) * (L + (z₀ t)⁻¹) ≠ 0) := by
  intro T z₀
  have hC' : 1 / ε * Real.exp (ε * 1 / (2 * ω)) < z₀_init := by simpa using hC
  have hz_pos : ∀ s : ℝ, 0 ≤ s → 0 < z₀ s := fun s hs ↦ by
    dsimp [z₀]
    rw [linearDitherSolution_sin_eq_basicBernoulliZ ε hω.ne' z₀_init s, basicBernoulliZ_def]
    exact div_pos (basicDenom_pos_of_large_C hε one_pos hω hC' hs) (basicIntFactor_pos ε 1 ω s)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hz0 : z₀ t ≠ 0 := (hz_pos t ht).ne'
  have hz1 : z₀ (t + T) ≠ 0 := (hz_pos (t + T) (by linarith)).ne'
  have hz2 : z₀ (t + 2 * T) ≠ 0 := (hz_pos (t + 2 * T) (by linarith)).ne'
  have htildeC_pos : 0 < basicTildeC ε 1 ω z₀_init :=
    basicTildeC_pos_of_large_C hε one_pos hω hC'
  let θ : ℝ := basicTheta ε 1 ω
  have hθ_lt : θ < 1 := basicTheta_lt_one (div_pos (mul_pos hε one_pos) hω)
  have hθ_pos : 0 < θ := basicTheta_pos ε 1 ω
  have hθ1 : θ ≠ 1 := hθ_lt.ne
  have hθ_neg1 : θ ≠ -1 := by linarith
  have hden0 : basicTildeC ε 1 ω z₀_init + basicScaledPart ε 1 ω z₀_init t ≠ 0 := by
    rw [← basicDenom_decomp]
    exact (basicDenom_pos_of_large_C hε one_pos hω hC' ht).ne'
  have hden1 : basicTildeC ε 1 ω z₀_init + θ * basicScaledPart ε 1 ω z₀_init t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε 1 hω.ne' hθ1 z₀_init t 1
    push_cast at h
    simp only [one_mul, pow_one] at h
    rw [← h]
    exact (basicDenom_pos_of_large_C hε one_pos hω hC' (by dsimp [T] at hT_pos; linarith)).ne'
  have hden2 : basicTildeC ε 1 ω z₀_init + θ ^ 2 * basicScaledPart ε 1 ω z₀_init t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε 1 hω.ne' hθ1 z₀_init t 2
    push_cast at h
    rw [← h]
    exact (basicDenom_pos_of_large_C hε one_pos hω hC' (by dsimp [T] at hT_pos; linarith)).ne'
  have hsol : ∀ k : ℕ, L + (z₀ (t + (k : ℝ) * T))⁻¹ =
      basicFirstOrderSol ε 1 ω L z₀_init (t + (k : ℝ) * T) := fun k ↦ by
    dsimp [z₀]
    rw [linearDitherSolution_sin_eq_basicBernoulliZ ε hω.ne' z₀_init _,
      basicBernoulliZ_def, inv_div, basicFirstOrderSol_def]
  have hs0 : L + (z₀ t)⁻¹ = L + basicIntFactor ε 1 ω t /
      (basicTildeC ε 1 ω z₀_init + basicScaledPart ε 1 ω z₀_init t) := by
    have h := hsol 0
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    rw [h]
    simpa [T] using basicFirstOrderSol_shift ε 1 ω L z₀_init t hω.ne' hθ1 0
  have hs1 : L + (z₀ (t + T))⁻¹ = L + θ * basicIntFactor ε 1 ω t /
      (basicTildeC ε 1 ω z₀_init + θ * basicScaledPart ε 1 ω z₀_init t) := by
    have h := hsol 1
    simp only [Nat.cast_one, one_mul] at h
    rw [h]
    simpa [T, θ] using basicFirstOrderSol_shift ε 1 ω L z₀_init t hω.ne' hθ1 1
  have hs2 : L + (z₀ (t + 2 * T))⁻¹ = L + θ ^ 2 * basicIntFactor ε 1 ω t /
      (basicTildeC ε 1 ω z₀_init + θ ^ 2 * basicScaledPart ε 1 ω z₀_init t) := by
    have h := hsol 2
    push_cast at h
    rw [h]
    simpa [T, θ] using basicFirstOrderSol_shift ε 1 ω L z₀_init t hω.ne' hθ1 2
  have hbasic_ne : (L + (z₀ t)⁻¹) - (1 + θ) * (L + (z₀ (t + T))⁻¹) +
      θ * (L + (z₀ (t + 2 * T))⁻¹) ≠ 0 := by
    rw [hs0, hs1, hs2]
    exact basicExtractL_denom_ne_zero L (basicIntFactor_ne_zero ε 1 ω t)
      htildeC_pos.ne' hθ1 hθ_neg1 hden0 hden1 hden2
  let A : ℝ := Real.exp (ε * T)
  have hA_ne : A ≠ 0 := Real.exp_ne_zero _
  have hθ_eq : θ = A⁻¹ := by
    dsimp [θ, A, T]
    rw [basicTheta_def, ← Real.exp_neg]
    congr 1
    ring
  have hdenom : -(L + (z₀ (t + 2 * T))⁻¹) + (1 + A) * (L + (z₀ (t + T))⁻¹) -
      A * (L + (z₀ t)⁻¹) ≠ 0 := by
    rw [driftExtractL_denom_eq_neg_mul hA_ne, ← hθ_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hA_ne) hbasic_ne
  exact ⟨hz_pos, hz0, hz1, hz2, hdenom⟩

private theorem continuous_sup_on_Icc {f : ℝ → ℝ} (hf : Continuous f) (Tmax : ℝ) :
    ∃ M ≥ 0, ∀ s ∈ Set.Icc 0 Tmax, |f s| ≤ M := by
  obtain ⟨M_raw, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 Tmax) hf.continuousOn
  exact ⟨max M_raw 0, le_max_right _ _, fun s hs ↦ by
    have h := hM_raw s hs
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)⟩

private theorem bernoulli_close_to_z0 {ω c₀ Tmax : ℝ} (hω : 0 < ω) (hT : 0 ≤ Tmax) :
    ∃ KB ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc 0 Tmax,
      |basicBernoulliZ ε 1 ω c₀ s - basicZ0 1 ω c₀ s| ≤ KB * ε := by
  obtain ⟨CB, hCB_nn, hCB_bd⟩ := basicBernoulliZ_expansion_bound one_pos hω c₀ hT
  obtain ⟨M1, hM1_nn, hM1⟩ := continuous_sup_on_Icc (continuous_basicZ1 1 ω c₀) Tmax
  obtain ⟨MB2, hMB2_nn, hMB2⟩ := continuous_sup_on_Icc (continuous_basicZB2 1 ω c₀) Tmax
  refine ⟨CB + M1 + MB2, by positivity, fun ε hε s hs ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le : ε ≤ 1 := hε.2
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
  have hrb := hCB_bd ε hε s hs
  have hid : basicBernoulliZ ε 1 ω c₀ s - basicZ0 1 ω c₀ s =
      (basicBernoulliZ ε 1 ω c₀ s -
        (basicZ0 1 ω c₀ s + ε * basicZ1 1 ω c₀ s + ε ^ 2 * basicZB2 1 ω c₀ s)) +
      ε * basicZ1 1 ω c₀ s + ε ^ 2 * basicZB2 1 ω c₀ s := by ring
  rw [hid]
  have h1 : |ε * basicZ1 1 ω c₀ s| ≤ M1 * ε := by
    rw [abs_mul, abs_of_pos hε_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM1 s hs) hε_pos.le
  have h2 : |ε ^ 2 * basicZB2 1 ω c₀ s| ≤ MB2 * ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul hε2 (hMB2 s hs) (abs_nonneg _) hε_pos.le).trans_eq (mul_comm _ _)
  have h3 : |basicBernoulliZ ε 1 ω c₀ s -
      (basicZ0 1 ω c₀ s + ε * basicZ1 1 ω c₀ s + ε ^ 2 * basicZB2 1 ω c₀ s)| ≤ CB * ε :=
    hrb.trans (mul_le_mul_of_nonneg_left hε3 hCB_nn)
  have htri1 := (abs_add_le _ _).trans (add_le_add h3 h1)
  exact ((abs_add_le _ _).trans (add_le_add htri1 h2)).trans_eq (by ring)

private theorem drift_signed_basicZ0_bounds {ω y₀ : ℝ} (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    0 < m_z ∧ ∀ s : ℝ, m_z ≤ |basicZ0 1 ω c₀ s| ∧ |basicZ0 1 ω c₀ s| ≤ |c₀| + 2 / ω := by
  intro c₀ m_z
  have h2ω : 0 < 2 / ω := by positivity
  have hc₀_sign : 0 < c₀ ∨ c₀ + 2 / ω < 0 := by
    rcases hy₀ with hy_pos | ⟨hy_lo, hy_neg⟩
    · exact Or.inl (inv_pos.mpr hy_pos)
    · refine Or.inr ?_
      have hlt : (ω / 2)⁻¹ < (-y₀)⁻¹ := inv_strictAnti₀ (neg_pos.mpr hy_neg) (by linarith)
      rw [inv_div, inv_neg] at hlt
      change 2 / ω < -c₀ at hlt
      linarith
  have hc₀_ne : c₀ ≠ 0 := by rcases hc₀_sign with h | h <;> linarith
  have hsum_ne : c₀ + 2 / ω ≠ 0 := by rcases hc₀_sign with h | h <;> linarith
  refine ⟨lt_min (abs_pos.mpr hc₀_ne) (abs_pos.mpr hsum_ne), fun s ↦ ?_⟩
  have h1 := Real.neg_one_le_cos (ω * s)
  have h2 := Real.cos_le_one (ω * s)
  have hz_eq : basicZ0 1 ω c₀ s = c₀ + (1 - Real.cos (ω * s)) / ω := by
    rw [basicZ0_def]
    ring
  have hosc_nn : 0 ≤ (1 - Real.cos (ω * s)) / ω := div_nonneg (by linarith) hω.le
  have hosc_le : (1 - Real.cos (ω * s)) / ω ≤ 2 / ω :=
    div_le_div_of_nonneg_right (by linarith) hω.le
  rw [hz_eq]
  rcases hc₀_sign with hc₀_pos | hc₀_hi
  · have hz_pos : 0 < c₀ + (1 - Real.cos (ω * s)) / ω := by linarith
    refine ⟨(min_le_left _ _).trans ?_, ?_⟩
    · rw [abs_of_pos hc₀_pos, abs_of_pos hz_pos]
      linarith
    · rw [abs_of_pos hz_pos, abs_of_pos hc₀_pos]
      linarith
  · have hc₀_neg : c₀ < 0 := by linarith
    have hz_neg : c₀ + (1 - Real.cos (ω * s)) / ω < 0 := by linarith
    refine ⟨(min_le_right _ _).trans ?_, ?_⟩
    · rw [abs_of_neg hc₀_hi, abs_of_neg hz_neg]
      linarith
    · rw [abs_of_neg hz_neg, abs_of_neg hc₀_neg]
      linarith

/-! ### Witness 1: Fixed-$\epsilon$ $\mathcal{O}(\delta)$ Corollary III.3 Riccati Extraction -/

/-- Non-degenerate ($q_0 > 0, \epsilon > 0$) non-vacuity witness for
`drift_corollary_extractL_riccati_isBigO_delta` at $L = 0, \omega = 1, t = 0, q_0 = 1, \epsilon = 1,
z_{0,\mathrm{init}} = e + 1$. -/
theorem drift_corollary_extractL_riccati_isBigO_delta_witness :
    ∃ L ε ω q₀ z₀_init t : ℝ, 0 < ε ∧ 0 < ω ∧ 0 < q₀ ∧ 0 ≤ t ∧
      linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0 ∧
      linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
        (t + 2 * Real.pi / ω) ≠ 0 ∧
      linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
        (t + 2 * (2 * Real.pi / ω)) ≠ 0 ∧
      (-(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω)))⁻¹) +
          (1 + Real.exp (ε * (2 * Real.pi / ω))) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * Real.pi / ω))⁻¹) -
          Real.exp (ε * (2 * Real.pi / ω)) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0) ∧
      ∃ z : ℝ → ℝ → ℝ,
        (∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          IsDriftRiccatiSolOn ε ω q₀ δ (t + 2 * (2 * Real.pi / ω)) (z δ) ∧
            z δ 0 = z₀_init) ∧
        (fun δ : ℝ ↦ driftExtractL (Real.exp (ε * (2 * Real.pi / ω)))
            (L + (z δ t)⁻¹) (L + (z δ (t + 2 * Real.pi / ω))⁻¹)
            (L + (z δ (t + 2 * (2 * Real.pi / ω)))⁻¹) - L)
          =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  let L : ℝ := 0
  let ε : ℝ := 1
  let ω : ℝ := 1
  let q₀ : ℝ := 1
  let z₀_init : ℝ := Real.exp 1 + 1
  let t : ℝ := 0
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hω : 0 < ω := by dsimp [ω]; norm_num
  have hq₀ : 0 < q₀ := by dsimp [q₀]; norm_num
  have ht : 0 ≤ t := by dsimp [t]; norm_num
  have hC : 1 / ε * Real.exp (ε / (2 * ω)) < z₀_init := by
    dsimp [ε, ω, z₀_init]
    have hexp : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  obtain ⟨_, hz₀, hz₁, hz₂, hdenom⟩ :=
    bernoulli_samples_and_denom_ne_zero L hε hω ht hC
  let Tmax : ℝ := t + 2 * (2 * Real.pi / ω)
  have hTmax : 0 ≤ Tmax := by dsimp [Tmax]; positivity
  obtain ⟨δ₀, hδ₀_pos, _, _, hex⟩ :=
    drift_riccati_exists_on_fixed_horizon ε ω q₀ z₀_init Tmax hω.ne' hTmax
  classical
  let z : ℝ → ℝ → ℝ := fun δ ↦
    if h : ∃ z_ex : ℝ → ℝ, IsDriftRiccatiSolOn ε ω q₀ δ Tmax z_ex ∧ z_ex 0 = z₀_init then
      h.choose
    else fun _ ↦ z₀_init
  have hz_ev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      IsDriftRiccatiSolOn ε ω q₀ δ Tmax (z δ) ∧ z δ 0 = z₀_init := by
    filter_upwards [Ioc_mem_nhdsGT hδ₀_pos] with δ hδ_ioc
    obtain ⟨z_ex, hz_ex_sol, hz_ex_init, _⟩ := hex δ ⟨hδ_ioc.1.le, hδ_ioc.2⟩
    have hex_d : ∃ z_ex : ℝ → ℝ, IsDriftRiccatiSolOn ε ω q₀ δ Tmax z_ex ∧ z_ex 0 = z₀_init :=
      ⟨z_ex, hz_ex_sol, hz_ex_init⟩
    have hz_eq : z δ = hex_d.choose := by dsimp [z]; exact dite_eq_left hex_d
    rw [hz_eq]
    exact hex_d.choose_spec
  have hbigO := drift_corollary_extractL_riccati_isBigO_delta L ε ω q₀ z₀_init t
    hε.ne' hω ht hz₀ hz₁ hz₂ hdenom hz_ev
  exact ⟨L, ε, ω, q₀, z₀_init, t, hε, hω, hq₀, ht, hz₀, hz₁, hz₂, hdenom, z, hz_ev, hbigO⟩

/-! ### Witness 2: Convergence-Horizon Corollary III.3 Riccati Extraction -/

/-- Non-degenerate ($0 < \epsilon < \delta$, $q_0 > 0$) non-vacuity witness for
`drift_corollary_extractL_riccati_on_horizon` at $L = 0, \omega = 1, t = 0, \delta = \frac{1}{32},
\epsilon = \frac{1}{64}, z_{0,\mathrm{init}} = 64 e + 1$ with $q_0 > 0$ sufficiently small. -/
theorem drift_corollary_extractL_riccati_on_horizon_witness :
    ∃ L ε ω q₀ δ z₀_init t : ℝ, 0 < ε ∧ ε < δ ∧ 0 < ω ∧ 0 < q₀ ∧ 0 ≤ t ∧
      t + 2 * (2 * Real.pi / ω) ≤ driftHorizon δ ∧
      driftGamma ε ω q₀ δ z₀_init < 1 ∧
      linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0 ∧
      linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
        (t + 2 * Real.pi / ω) ≠ 0 ∧
      linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
        (t + 2 * (2 * Real.pi / ω)) ≠ 0 ∧
      (-(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω)))⁻¹) +
          (1 + Real.exp (ε * (2 * Real.pi / ω))) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * Real.pi / ω))⁻¹) -
          Real.exp (ε * (2 * Real.pi / ω)) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0) ∧
      (4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ ≤
        min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
          (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * Real.pi / ω)|
            |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * (2 * Real.pi / ω))|) / 2) ∧
      ((1 + |1 + Real.exp (ε * (2 * Real.pi / ω))| +
          |Real.exp (ε * (2 * Real.pi / ω))|) *
        ((2 / (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
          (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * Real.pi / ω)|
            |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * (2 * Real.pi / ω))|)) ^ 2) *
          (4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ)) ≤
        |-(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * (2 * Real.pi / ω)))⁻¹) +
            (1 + Real.exp (ε * (2 * Real.pi / ω))) *
              (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * Real.pi / ω))⁻¹) -
            Real.exp (ε * (2 * Real.pi / ω)) *
              (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹)| / 2) ∧
      ∃ z : ℝ → ℝ,
        IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z ∧ z 0 = z₀_init ∧
        |driftExtractL (Real.exp (ε * (2 * Real.pi / ω))) (L + (z t)⁻¹)
            (L + (z (t + 2 * Real.pi / ω))⁻¹)
            (L + (z (t + 2 * (2 * Real.pi / ω)))⁻¹) - L| ≤
          driftExtractLLipConst L (Real.exp (ε * (2 * Real.pi / ω)))
              (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹)
              (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * Real.pi / ω))⁻¹)
              (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * (2 * Real.pi / ω)))⁻¹) *
            ((2 / (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
              (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                  (t + 2 * Real.pi / ω)|
                |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                  (t + 2 * (2 * Real.pi / ω))|)) ^ 2) *
              (4 * driftRecursionConst ε ω q₀ δ *
                driftAlphaZero ε ω δ z₀_init ^ 2 * δ)) := by
  let L : ℝ := 0
  let ε : ℝ := 1 / 64
  let ω : ℝ := 1
  let δ : ℝ := 1 / 32
  let z₀_init : ℝ := 64 * Real.exp 1 + 1
  let t : ℝ := 0
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hεδ : ε < δ := by dsimp [ε, δ]; norm_num
  have hω : 0 < ω := by dsimp [ω]; norm_num
  have ht : 0 ≤ t := by dsimp [t]; norm_num
  have ht1 : t + 2 * (2 * Real.pi / ω) ≤ driftHorizon δ := by
    rw [driftHorizon_def]
    dsimp [t, ω, δ]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hC : 1 / ε * Real.exp (ε / (2 * ω)) < z₀_init := by
    dsimp [ε, ω, z₀_init]
    have hexp : Real.exp (1 / 64 / (2 * 1) : ℝ) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith
  obtain ⟨_, hz₀, hz₁, hz₂, hdenom⟩ :=
    bernoulli_samples_and_denom_ne_zero L hε hω ht hC
  let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
  let mz : ℝ := min |z₀ t| (min |z₀ (t + 2 * Real.pi / ω)| |z₀ (t + 2 * (2 * Real.pi / ω))|)
  have hmz_pos : 0 < mz := lt_min (abs_pos.mpr hz₀)
    (lt_min (abs_pos.mpr hz₁) (abs_pos.mpr hz₂))
  let D₀ : ℝ := -(L + (z₀ (t + 2 * (2 * Real.pi / ω)))⁻¹) +
    (1 + Real.exp (ε * (2 * Real.pi / ω))) * (L + (z₀ (t + 2 * Real.pi / ω))⁻¹) -
    Real.exp (ε * (2 * Real.pi / ω)) * (L + (z₀ t)⁻¹)
  have hD₀_pos : 0 < |D₀| := abs_pos.mpr hdenom
  let Mcoeff : ℝ := 1 + |1 + Real.exp (ε * (2 * Real.pi / ω))| +
    |Real.exp (ε * (2 * Real.pi / ω))|
  have hMcoeff_pos : 0 < Mcoeff := by dsimp [Mcoeff]; positivity
  let G_base : ℝ := 24 * Real.exp (2 * ε / ω) * (|z₀_init| + 1 / δ)
  have hG_pos : 0 < G_base := by dsimp [G_base]; positivity
  let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; rw [driftAlphaZero_def, driftHorizon_def]; positivity
  let R_base : ℝ := 4 * (4 * (Real.exp 1 * δ)⁻¹ * Real.exp (ε / ω)) * α₀ ^ 2 * δ
  have hR_pos : 0 < R_base := by dsimp [R_base]; positivity
  let q₀ : ℝ := min (1 / (2 * G_base))
    (min (mz / (2 * (R_base + 1))) (|D₀| / (2 * (Mcoeff * (2 / mz ^ 2) * R_base + 1))))
  have hq₀ : 0 < q₀ := by
    dsimp [q₀]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hΓ : driftGamma ε ω q₀ δ z₀_init < 1 := by
    rw [driftGamma_def, abs_of_pos hq₀]
    have hq_le : q₀ ≤ 1 / (2 * G_base) := min_le_left _ _
    have hmul : G_base * q₀ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hq_le hG_pos.le).trans_eq (by field_simp [hG_pos.ne'])
    have heq : 24 * Real.exp (2 * ε / ω) * q₀ * (|z₀_init| + 1 / δ) = G_base * q₀ := by
      dsimp [G_base]; ring
    linarith
  have hR_eq : 4 * driftRecursionConst ε ω q₀ δ * α₀ ^ 2 * δ = R_base * q₀ := by
    rw [driftRecursionConst_def, abs_of_pos hq₀]
    dsimp [R_base]; ring
  have hsmall_z : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ ≤
      mz / 2 := by
    change 4 * driftRecursionConst ε ω q₀ δ * α₀ ^ 2 * δ ≤ mz / 2
    rw [hR_eq]
    have hq_le : q₀ ≤ mz / (2 * (R_base + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ R_base + 1)
    have hcancel : (R_base + 1) * (mz / (2 * (R_base + 1))) = mz / 2 := by
      have hne : R_base + 1 ≠ 0 := by positivity
      field_simp [hne]
    nlinarith
  have hsmall_ext : Mcoeff * ((2 / mz ^ 2) *
      (4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ)) ≤
      |D₀| / 2 := by
    change Mcoeff * ((2 / mz ^ 2) * (4 * driftRecursionConst ε ω q₀ δ * α₀ ^ 2 * δ)) ≤ |D₀| / 2
    rw [hR_eq]
    have hq_le : q₀ ≤ |D₀| / (2 * (Mcoeff * (2 / mz ^ 2) * R_base + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hq_le
      (by positivity : (0 : ℝ) ≤ Mcoeff * (2 / mz ^ 2) * R_base + 1)
    have hcancel : (Mcoeff * (2 / mz ^ 2) * R_base + 1) *
        (|D₀| / (2 * (Mcoeff * (2 / mz ^ 2) * R_base + 1))) = |D₀| / 2 := by
      have hne : Mcoeff * (2 / mz ^ 2) * R_base + 1 ≠ 0 := by positivity
      field_simp [hne]
    nlinarith [mul_pos hMcoeff_pos (by positivity : 0 < 2 / mz ^ 2)]
  obtain ⟨hZ0, hZsol⟩ := drift_perturbSeries_solves_riccati hε hεδ hω hΓ
  let z : ℝ → ℝ := fun s ↦ ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n
  have hcor := drift_corollary_extractL_riccati_on_horizon L hε hεδ hω hΓ hZsol hZ0 ht ht1
    hz₀ hz₁ hz₂ hdenom hsmall_z hsmall_ext
  exact ⟨L, ε, ω, q₀, δ, z₀_init, t, hε, hεδ, hω, hq₀, ht, ht1, hΓ, hz₀, hz₁, hz₂,
    hdenom, hsmall_z, hsmall_ext, z, hZsol, hZ0, hcor⟩

/-! ### Witness 3: Full Drift-Modified Loop Extraction Error Bound -/

private theorem bernoulli_full_loop_denom_lower_bound {ε c₀ : ℝ}
    (hε : 0 < ε) (hε_small : ε * (2 * Real.pi) ≤ 1 / 2) (hc₀ : 0 < c₀)
    (hz1_hi : basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) ≤ 2 * c₀)
    (hz2_hi : basicBernoulliZ ε 1 1 c₀ (2 * (2 * Real.pi)) ≤ 2 * c₀)
    (hd0_lo : (2 * Real.pi * (c₀ + 1)) / 2 ≤
      (basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) - basicBernoulliZ ε 1 1 c₀ 0) / ε) :
    let T : ℝ := 2 * Real.pi
    let A : ℝ := Real.exp (ε * T)
    let z₀ : ℝ → ℝ := linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u))
    let c₁ : ℝ := T * (c₀ + 1)
    let D_drift : ℝ := -((z₀ (2 * T))⁻¹) + (1 + A) * ((z₀ T)⁻¹) - A * ((z₀ 0)⁻¹)
    z₀ 0 ≠ 0 ∧ z₀ T ≠ 0 ∧ z₀ (2 * T) ≠ 0 ∧
      c₁ ^ 2 / (8 * c₀ ^ 3) * ε ^ 2 ≤ |D_drift| ∧ D_drift ≠ 0 := by
  intro T A z₀ c₁ D_drift
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hθ_bd := basicTheta_small_eps_bounds hε one_pos one_pos (by linarith)
  let θ : ℝ := basicTheta ε 1 1
  change 1 / 2 ≤ θ ∧ θ < 1 ∧ 1 - θ ≤ 1 * (2 * Real.pi / 1) * ε ∧
    1 * (2 * Real.pi / 1) * ε / 2 ≤ 1 - θ ∧ 1 < θ⁻¹ ∧ θ⁻¹ ≤ 2 ∧
    θ⁻¹ - 1 ≤ 2 * 1 * (2 * Real.pi / 1) * ε at hθ_bd
  obtain ⟨hθ_half, hθ_lt, _, _, hθinv_gt1, _, _⟩ := hθ_bd
  have hθ_pos : 0 < θ := by linarith
  have hθ_ne1 : θ ≠ 1 := hθ_lt.ne
  have hzB_eq : ∀ s : ℝ, z₀ s = basicBernoulliZ ε 1 1 c₀ s := fun s ↦
    linearDitherSolution_sin_eq_basicBernoulliZ ε one_ne_zero c₀ s
  have hzB0 : basicBernoulliZ ε 1 1 c₀ 0 = c₀ := basicBernoulliZ_zero ε 1 1 c₀
  let d₀ : ℝ := basicBernoulliZ ε 1 1 c₀ T - basicBernoulliZ ε 1 1 c₀ 0
  let d₁ : ℝ := basicBernoulliZ ε 1 1 c₀ (2 * T) - basicBernoulliZ ε 1 1 c₀ T
  have hrel := basicBernoulliZ_diff_rel ε 1 one_ne_zero hθ_ne1 c₀ 0
  simp only [div_one, zero_add] at hrel
  have hd_rel : d₀ - θ * d₁ = 0 ∧ d₁ = θ⁻¹ * d₀ := ⟨hrel.1, hrel.2.1⟩
  have hd0_ge : c₁ / 2 * ε ≤ d₀ := by
    have hmul := mul_le_mul_of_nonneg_right hd0_lo hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    exact hmul
  have hd0_pos : 0 < d₀ := lt_of_lt_of_le (by positivity) hd0_ge
  have hd1_ge : c₁ / 2 * ε ≤ d₁ := by
    rw [hd_rel.2]
    nlinarith [hθinv_gt1, hd0_pos]
  have hd1_pos : 0 < d₁ := lt_of_lt_of_le (by positivity) hd1_ge
  have hzB0_pos : 0 < basicBernoulliZ ε 1 1 c₀ 0 := by rwa [hzB0]
  have hzB1_pos : 0 < basicBernoulliZ ε 1 1 c₀ T := by
    have h : basicBernoulliZ ε 1 1 c₀ T = basicBernoulliZ ε 1 1 c₀ 0 + d₀ := by
      dsimp [d₀]; ring
    rw [h]; linarith
  have hzB2_pos : 0 < basicBernoulliZ ε 1 1 c₀ (2 * T) := by
    have h : basicBernoulliZ ε 1 1 c₀ (2 * T) = basicBernoulliZ ε 1 1 c₀ T + d₁ := by
      dsimp [d₁]; ring
    rw [h]; linarith
  have hz0_ne : z₀ 0 ≠ 0 := by rw [hzB_eq]; exact hzB0_pos.ne'
  have hz1_ne : z₀ T ≠ 0 := by rw [hzB_eq]; exact hzB1_pos.ne'
  have hz2_ne : z₀ (2 * T) ≠ 0 := by rw [hzB_eq]; exact hzB2_pos.ne'
  have hA_ne : A ≠ 0 := Real.exp_ne_zero _
  have hA_ge1 : 1 ≤ A := Real.one_le_exp (by positivity)
  have hθ_eq : θ = A⁻¹ := by
    dsimp [θ, A, T]; rw [basicTheta_def, ← Real.exp_neg]; congr 1; ring
  have hD_alg : (basicBernoulliZ ε 1 1 c₀ 0)⁻¹ - (1 + θ) * (basicBernoulliZ ε 1 1 c₀ T)⁻¹ +
      θ * (basicBernoulliZ ε 1 1 c₀ (2 * T))⁻¹ =
      ((d₀ + d₁) * d₀) / (basicBernoulliZ ε 1 1 c₀ 0 * basicBernoulliZ ε 1 1 c₀ T *
        basicBernoulliZ ε 1 1 c₀ (2 * T)) := by
    have h1 : (basicBernoulliZ ε 1 1 c₀ 0)⁻¹ - (1 + θ) * (basicBernoulliZ ε 1 1 c₀ T)⁻¹ +
        θ * (basicBernoulliZ ε 1 1 c₀ (2 * T))⁻¹ =
        ((d₀ + d₁) * d₀ + basicBernoulliZ ε 1 1 c₀ 0 * (d₀ - θ * d₁)) /
          (basicBernoulliZ ε 1 1 c₀ 0 * basicBernoulliZ ε 1 1 c₀ T *
            basicBernoulliZ ε 1 1 c₀ (2 * T)) := by
      have hb0 := hzB0_pos.ne'
      have hb1 := hzB1_pos.ne'
      have hb2 := hzB2_pos.ne'
      dsimp [d₀, d₁]
      field_simp
      ring
    rw [h1, hd_rel.1, mul_zero, add_zero]
  have hD_eq : D_drift = -A * (((d₀ + d₁) * d₀) / (basicBernoulliZ ε 1 1 c₀ 0 *
      basicBernoulliZ ε 1 1 c₀ T * basicBernoulliZ ε 1 1 c₀ (2 * T))) := by
    dsimp [D_drift]
    rw [hzB_eq 0, hzB_eq T, hzB_eq (2 * T)]
    have hneg := driftExtractL_denom_eq_neg_mul hA_ne (h₀ := (basicBernoulliZ ε 1 1 c₀ 0)⁻¹)
      (h₁ := (basicBernoulliZ ε 1 1 c₀ T)⁻¹) (h₂ := (basicBernoulliZ ε 1 1 c₀ (2 * T))⁻¹)
    rw [← hθ_eq] at hneg
    rw [hneg, hD_alg]
  have hprod_pos : 0 < basicBernoulliZ ε 1 1 c₀ 0 * basicBernoulliZ ε 1 1 c₀ T *
      basicBernoulliZ ε 1 1 c₀ (2 * T) := mul_pos (mul_pos hzB0_pos hzB1_pos) hzB2_pos
  have hprod_le : basicBernoulliZ ε 1 1 c₀ 0 * basicBernoulliZ ε 1 1 c₀ T *
      basicBernoulliZ ε 1 1 c₀ (2 * T) ≤ 4 * c₀ ^ 3 := by
    have h0le : basicBernoulliZ ε 1 1 c₀ 0 ≤ c₀ := hzB0.le
    calc basicBernoulliZ ε 1 1 c₀ 0 * basicBernoulliZ ε 1 1 c₀ T *
          basicBernoulliZ ε 1 1 c₀ (2 * T)
      _ ≤ c₀ * (2 * c₀) * (2 * c₀) :=
          mul_le_mul (mul_le_mul h0le hz1_hi hzB1_pos.le hc₀.le) hz2_hi hzB2_pos.le
            (by positivity)
      _ = 4 * c₀ ^ 3 := by ring
  have hnum_ge : (c₁ ^ 2 / 2) * ε ^ 2 ≤ (d₀ + d₁) * d₀ := by
    calc (c₁ ^ 2 / 2) * ε ^ 2 = (c₁ * ε) * (c₁ / 2 * ε) := by ring
      _ ≤ (d₀ + d₁) * d₀ := mul_le_mul (by linarith) hd0_ge (by positivity) (by positivity)
  have hD_abs : |D_drift| = A * ((d₀ + d₁) * d₀) / (basicBernoulliZ ε 1 1 c₀ 0 *
      basicBernoulliZ ε 1 1 c₀ T * basicBernoulliZ ε 1 1 c₀ (2 * T)) := by
    rw [hD_eq, mul_div_assoc', abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos (by linarith) hd0_pos), abs_of_pos hprod_pos]
  have hD_lo : c₁ ^ 2 / (8 * c₀ ^ 3) * ε ^ 2 ≤ |D_drift| := by
    rw [hD_abs]
    have h1 : (c₁ ^ 2 / 2) * ε ^ 2 ≤ A * ((d₀ + d₁) * d₀) :=
      hnum_ge.trans (le_mul_of_one_le_left (mul_nonneg (by linarith) hd0_pos.le) hA_ge1)
    calc c₁ ^ 2 / (8 * c₀ ^ 3) * ε ^ 2 = ((c₁ ^ 2 / 2) * ε ^ 2) / (4 * c₀ ^ 3) := by ring
      _ ≤ (A * ((d₀ + d₁) * d₀)) / (basicBernoulliZ ε 1 1 c₀ 0 * basicBernoulliZ ε 1 1 c₀ T *
          basicBernoulliZ ε 1 1 c₀ (2 * T)) :=
          div_le_div₀ (by positivity) h1 hprod_pos hprod_le
  have hD_ne : D_drift ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < c₁ ^ 2 / (8 * c₀ ^ 3) * ε ^ 2) hD_lo)
  exact ⟨hz0_ne, hz1_ne, hz2_ne, hD_lo, hD_ne⟩

private theorem witness3_choose_eps {ε₀_loop : ℝ} (hε₀_loop_pos : 0 < ε₀_loop) :
    let c₀ : ℝ := (50000 : ℝ)⁻¹
    let Tmax : ℝ := 2 * (2 * Real.pi)
    let M : ℝ := 2 + 3 * c₀ / 2
    let z_min : ℝ := c₀ / 2
    let c₁ : ℝ := 2 * Real.pi * (c₀ + 1)
    ∃ ε > 0, ε ≤ ε₀_loop ∧ ε ≤ 1 ∧ 2 * ε * Tmax ≤ 1 / 4 ∧
      ε * (2 * Real.pi) ≤ 1 / 2 ∧
      (∀ s ∈ Set.Icc 0 Tmax,
        3 * c₀ / 4 ≤ basicBernoulliZ ε 1 1 c₀ s ∧
          basicBernoulliZ ε 1 1 c₀ s ≤ 2 + 5 * c₀ / 4) ∧
      2 * Tmax * M ^ 2 * ε ≤ z_min / 2 ∧
      (linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) 0 ≠ 0 ∧
        linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) (2 * Real.pi) ≠ 0 ∧
        linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) (2 * (2 * Real.pi)) ≠ 0 ∧
        c₁ ^ 2 / (8 * c₀ ^ 3) * ε ^ 2 ≤
          |-((linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) (2 * (2 * Real.pi)))⁻¹) +
            (1 + Real.exp (ε * (2 * Real.pi))) *
              (linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) (2 * Real.pi))⁻¹ -
            Real.exp (ε * (2 * Real.pi)) *
              (linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) 0)⁻¹| ∧
        (-((linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) (2 * (2 * Real.pi)))⁻¹) +
          (1 + Real.exp (ε * (2 * Real.pi))) *
            (linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) (2 * Real.pi))⁻¹ -
          Real.exp (ε * (2 * Real.pi)) *
            (linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) 0)⁻¹ ≠ 0)) := by
  intro c₀ Tmax M z_min c₁
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; norm_num
  have hTmax_nn : 0 ≤ Tmax := by dsimp [Tmax]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hz_min_pos : 0 < z_min := by dsimp [z_min]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  obtain ⟨CB, hCB_nn, hCB_bd⟩ := basicBernoulliZ_expansion_bound one_pos one_pos c₀ hTmax_nn
  obtain ⟨M1, hM1_nn, hM1_bd⟩ := continuous_sup_on_Icc (continuous_basicZ1 1 1 c₀) Tmax
  obtain ⟨MB2, hMB2_nn, hMB2_bd⟩ := continuous_sup_on_Icc (continuous_basicZB2 1 1 c₀) Tmax
  let KB : ℝ := CB + M1 + MB2 + 1
  have hKB_pos : 0 < KB := by dsimp [KB]; positivity
  let ε : ℝ := min ε₀_loop (min 1 (min (1 / (8 * Tmax))
    (min (c₀ / (4 * KB)) (min (c₁ / (4 * (MB2 + CB + 1)))
      (z_min / (4 * Tmax * M ^ 2 + 1))))))
  have hε_pos : 0 < ε := lt_min hε₀_loop_pos (lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hε_le_loop : ε ≤ ε₀_loop := min_le_left _ _
  have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_ioc : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε_pos, hε_le_one⟩
  have hε_Tmax_le : ε ≤ 1 / (8 * Tmax) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_Tmax : 2 * ε * Tmax ≤ 1 / 4 := by
    have hmul : 8 * Tmax * ε ≤ 1 :=
      (mul_le_mul_of_nonneg_left hε_Tmax_le (by positivity)).trans_eq
        (by rw [mul_one_div, div_self (by positivity)])
    calc 2 * ε * Tmax = (8 * Tmax * ε) / 4 := by ring
      _ ≤ 1 / 4 := div_le_div_of_nonneg_right hmul (by norm_num)
  have hε_small : ε * (2 * Real.pi) ≤ 1 / 2 := by
    have hT_le : 2 * Real.pi ≤ Tmax := by dsimp [Tmax]; linarith [Real.pi_pos]
    nlinarith
  have hε_KB_le : ε ≤ c₀ / (4 * KB) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hKB_small : KB * ε ≤ c₀ / 4 := by
    have hmul : 4 * KB * ε ≤ c₀ :=
      (mul_le_mul_of_nonneg_left hε_KB_le (by positivity)).trans_eq
        (by field_simp [hKB_pos.ne'])
    calc KB * ε = (4 * KB * ε) / 4 := by ring
      _ ≤ c₀ / 4 := div_le_div_of_nonneg_right hmul (by norm_num)
  have hzB_diff : ∀ s ∈ Set.Icc 0 Tmax,
      |basicBernoulliZ ε 1 1 c₀ s - basicZ0 1 1 c₀ s| ≤ c₀ / 4 := fun s hs ↦ by
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε3 : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
    have hrb := hCB_bd ε hε_ioc s hs
    have h1 : |ε * basicZ1 1 1 c₀ s| ≤ M1 * ε := by
      rw [abs_mul, abs_of_pos hε_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM1_bd s hs) hε_pos.le
    have h2 : |ε ^ 2 * basicZB2 1 1 c₀ s| ≤ MB2 * ε := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul hε2 (hMB2_bd s hs) (abs_nonneg _) hε_pos.le).trans_eq (mul_comm _ _)
    have h3 : |basicBernoulliZ ε 1 1 c₀ s -
        (basicZ0 1 1 c₀ s + ε * basicZ1 1 1 c₀ s + ε ^ 2 * basicZB2 1 1 c₀ s)| ≤ CB * ε :=
      hrb.trans (mul_le_mul_of_nonneg_left hε3 hCB_nn)
    have hid : basicBernoulliZ ε 1 1 c₀ s - basicZ0 1 1 c₀ s =
        (basicBernoulliZ ε 1 1 c₀ s -
          (basicZ0 1 1 c₀ s + ε * basicZ1 1 1 c₀ s + ε ^ 2 * basicZB2 1 1 c₀ s)) +
        ε * basicZ1 1 1 c₀ s + ε ^ 2 * basicZB2 1 1 c₀ s := by ring
    have hbd : |basicBernoulliZ ε 1 1 c₀ s - basicZ0 1 1 c₀ s| ≤ KB * ε := by
      rw [hid]
      have hsum := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h1)) h2)
      refine hsum.trans ?_
      dsimp [KB]
      nlinarith [hε_pos]
    exact hbd.trans hKB_small
  have hzB_box : ∀ s ∈ Set.Icc 0 Tmax,
      3 * c₀ / 4 ≤ basicBernoulliZ ε 1 1 c₀ s ∧
        basicBernoulliZ ε 1 1 c₀ s ≤ 2 + 5 * c₀ / 4 := fun s hs ↦ by
    obtain ⟨hz0_lo, hz0_hi⟩ := basicZ0_bounds one_pos one_pos c₀ s
    rw [div_one, mul_one] at hz0_hi
    obtain ⟨hdiff_lo, hdiff_hi⟩ := abs_le.mp (hzB_diff s hs)
    constructor
    · exact (by ring : 3 * c₀ / 4 = c₀ + -(c₀ / 4)).trans_le
        ((add_le_add hz0_lo hdiff_lo).trans_eq (by ring))
    · exact (by ring : basicBernoulliZ ε 1 1 c₀ s =
          (basicBernoulliZ ε 1 1 c₀ s - basicZ0 1 1 c₀ s) + basicZ0 1 1 c₀ s).trans_le
        ((add_le_add hdiff_hi hz0_hi).trans_eq (by ring))
  have hz1_hi : basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) ≤ 2 * c₀ := by
    have hmem : 2 * Real.pi ∈ Set.Icc 0 Tmax :=
      ⟨by positivity, by dsimp [Tmax]; linarith [Real.pi_pos]⟩
    have hdiff := (abs_le.mp (hzB_diff (2 * Real.pi) hmem)).2
    have hz0_per : basicZ0 1 1 c₀ (2 * Real.pi) = c₀ := by
      simpa using basicZ0_add_period 1 one_ne_zero c₀ 0
    rw [hz0_per] at hdiff
    have hc_le : c₀ + c₀ / 4 ≤ 2 * c₀ := by dsimp [c₀]; norm_num
    exact (sub_le_iff_le_add'.mp hdiff).trans hc_le
  have hz2_hi : basicBernoulliZ ε 1 1 c₀ (2 * (2 * Real.pi)) ≤ 2 * c₀ := by
    have hmem : 2 * (2 * Real.pi) ∈ Set.Icc 0 Tmax := ⟨by positivity, by dsimp [Tmax]; rfl⟩
    have hdiff := (abs_le.mp (hzB_diff (2 * (2 * Real.pi)) hmem)).2
    have hz0_per : basicZ0 1 1 c₀ (2 * (2 * Real.pi)) = c₀ := by
      rw [show (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi / 1 by ring,
        basicZ0_add_period 1 one_ne_zero c₀ (2 * Real.pi)]
      simpa using basicZ0_add_period 1 one_ne_zero c₀ 0
    rw [hz0_per] at hdiff
    have hc_le : c₀ + c₀ / 4 ≤ 2 * c₀ := by dsimp [c₀]; norm_num
    exact (sub_le_iff_le_add'.mp hdiff).trans hc_le
  have hd0_lo : c₁ / 2 ≤
      (basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) - basicBernoulliZ ε 1 1 c₀ 0) / ε := by
    let RB0 := basicBernoulliZ ε 1 1 c₀ 0 - (basicZ0 1 1 c₀ 0 + ε * basicZ1 1 1 c₀ 0 +
      ε ^ 2 * basicZB2 1 1 c₀ 0)
    let RB1 := basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) - (basicZ0 1 1 c₀ (2 * Real.pi) +
      ε * basicZ1 1 1 c₀ (2 * Real.pi) + ε ^ 2 * basicZB2 1 1 c₀ (2 * Real.pi))
    have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Tmax := ⟨le_rfl, hTmax_nn⟩
    have hmem1 : 2 * Real.pi ∈ Set.Icc 0 Tmax :=
      ⟨by positivity, by dsimp [Tmax]; linarith [Real.pi_pos]⟩
    have hrb0 : |RB0| ≤ CB * ε ^ 3 := hCB_bd ε hε_ioc 0 hmem0
    have hrb1 : |RB1| ≤ CB * ε ^ 3 := hCB_bd ε hε_ioc (2 * Real.pi) hmem1
    have hz0_per : basicZ0 1 1 c₀ (2 * Real.pi) - basicZ0 1 1 c₀ 0 = 0 := by
      simpa using sub_eq_zero.mpr (basicZ0_add_period 1 one_ne_zero c₀ 0)
    have hz1_per : basicZ1 1 1 c₀ (2 * Real.pi) - basicZ1 1 1 c₀ 0 = c₁ := by
      simpa [c₁] using basicZ1_add_period 1 one_ne_zero c₀ 0
    have heq : (basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) - basicBernoulliZ ε 1 1 c₀ 0) / ε - c₁ =
        ε * (basicZB2 1 1 c₀ (2 * Real.pi) - basicZB2 1 1 c₀ 0) + (RB1 - RB0) / ε := by
      have hsub : basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) - basicBernoulliZ ε 1 1 c₀ 0 =
          (basicZ0 1 1 c₀ (2 * Real.pi) - basicZ0 1 1 c₀ 0) +
          ε * (basicZ1 1 1 c₀ (2 * Real.pi) - basicZ1 1 1 c₀ 0) +
          ε ^ 2 * (basicZB2 1 1 c₀ (2 * Real.pi) - basicZB2 1 1 c₀ 0) + (RB1 - RB0) := by
        dsimp [RB0, RB1]; ring
      rw [hz0_per, hz1_per, zero_add] at hsub
      rw [hsub]; field_simp [hε_pos.ne']; ring
    have h1 : |ε * (basicZB2 1 1 c₀ (2 * Real.pi) - basicZB2 1 1 c₀ 0)| ≤ 2 * MB2 * ε := by
      rw [abs_mul, abs_of_pos hε_pos]
      have hsub := (abs_sub _ _).trans (add_le_add (hMB2_bd (2 * Real.pi) hmem1) (hMB2_bd 0 hmem0))
      exact (mul_le_mul_of_nonneg_left hsub hε_pos.le).trans_eq (by ring)
    have h2 : |(RB1 - RB0) / ε| ≤ 2 * CB * ε := by
      rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
      have hsub : |RB1 - RB0| ≤ 2 * CB * ε ^ 3 :=
        (abs_sub _ _).trans ((add_le_add hrb1 hrb0).trans_eq (by ring))
      have hpow : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_pos_of_pos hε_pos]
      calc |RB1 - RB0| ≤ 2 * CB * ε ^ 3 := hsub
        _ ≤ 2 * CB * ε ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 2 * CB * ε * ε := by ring
    have herr : |(basicBernoulliZ ε 1 1 c₀ (2 * Real.pi) - basicBernoulliZ ε 1 1 c₀ 0) / ε - c₁| ≤
        (2 * MB2 + 2 * CB) * ε := by
      rw [heq]; exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hε_c1 : ε ≤ c₁ / (4 * (MB2 + CB + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hmul : 4 * (MB2 + CB + 1) * ε ≤ c₁ :=
      (mul_le_mul_of_nonneg_left hε_c1 (by positivity)).trans_eq
        (by field_simp [(by positivity : MB2 + CB + 1 ≠ 0)])
    have hsmall : (2 * MB2 + 2 * CB) * ε ≤ c₁ / 2 := by nlinarith [hε_pos]
    linarith [(abs_le.mp herr).1]
  have hε_zmin_le : ε ≤ z_min / (4 * Tmax * M ^ 2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hε_zmin : 2 * Tmax * M ^ 2 * ε ≤ z_min / 2 := by
    have hmul : (4 * Tmax * M ^ 2 + 1) * ε ≤ z_min :=
      (mul_le_mul_of_nonneg_left hε_zmin_le (by positivity)).trans_eq
        (by field_simp [(by positivity : 4 * Tmax * M ^ 2 + 1 ≠ 0)])
    have h1 : 4 * (Tmax * M ^ 2 * ε) ≤ (4 * Tmax * M ^ 2 + 1) * ε := by nlinarith [hε_pos]
    calc 2 * Tmax * M ^ 2 * ε = (4 * (Tmax * M ^ 2 * ε)) / 2 := by ring
      _ ≤ z_min / 2 := div_le_div_of_nonneg_right (h1.trans hmul) (by norm_num)
  have hden := bernoulli_full_loop_denom_lower_bound hε_pos hε_small hc₀_pos hz1_hi hz2_hi hd0_lo
  exact ⟨ε, hε_pos, hε_le_loop, hε_le_one, hε_Tmax, hε_small, hzB_box, hε_zmin, hden⟩

private theorem witness3_choose_delta {δ₀_loop δ₀_ricc M mz Cz_raw Cz c_den ε : ℝ}
    (hδ₀_loop_pos : 0 < δ₀_loop) (hδ₀_ricc_pos : 0 < δ₀_ricc) (hM_pos : 0 < M)
    (hmz_pos : 0 < mz) (hCz_raw_nn : 0 ≤ Cz_raw) (hCz_nn : 0 ≤ Cz)
    (hc_den_pos : 0 < c_den) (hε_pos : 0 < ε) :
    let c₀ : ℝ := (50000 : ℝ)⁻¹
    let Zmax : ℝ := 3
    let Tmax : ℝ := 2 * (2 * Real.pi)
    ∃ δ > 0, δ ≤ δ₀_loop ∧ δ ≤ δ₀_ricc ∧
      δ * (1 : ℝ) * (M + Zmax) * Tmax ≤ 1 / 4 ∧
      Cz_raw * δ ≤ c₀ / 4 ∧ Cz * δ ≤ mz / 2 ∧
      6 * ((2 / mz ^ 2) * (Cz * δ)) ≤ c_den / 2 * ε ^ 2 := by
  intro c₀ Zmax Tmax
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; norm_num
  have hTmax_pos : 0 < Tmax := by dsimp [Tmax]; positivity
  let δ : ℝ := min δ₀_loop (min δ₀_ricc (min (1 / (4 * (M + Zmax) * Tmax + 1))
    (min (c₀ / (4 * (Cz_raw + 1))) (min (mz / (2 * (Cz + 1)))
      ((c_den / 2 * ε ^ 2) / (6 * (2 / mz ^ 2) * (Cz + 1) + 1))))))
  have hδ_pos : 0 < δ := lt_min hδ₀_loop_pos (lt_min hδ₀_ricc_pos (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have h1 : δ ≤ δ₀_loop := min_le_left _ _
  have h2 : δ ≤ δ₀_ricc := (min_le_right _ _).trans (min_le_left _ _)
  have h3_le : δ ≤ 1 / (4 * (M + Zmax) * Tmax + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ * (1 : ℝ) * (M + Zmax) * Tmax ≤ 1 / 4 := by
    have hmul : (4 * (M + Zmax) * Tmax + 1) * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3_le (by positivity)).trans_eq
        (by field_simp [(by positivity : 4 * (M + Zmax) * Tmax + 1 ≠ 0)])
    nlinarith [hδ_pos]
  have h4_le : δ ≤ c₀ / (4 * (Cz_raw + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have h4 : Cz_raw * δ ≤ c₀ / 4 := by
    have hmul : 4 * (Cz_raw + 1) * δ ≤ c₀ :=
      (mul_le_mul_of_nonneg_left h4_le (by positivity)).trans_eq
        (by field_simp [(by positivity : Cz_raw + 1 ≠ 0)])
    have h4' : 4 * (Cz_raw * δ) ≤ 4 * (Cz_raw + 1) * δ := by nlinarith [hδ_pos]
    calc Cz_raw * δ = (4 * (Cz_raw * δ)) / 4 := by ring
      _ ≤ c₀ / 4 := div_le_div_of_nonneg_right (h4'.trans hmul) (by norm_num)
  have h5_le : δ ≤ mz / (2 * (Cz + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h5 : Cz * δ ≤ mz / 2 := by
    have hmul : 2 * (Cz + 1) * δ ≤ mz :=
      (mul_le_mul_of_nonneg_left h5_le (by positivity)).trans_eq
        (by field_simp [(by positivity : Cz + 1 ≠ 0)])
    have h5' : 2 * (Cz * δ) ≤ 2 * (Cz + 1) * δ := by nlinarith [hδ_pos]
    calc Cz * δ = (2 * (Cz * δ)) / 2 := by ring
      _ ≤ mz / 2 := div_le_div_of_nonneg_right (h5'.trans hmul) (by norm_num)
  have h6_le : δ ≤ (c_den / 2 * ε ^ 2) / (6 * (2 / mz ^ 2) * (Cz + 1) + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have h6 : 6 * ((2 / mz ^ 2) * (Cz * δ)) ≤ c_den / 2 * ε ^ 2 := by
    have hmul : (6 * (2 / mz ^ 2) * (Cz + 1) + 1) * δ ≤ c_den / 2 * ε ^ 2 :=
      (mul_le_mul_of_nonneg_left h6_le (by positivity)).trans_eq
        (by field_simp [(by positivity : 6 * (2 / mz ^ 2) * (Cz + 1) + 1 ≠ 0)])
    have h6' : 6 * ((2 / mz ^ 2) * (Cz * δ)) ≤ (6 * (2 / mz ^ 2) * (Cz + 1) + 1) * δ := by
      nlinarith [hδ_pos, show 0 < 6 * (2 / mz ^ 2) by positivity]
    exact h6'.trans hmul
  exact ⟨δ, hδ_pos, h1, h2, h3, h4, h5, h6⟩

private theorem witness3_small_ext_bound
    {ε δ c₀ Tmax M z_min mz Cz c₁ c_den expTerm : ℝ}
    (hc₀_val : c₀ = (50000 : ℝ)⁻¹) (hc₀_pos : 0 < c₀)
    (hTmax_nn : 0 ≤ Tmax) (hTmax_le : Tmax ≤ 16)
    (hM_pos : 0 < M) (hM_le : M ≤ 3)
    (hz_min_eq : z_min = c₀ / 2)
    (hCz_nn : 0 ≤ Cz) (hδ_pos : 0 < δ)
    (hc₁_eq : c₁ = 2 * Real.pi * (c₀ + 1)) (hc_den_eq : c_den = c₁ ^ 2 / (16 * c₀ ^ 3))
    (hA_small : ε * (2 * Real.pi) ≤ 1 / 2)
    (hexp_nn : 0 ≤ expTerm) (hexp_le : expTerm ≤ 2)
    (hδ_ext : 6 * ((2 / mz ^ 2) * (Cz * δ)) ≤ c_den / 2 * ε ^ 2) :
    (1 + |1 + Real.exp (ε * (2 * Real.pi))| + |Real.exp (ε * (2 * Real.pi))|) *
      ((2 / mz ^ 2) * (Cz * δ) +
        (2 / z_min ^ 2) * (Tmax * M ^ 2 * expTerm * ε ^ 2)) ≤ c_den * ε ^ 2 := by
  have hA_le : Real.exp (ε * (2 * Real.pi)) ≤ 2 :=
    (Real.exp_le_exp.mpr hA_small).trans exp_half_le_two
  have hMcoeff : 1 + |1 + Real.exp (ε * (2 * Real.pi))| + |Real.exp (ε * (2 * Real.pi))| ≤ 6 := by
    have hp := Real.exp_pos (ε * (2 * Real.pi))
    rw [abs_of_pos (by linarith), abs_of_pos hp]
    linarith
  have hM2_le : M ^ 2 ≤ 9 := by nlinarith [hM_pos]
  have hprod : Tmax * M ^ 2 * expTerm ≤ 16 * 9 * 2 :=
    mul_le_mul (mul_le_mul hTmax_le hM2_le (sq_nonneg M) (by norm_num)) hexp_le hexp_nn
      (by norm_num)
  have hzmin_sq : 2 / z_min ^ 2 = 8 / c₀ ^ 2 := by rw [hz_min_eq]; ring
  have h1 : 6 * ((2 / z_min ^ 2) * (Tmax * M ^ 2 * expTerm * ε ^ 2)) ≤
      13824 / c₀ ^ 2 * ε ^ 2 := by
    rw [hzmin_sq]
    have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg ε)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 6 * (8 / c₀ ^ 2))
    calc 6 * ((8 / c₀ ^ 2) * (Tmax * M ^ 2 * expTerm * ε ^ 2))
      _ = 6 * (8 / c₀ ^ 2) * (Tmax * M ^ 2 * expTerm * ε ^ 2) := by ring
      _ ≤ 6 * (8 / c₀ ^ 2) * ((16 * 9 * 2) * ε ^ 2) := hmul2
      _ = 13824 / c₀ ^ 2 * ε ^ 2 := by ring
  have hc₁_ge : 6 ≤ c₁ := by
    rw [hc₁_eq]; nlinarith [Real.pi_gt_three]
  have hcden_ge : 112500 / c₀ ^ 2 ≤ c_den := by
    rw [hc_den_eq]
    have hsq : 36 ≤ c₁ ^ 2 := by nlinarith
    have hc03 : 0 < c₀ ^ 3 := pow_pos hc₀_pos 3
    calc 112500 / c₀ ^ 2 = (9 / 4 * (1 / c₀)) / c₀ ^ 2 := by rw [hc₀_val]; norm_num
      _ = 36 / (16 * c₀ ^ 3) := by field_simp [hc₀_pos.ne']; norm_num
      _ ≤ c₁ ^ 2 / (16 * c₀ ^ 3) := by gcongr
  have h2 : 13824 / c₀ ^ 2 * ε ^ 2 ≤ c_den / 2 * ε ^ 2 := by
    have hc02 : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc₀_pos.ne'
    have h11 : 13824 / c₀ ^ 2 ≤ (112500 / c₀ ^ 2) / 2 := by
      calc 13824 / c₀ ^ 2 = (27648 / c₀ ^ 2) / 2 := by ring
        _ ≤ (112500 / c₀ ^ 2) / 2 :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc02.le)
              zero_le_two
    have hcoef : 13824 / c₀ ^ 2 ≤ c_den / 2 :=
      h11.trans (div_le_div_of_nonneg_right hcden_ge zero_le_two)
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg ε)
  have hε_term : 6 * ((2 / z_min ^ 2) * (Tmax * M ^ 2 * expTerm * ε ^ 2)) ≤
      c_den / 2 * ε ^ 2 := h1.trans h2
  have hpos_inner : 0 ≤ (2 / mz ^ 2) * (Cz * δ) +
      (2 / z_min ^ 2) * (Tmax * M ^ 2 * expTerm * ε ^ 2) := by
    have hzmin_pos : 0 < z_min := by rw [hz_min_eq]; positivity
    positivity
  have hstep := mul_le_mul_of_nonneg_right hMcoeff hpos_inner
  linarith

/-- Non-degenerate ($0 < \epsilon$, $0 < \delta$, $q_0 > 0$) non-vacuity witness for
`drift_corollary_extractL_full_loop_bound` at $L = 0, \omega = 1, t = 0, q_0 = 1, y_0 = 50000$
with sufficiently small $\epsilon > 0$ followed by sufficiently small $\delta > 0$. -/
theorem drift_corollary_extractL_full_loop_bound_witness :
    ∃ L ε ω q₀ δ z₀_init t y_min z_min Zmax : ℝ,
      0 < ε ∧ 0 < ω ∧ 0 < δ ∧ 0 < q₀ ∧ 0 ≤ t ∧ 0 < y_min ∧ 0 < z_min ∧ 0 ≤ Zmax ∧
      ∃ x z : ℝ → ℝ,
        IsDriftLoopSolOn L ε ω q₀ δ (t + 2 * (2 * Real.pi / ω)) x ∧
        IsDriftRiccatiSolOn ε ω q₀ δ (t + 2 * (2 * Real.pi / ω)) z ∧
        z₀_init = (x 0 - L - q₀)⁻¹ ∧ z 0 = z₀_init ∧
        (∀ s ∈ Set.Icc 0 (t + 2 * (2 * Real.pi / ω)),
          y_min ≤ |x s - L - driftSignal q₀ δ s|) ∧
        (∀ s ∈ Set.Icc 0 (t + 2 * (2 * Real.pi / ω)), z_min ≤ |z s|) ∧
        (∀ s ∈ Set.Icc 0 (t + 2 * (2 * Real.pi / ω)), |z s| ≤ Zmax) ∧
        linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0 ∧
        linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
          (t + 2 * Real.pi / ω) ≠ 0 ∧
        linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
          (t + 2 * (2 * Real.pi / ω)) ≠ 0 ∧
        (-(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * (2 * Real.pi / ω)))⁻¹) +
            (1 + Real.exp (ε * (2 * Real.pi / ω))) *
              (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * Real.pi / ω))⁻¹) -
            Real.exp (ε * (2 * Real.pi / ω)) *
              (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0) ∧
        ((t + 2 * (2 * Real.pi / ω)) * (y_min⁻¹) ^ 2 *
          Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * (t + 2 * (2 * Real.pi / ω))) *
            ε ^ 2 ≤ z_min / 2) ∧
        (|q₀| * Zmax ^ 2 * (t + 2 * (2 * Real.pi / ω)) *
          Real.exp (2 * |ε| * (t + 2 * (2 * Real.pi / ω))) * δ ≤
          min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
            (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * Real.pi / ω)|
              |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * (2 * Real.pi / ω))|) / 2) ∧
        ((1 + |1 + Real.exp (ε * (2 * Real.pi / ω))| +
            |Real.exp (ε * (2 * Real.pi / ω))|) *
          ((2 / (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
            (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * Real.pi / ω)|
              |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * (2 * Real.pi / ω))|)) ^ 2) *
            (|q₀| * Zmax ^ 2 * (t + 2 * (2 * Real.pi / ω)) *
              Real.exp (2 * |ε| * (t + 2 * (2 * Real.pi / ω))) * δ) +
          (2 / z_min ^ 2) * ((t + 2 * (2 * Real.pi / ω)) * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * (t + 2 * (2 * Real.pi / ω))) *
              ε ^ 2)) ≤
          |-(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                (t + 2 * (2 * Real.pi / ω)))⁻¹) +
              (1 + Real.exp (ε * (2 * Real.pi / ω))) *
                (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
                  (t + 2 * Real.pi / ω))⁻¹) -
              Real.exp (ε * (2 * Real.pi / ω)) *
                (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹)| / 2) ∧
        (let T : ℝ := 2 * Real.pi / ω
        let Tmax : ℝ := t + 2 * T
        let A : ℝ := Real.exp (ε * T)
        let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
        let mz : ℝ := min |z₀ t| (min |z₀ (t + T)| |z₀ (t + 2 * T)|)
        let h : ℝ → ℝ := fun s ↦ x s - driftSignal q₀ δ s
        let Kext : ℝ :=
          driftExtractLLipConst L A (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹)
        |driftExtractL A (h t) (h (t + T)) (h (t + 2 * T)) - L| ≤
          Kext * ((2 / mz ^ 2) * (|q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax))) * δ +
          Kext * ((2 / z_min ^ 2) * (Tmax * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax))) * ε ^ 2) := by
  let L : ℝ := 0
  let ω : ℝ := 1
  let t : ℝ := 0
  let q₀ : ℝ := 1
  let y₀ : ℝ := 50000
  let c₀ : ℝ := y₀⁻¹
  let z₀_init : ℝ := c₀
  let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
  let M : ℝ := |c₀| + 2 / ω + m_z / 2
  let y_min : ℝ := M⁻¹
  let z_min : ℝ := c₀ / 2
  let Zmax : ℝ := 3
  let T : ℝ := 2 * Real.pi / ω
  let Tmax : ℝ := t + 2 * T
  have hω : 0 < ω := by dsimp [ω]; norm_num
  have hq₀ : 0 < q₀ := by dsimp [q₀]; norm_num
  have ht : 0 ≤ t := by dsimp [t]; norm_num
  have hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0) := Or.inl (by dsimp [y₀]; norm_num)
  have hc₀_val : c₀ = (50000 : ℝ)⁻¹ := by dsimp [c₀, y₀]
  have hc₀_pos : 0 < c₀ := by rw [hc₀_val]; norm_num
  have hm_z_eq : m_z = c₀ := by
    dsimp [m_z, ω]
    rw [abs_of_pos hc₀_pos, abs_of_pos (by linarith)]
    exact min_eq_left (by linarith)
  have hM_eq : M = 2 + 3 * c₀ / 2 := by
    dsimp [M, ω]
    rw [hm_z_eq, abs_of_pos hc₀_pos]
    ring
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have hM_le : M ≤ 3 := by rw [hM_eq, hc₀_val]; norm_num
  have hy_min_pos : 0 < y_min := by dsimp [y_min]; positivity
  have hz_min_pos : 0 < z_min := by dsimp [z_min]; positivity
  have hZmax_nn : 0 ≤ Zmax := by dsimp [Zmax]; norm_num
  have hTmax_eq : Tmax = 2 * (2 * Real.pi) := by dsimp [Tmax, T, t, ω]; ring
  have hTmax_nn : 0 ≤ Tmax := by rw [hTmax_eq]; positivity
  obtain ⟨ε₀_loop, hε₀_loop_pos, δ₀_loop, hδ₀_loop_pos, hex_loop⟩ :=
    drift_loop_exists_unique_small_eps_delta L q₀ hω hy₀ hTmax_nn
  obtain ⟨ε, hε_pos, hε_le_loop, hε_le_one, hε_Tmax, hε_small, hzB_box, hε_zmin,
    hz₀_raw, hz₁_raw, hz₂_raw, hD_lo_raw, hdenom_raw⟩ := witness3_choose_eps hε₀_loop_pos
  have hzB_box' : ∀ s ∈ Set.Icc 0 Tmax,
      3 * c₀ / 4 ≤ basicBernoulliZ ε 1 1 c₀ s ∧
        basicBernoulliZ ε 1 1 c₀ s ≤ 2 + 5 * c₀ / 4 := by
    intro s hs
    rw [hTmax_eq] at hs
    simpa only [← hc₀_val] using hzB_box s hs
  have hT1 : t + 2 * Real.pi / ω = 2 * Real.pi := by dsimp [t, ω]; ring
  have hT2 : t + 2 * (2 * Real.pi / ω) = 2 * (2 * Real.pi) := by dsimp [t, ω]; ring
  have hz₀ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0 := by
    change linearDitherSolution ε 1 c₀ (fun u ↦ Real.sin (1 * u)) 0 ≠ 0
    exact hz₀_raw
  have hz₁ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * Real.pi / ω) ≠ 0 := by
    rw [hT1]; exact hz₁_raw
  have hz₂ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * (2 * Real.pi / ω)) ≠ 0 := by
    rw [hT2]; exact hz₂_raw
  have hdenom : -(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
        (t + 2 * (2 * Real.pi / ω)))⁻¹) +
      (1 + Real.exp (ε * (2 * Real.pi / ω))) *
        (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
          (t + 2 * Real.pi / ω))⁻¹) -
      Real.exp (ε * (2 * Real.pi / ω)) *
        (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0 := by
    rw [hT1, hT2]; dsimp [L, ω, t, z₀_init]
    rw [zero_add, zero_add, zero_add, div_one]
    exact hdenom_raw
  obtain ⟨δ₀_ricc, hδ₀_ricc_pos, Z_raw, _, hex_ricc⟩ :=
    drift_riccati_exists_on_fixed_horizon ε ω q₀ z₀_init Tmax hω.ne' hTmax_nn
  let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
  let mz : ℝ := min |z₀ t| (min |z₀ (t + 2 * Real.pi / ω)| |z₀ (t + 2 * (2 * Real.pi / ω))|)
  have hmz_pos : 0 < mz := lt_min (abs_pos.mpr hz₀)
    (lt_min (abs_pos.mpr hz₁) (abs_pos.mpr hz₂))
  let Cz_raw : ℝ := |q₀| * Z_raw ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax)
  let Cz : ℝ := |q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax)
  have hCz_raw_nn : 0 ≤ Cz_raw := by dsimp [Cz_raw]; positivity
  have hCz_nn : 0 ≤ Cz := by dsimp [Cz]; positivity
  let c₁ : ℝ := 2 * Real.pi * (c₀ + 1)
  let c_den : ℝ := c₁ ^ 2 / (16 * c₀ ^ 3)
  have hc_den_pos : 0 < c_den := by dsimp [c_den, c₁]; positivity
  obtain ⟨δ, hδ_pos, hδ_loop, hδ_ricc, hδ_exp, hδ_close, hδ_mz, hδ_ext⟩ :=
    witness3_choose_delta hδ₀_loop_pos hδ₀_ricc_pos hM_pos hmz_pos hCz_raw_nn hCz_nn
      hc_den_pos hε_pos
  obtain ⟨x, hx_sol, hx0, hy_lo, _, _⟩ := hex_loop ε δ
    (by rw [abs_of_pos hε_pos]; exact hε_le_loop) hδ_pos.le hδ_loop
  obtain ⟨z, hz_sol, hz0, hz_raw⟩ := hex_ricc δ ⟨hδ_pos.le, hδ_ricc⟩
  have hinit_x : z₀_init = (x 0 - L - q₀)⁻¹ := by
    rw [hx0]; dsimp [z₀_init, c₀, L]; ring_nf
  have hgron_raw := drift_riccati_sub_z0_fixed_horizon_bound ε ω q₀ δ z₀_init Tmax Z_raw
    hω.ne' hδ_pos.le hTmax_nn hz_sol hz0 hz_raw
  have hclose : ∀ s ∈ Set.Icc 0 Tmax, |z s - z₀ s| ≤ c₀ / 4 := fun s hs ↦
    (hgron_raw s hs).trans (by simpa only [← hc₀_val] using hδ_close)
  have hz_lo : ∀ s ∈ Set.Icc 0 Tmax, z_min ≤ |z s| := fun s hs ↦ by
    have hzB_eq : z₀ s = basicBernoulliZ ε 1 1 c₀ s := by
      dsimp [z₀, z₀_init, ω]
      exact linearDitherSolution_sin_eq_basicBernoulliZ ε one_ne_zero c₀ s
    have hzB_lo := (hzB_box' s hs).1
    have hzB_pos : 0 < basicBernoulliZ ε 1 1 c₀ s := lt_of_lt_of_le (by positivity) hzB_lo
    have htri : |z₀ s| ≤ |z s| + |z s - z₀ s| := by
      calc |z₀ s| = |z s - (z s - z₀ s)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hz0_abs : 3 * c₀ / 4 ≤ |z₀ s| := by
      rw [hzB_eq, abs_of_pos hzB_pos]; exact hzB_lo
    calc z_min = 3 * c₀ / 4 - c₀ / 4 := by dsimp [z_min]; ring
      _ ≤ |z₀ s| - |z s - z₀ s| := sub_le_sub hz0_abs (hclose s hs)
      _ ≤ |z s| := by linarith [htri]
  have hz_hi : ∀ s ∈ Set.Icc 0 Tmax, |z s| ≤ Zmax := fun s hs ↦ by
    have hzB_eq : z₀ s = basicBernoulliZ ε 1 1 c₀ s := by
      dsimp [z₀, z₀_init, ω]
      exact linearDitherSolution_sin_eq_basicBernoulliZ ε one_ne_zero c₀ s
    have hzB_lo := (hzB_box' s hs).1
    have hzB_hi := (hzB_box' s hs).2
    have hzB_pos : 0 < basicBernoulliZ ε 1 1 c₀ s := lt_of_lt_of_le (by positivity) hzB_lo
    have hz0_abs : |z₀ s| ≤ 2 + 5 * c₀ / 4 := by
      rw [hzB_eq, abs_of_pos hzB_pos]; exact hzB_hi
    have htri : |z s| ≤ |z₀ s| + |z s - z₀ s| := by
      calc |z s| = |z₀ s + (z s - z₀ s)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h3 : 2 + 3 * c₀ / 2 ≤ Zmax := by dsimp [Zmax]; rw [hc₀_val]; norm_num
    calc |z s| ≤ |z₀ s| + |z s - z₀ s| := htri
      _ ≤ (2 + 5 * c₀ / 4) + c₀ / 4 := add_le_add hz0_abs (hclose s hs)
      _ = 2 + 3 * c₀ / 2 := by ring
      _ ≤ Zmax := h3
  have hexp_le : Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) ≤ 2 := by
    have hyinv : y_min⁻¹ = M := by dsimp [y_min]; rw [inv_inv]
    have hq_abs : |q₀| = 1 := by dsimp [q₀]; norm_num
    have h1 : δ * |q₀| * (y_min⁻¹ + Zmax) * Tmax ≤ 1 / 4 := by
      rw [hyinv, hq_abs, hTmax_eq]
      exact hδ_exp
    have h2 : (2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax ≤ 1 / 2 := by
      rw [abs_of_pos hε_pos, add_mul]
      have h1' : 2 * ε * Tmax ≤ 1 / 4 := by rw [hTmax_eq]; exact hε_Tmax
      linarith
    exact (Real.exp_le_exp.mpr h2).trans exp_half_le_two
  have hsmall_eps : Tmax * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2 ≤ z_min / 2 := by
    have hyinv : y_min⁻¹ = M := by dsimp [y_min]; rw [inv_inv]
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hexp_le' : Real.exp ((2 * |ε| + δ * |q₀| * (M + Zmax)) * Tmax) ≤ 2 := by
      rw [← hyinv]; exact hexp_le
    have hprod : Tmax * M ^ 2 * Real.exp ((2 * |ε| + δ * |q₀| * (M + Zmax)) * Tmax) ≤
        Tmax * M ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hexp_le' (by positivity)
    have h1 : Tmax * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2 ≤
        2 * Tmax * M ^ 2 * ε := by
      calc Tmax * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2
        _ = (Tmax * M ^ 2 * Real.exp ((2 * |ε| + δ * |q₀| * (M + Zmax)) * Tmax)) * ε ^ 2 := by
            rw [hyinv]
        _ ≤ (Tmax * M ^ 2 * 2) * ε := mul_le_mul hprod hsq (sq_nonneg ε) (by positivity)
        _ = 2 * Tmax * M ^ 2 * ε := by ring
    have h2 : 2 * Tmax * M ^ 2 * ε ≤ z_min / 2 := by
      dsimp [z_min]
      rw [hTmax_eq, hM_eq, hc₀_val]
      exact hε_zmin
    exact h1.trans h2
  have hsmall_delta : Cz * δ ≤ mz / 2 := hδ_mz
  have hsmall_ext : (1 + |1 + Real.exp (ε * (2 * Real.pi / ω))| +
      |Real.exp (ε * (2 * Real.pi / ω))|) *
      ((2 / mz ^ 2) * (Cz * δ) + (2 / z_min ^ 2) *
        (Tmax * (y_min⁻¹) ^ 2 * Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) *
          ε ^ 2)) ≤
      |-(L + (z₀ (t + 2 * (2 * Real.pi / ω)))⁻¹) +
          (1 + Real.exp (ε * (2 * Real.pi / ω))) * (L + (z₀ (t + 2 * Real.pi / ω))⁻¹) -
          Real.exp (ε * (2 * Real.pi / ω)) * (L + (z₀ t)⁻¹)| / 2 := by
    have hTmax_le : Tmax ≤ 16 := by rw [hTmax_eq]; linarith [Real.pi_lt_four]
    have hyinv : y_min⁻¹ = M := by dsimp [y_min]; rw [inv_inv]
    have hexp_le' : Real.exp ((2 * |ε| + δ * |q₀| * (M + Zmax)) * Tmax) ≤ 2 := by
      rw [← hyinv]; exact hexp_le
    have hbound := witness3_small_ext_bound hc₀_val hc₀_pos hTmax_nn hTmax_le hM_pos hM_le
      (rfl : z_min = c₀ / 2) hCz_nn hδ_pos (rfl : c₁ = 2 * Real.pi * (c₀ + 1))
      (rfl : c_den = c₁ ^ 2 / (16 * c₀ ^ 3)) hε_small (Real.exp_pos _).le hexp_le' hδ_ext
    have hbound' : (1 + |1 + Real.exp (ε * (2 * Real.pi / ω))| +
        |Real.exp (ε * (2 * Real.pi / ω))|) *
        ((2 / mz ^ 2) * (Cz * δ) + (2 / z_min ^ 2) *
          (Tmax * (y_min⁻¹) ^ 2 * Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) *
            ε ^ 2)) ≤ c_den * ε ^ 2 := by
      dsimp [ω]
      rw [div_one, hyinv]
      exact hbound
    have hD_lo' : c_den * ε ^ 2 ≤
        |-(L + (z₀ (t + 2 * (2 * Real.pi / ω)))⁻¹) +
          (1 + Real.exp (ε * (2 * Real.pi / ω))) * (L + (z₀ (t + 2 * Real.pi / ω))⁻¹) -
          Real.exp (ε * (2 * Real.pi / ω)) * (L + (z₀ t)⁻¹)| / 2 := by
      rw [hT1, hT2]
      dsimp [L, ω, t, z₀, z₀_init]
      rw [zero_add, zero_add, zero_add, div_one]
      have hhalf := div_le_div_of_nonneg_right hD_lo_raw zero_le_two
      have heq : (2 * Real.pi * ((50000 : ℝ)⁻¹ + 1)) ^ 2 / (8 * (50000 : ℝ)⁻¹ ^ 3) * ε ^ 2 / 2 =
          c_den * ε ^ 2 := by
        dsimp [c_den, c₁]; rw [hc₀_val]; ring
      linarith
    exact hbound'.trans hD_lo'
  have hcor := drift_corollary_extractL_full_loop_bound L ε ω q₀ δ z₀_init t y_min z_min Zmax
    hε_pos.ne' hω hδ_pos.le ht hy_min_pos hz_min_pos hZmax_nn hx_sol hz_sol hinit_x hz0
    hy_lo hz_lo hz_hi hz₀ hz₁ hz₂ hdenom hsmall_eps hsmall_delta hsmall_ext
  exact ⟨L, ε, ω, q₀, δ, z₀_init, t, y_min, z_min, Zmax,
    hε_pos, hω, hδ_pos, hq₀, ht, hy_min_pos, hz_min_pos, hZmax_nn,
    x, z, hx_sol, hz_sol, hinit_x, hz0, hy_lo, hz_lo, hz_hi,
    hz₀, hz₁, hz₂, hdenom, hsmall_eps, hsmall_delta, hsmall_ext, hcor⟩

/-! ### Witness 4: Six-Point Implicit Law Full-Loop Residual Bound -/

/-- Non-degenerate ($0 < \epsilon < \delta$, $q_0 > 0$) non-vacuity witness for
`drift_first_order_implicit_law_full_loop_residual_bound` valid for arbitrary $L \in \mathbb{R}$,
$\omega > 0$, $t \ge 0$, and both non-crossing initial branches $y_0 > 0$ and
$-\frac{\omega}{2} < y_0 < 0$. -/
theorem drift_first_order_implicit_law_full_loop_residual_bound_witness
    (L : ℝ) {ω y₀ t : ℝ} (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (ht : 0 ≤ t) :
    ∃ δ > 0, ∃ ε ∈ Set.Ioo 0 δ, ∃ q₀ > 0, ∃ y_min > 0, ∃ z_min > 0, ∃ x z : ℝ → ℝ,
      t + 5 * (2 * Real.pi / ω) ≤ driftHorizon δ ∧
      driftGamma ε ω q₀ δ ((x 0 - L - q₀)⁻¹) < 1 ∧
      IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x ∧
      IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z ∧
      x 0 = L + q₀ + y₀ ∧
      z 0 = (x 0 - L - q₀)⁻¹ ∧
      (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x s - L - driftSignal q₀ δ s|) ∧
      (∀ s ∈ Set.Icc 0 (driftHorizon δ), z_min ≤ |z s|) ∧
      (driftHorizon δ * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ ((x 0 - L - q₀)⁻¹))) *
          driftHorizon δ) * ε ^ 2 ≤ z_min / 2) ∧
      (let T := 2 * Real.pi / ω
      let A := Real.exp (ε * T)
      let B := Real.exp (-δ * T)
      let z₀_init := (x 0 - L - q₀)⁻¹
      let C := driftRecursionConst ε ω q₀ δ
      let α₀ := driftAlphaZero ε ω δ z₀_init
      let Zmax := 2 * α₀
      let C_loop := driftHorizon δ * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + Zmax)) * driftHorizon δ)
      |∑ i : Fin 6, driftFirstOrderMu A B i *
          ∏ j ∈ Finset.univ.erase i,
            (x (t + (j : ℕ) * T) - driftSignal q₀ δ (t + (j : ℕ) * T) - L)| ≤
        (z_min⁻¹) ^ 6 * ((∑ i : Fin 6, |driftFirstOrderMu A B i|) * (12 * C ^ 2 * α₀ ^ 3) *
          δ ^ 2) +
        (∑ i : Fin 6, |driftFirstOrderMu A B i|) *
          (5 * (2 * z_min⁻¹) ^ 4 * ((2 / z_min ^ 2) * C_loop)) * ε ^ 2) := by
  let T : ℝ := 2 * Real.pi / ω
  let δ : ℝ := (2 * (t + 5 * T + 1))⁻¹
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hH_pos : 0 < driftHorizon δ := by rw [driftHorizon_def]; positivity
  have ht1 : t + 5 * T ≤ driftHorizon δ := by
    rw [driftHorizon_def]
    dsimp [δ]
    have hne : t + 5 * T + 1 ≠ 0 := by positivity
    have heq : 1 / (2 * (2 * (t + 5 * T + 1))⁻¹) = t + 5 * T + 1 := by field_simp [hne]
    linarith
  let c₀ : ℝ := y₀⁻¹
  let z₀_init : ℝ := c₀
  let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
  let M : ℝ := |c₀| + 2 / ω + m_z / 2
  let y_min : ℝ := M⁻¹
  let z_min : ℝ := m_z / 2
  obtain ⟨hm_z_pos, hz0_bd⟩ := drift_signed_basicZ0_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hy_min_pos : 0 < y_min := by dsimp [y_min]; positivity
  have hz_min_pos : 0 < z_min := by dsimp [z_min]; positivity
  let α₀_max : ℝ := driftAlphaZero δ ω δ z₀_init
  have hα₀_max_pos : 0 < α₀_max := by dsimp [α₀_max]; rw [driftAlphaZero_def]; positivity
  let G_max : ℝ := 24 * Real.exp (2 * δ / ω) * (|z₀_init| + 1 / δ)
  have hG_max_pos : 0 < G_max := by dsimp [G_max]; positivity
  let R_max : ℝ := 4 * (4 * (Real.exp 1 * δ)⁻¹ * Real.exp (δ / ω)) * α₀_max ^ 2 * δ
  have hR_max_pos : 0 < R_max := by dsimp [R_max]; positivity
  let q₀ : ℝ := min (m_z / (2 * M ^ 2)) (min (1 / (2 * G_max)) (m_z / (4 * R_max)))
  have hq₀_pos : 0 < q₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hq₀_loop : |q₀| ≤ m_z / (2 * M ^ 2) := by
    rw [abs_of_pos hq₀_pos]; exact min_le_left _ _
  obtain ⟨ε₀_loop, hε₀_loop_pos, hex_loop⟩ :=
    drift_loop_exists_unique_on_horizon L q₀ hω hy₀ hδ hq₀_loop
  obtain ⟨KB, hKB_nn, hKB_bd⟩ := bernoulli_close_to_z0 (c₀ := c₀) hω hH_pos.le
  let K_unif : ℝ := 2 * δ + δ * |q₀| * (y_min⁻¹ + 2 * α₀_max)
  let C_unif : ℝ := driftHorizon δ * (y_min⁻¹) ^ 2 * Real.exp (K_unif * driftHorizon δ)
  have hC_unif_pos : 0 < C_unif := by dsimp [C_unif]; positivity
  let ε : ℝ := min (δ / 2) (min 1 (min ε₀_loop (min (m_z / (4 * (KB + 1)))
    (z_min / (2 * (C_unif + 1))))))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (lt_min zero_lt_one (lt_min hε₀_loop_pos
    (lt_min (by positivity) (by positivity))))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε_mem : ε ∈ Set.Ioo 0 δ := ⟨hε_pos, hε_lt_δ⟩
  have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_loop : |ε| ≤ ε₀_loop := by
    rw [abs_of_pos hε_pos]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨x, hx_sol, hx0, hy_lo, _, _⟩ := hex_loop ε hε_le_loop
  have hinit_x_eq : z₀_init = (x 0 - L - q₀)⁻¹ := by
    rw [hx0]; dsimp [z₀_init, c₀]; ring_nf
  have hα₀_le : driftAlphaZero ε ω δ z₀_init ≤ α₀_max := by
    rw [driftAlphaZero_def]; dsimp [α₀_max]; rw [driftAlphaZero_def]
    have h1 : ε / (2 * ω) + ε * driftHorizon δ ≤ δ / (2 * ω) + δ * driftHorizon δ := by
      gcongr
    have h2 : ε / ω ≤ δ / ω := by gcongr
    gcongr
  have hΓ : driftGamma ε ω q₀ δ z₀_init < 1 := by
    rw [driftGamma_def, abs_of_pos hq₀_pos]
    have hexp : Real.exp (2 * ε / ω) ≤ Real.exp (2 * δ / ω) := by
      apply Real.exp_le_exp.mpr; gcongr
    have h1 : 24 * Real.exp (2 * ε / ω) * q₀ * (|z₀_init| + 1 / δ) ≤ G_max * q₀ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hq₀_pos.le)
          (by norm_num : (0 : ℝ) ≤ 24))
        (by positivity : 0 ≤ |z₀_init| + 1 / δ)
      dsimp [G_max]; linarith
    have hq_le : q₀ ≤ 1 / (2 * G_max) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : G_max * q₀ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hq_le hG_max_pos.le).trans_eq (by field_simp [hG_max_pos.ne'])
    linarith
  obtain ⟨hz0, hz_sol⟩ := drift_perturbSeries_solves_riccati hε_pos hε_lt_δ hω hΓ
  let z : ℝ → ℝ := fun s ↦ ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n
  have hricc_sub := drift_riccati_sub_z0_bound hε_pos hε_lt_δ hω hΓ hz_sol hz0
  have hz_close : ∀ s ∈ Set.Icc 0 (driftHorizon δ),
      |z s - driftPerturbSeq ε ω q₀ δ z₀_init 0 s| ≤ m_z / 4 := fun s hs ↦ by
    have hrec : driftRecursionConst ε ω q₀ δ ≤
        4 * (Real.exp 1 * δ)⁻¹ * Real.exp (δ / ω) * q₀ := by
      rw [driftRecursionConst_def, abs_of_pos hq₀_pos]
      have hexp : Real.exp (ε / ω) ≤ Real.exp (δ / ω) := by
        apply Real.exp_le_exp.mpr; gcongr
      gcongr
    have hα_nn : 0 ≤ driftAlphaZero ε ω δ z₀_init := by rw [driftAlphaZero_def]; positivity
    have hrec_nn : 0 ≤ driftRecursionConst ε ω q₀ δ := by rw [driftRecursionConst_def]; positivity
    have h1 : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ ≤
        R_max * q₀ := by
      have hsq : driftAlphaZero ε ω δ z₀_init ^ 2 ≤ α₀_max ^ 2 :=
        pow_le_pow_left₀ hα_nn hα₀_le 2
      calc 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ
        _ ≤ 4 * (4 * (Real.exp 1 * δ)⁻¹ * Real.exp (δ / ω) * q₀) * α₀_max ^ 2 * δ := by gcongr
        _ = R_max * q₀ := by dsimp [R_max]; ring
    have hq_le : q₀ ≤ m_z / (4 * R_max) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hq_le hR_max_pos.le
    have hcancel : R_max * (m_z / (4 * R_max)) = m_z / 4 := by field_simp [hR_max_pos.ne']
    exact (hricc_sub s hs).trans (h1.trans (hmul.trans hcancel.le))
  have hz0_close : ∀ s ∈ Set.Icc 0 (driftHorizon δ),
      |driftPerturbSeq ε ω q₀ δ z₀_init 0 s - basicZ0 1 ω c₀ s| ≤ m_z / 4 := fun s hs ↦ by
    rw [driftPerturbSeq_zero, linearDitherSolution_sin_eq_basicBernoulliZ ε hω.ne' z₀_init s]
    have hbd := hKB_bd ε ⟨hε_pos, hε_le_one⟩ s hs
    have hε_KB : ε ≤ m_z / (4 * (KB + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    have hmul : 4 * (KB + 1) * ε ≤ m_z :=
      (mul_le_mul_of_nonneg_left hε_KB (by positivity)).trans_eq
        (by field_simp [(by positivity : KB + 1 ≠ 0)])
    exact hbd.trans (by nlinarith [hε_pos])
  have hz_lo : ∀ s ∈ Set.Icc 0 (driftHorizon δ), z_min ≤ |z s| := fun s hs ↦ by
    have htri1 : |basicZ0 1 ω c₀ s| ≤
        |driftPerturbSeq ε ω q₀ δ z₀_init 0 s| +
        |driftPerturbSeq ε ω q₀ δ z₀_init 0 s - basicZ0 1 ω c₀ s| := by
      calc |basicZ0 1 ω c₀ s|
        _ = |driftPerturbSeq ε ω q₀ δ z₀_init 0 s -
              (driftPerturbSeq ε ω q₀ δ z₀_init 0 s - basicZ0 1 ω c₀ s)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have htri2 : |driftPerturbSeq ε ω q₀ δ z₀_init 0 s| ≤
        |z s| + |z s - driftPerturbSeq ε ω q₀ δ z₀_init 0 s| := by
      calc |driftPerturbSeq ε ω q₀ δ z₀_init 0 s|
        _ = |z s - (z s - driftPerturbSeq ε ω q₀ δ z₀_init 0 s)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    dsimp [z_min]
    linarith [(hz0_bd s).1, hz0_close s hs, hz_close s hs]
  have hsmall_eps : driftHorizon δ * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ z₀_init)) *
        driftHorizon δ) * ε ^ 2 ≤ z_min / 2 := by
    have hexp_le : Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ z₀_init)) *
        driftHorizon δ) ≤ Real.exp (K_unif * driftHorizon δ) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by dsimp [K_unif]; gcongr) hH_pos.le
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have h1 : driftHorizon δ * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ z₀_init)) *
          driftHorizon δ) * ε ^ 2 ≤ C_unif * ε := by
      dsimp [C_unif]
      calc driftHorizon δ * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ z₀_init)) *
              driftHorizon δ) * ε ^ 2
        _ ≤ driftHorizon δ * (y_min⁻¹) ^ 2 * Real.exp (K_unif * driftHorizon δ) * ε := by gcongr
        _ = C_unif * ε := rfl
    have hε_le : ε ≤ z_min / (2 * (C_unif + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
    have hmul : 2 * (C_unif + 1) * ε ≤ z_min :=
      (mul_le_mul_of_nonneg_left hε_le (by positivity)).trans_eq
        (by field_simp [(by positivity : C_unif + 1 ≠ 0)])
    nlinarith [hε_pos]
  have hΓ' : driftGamma ε ω q₀ δ ((x 0 - L - q₀)⁻¹) < 1 := by rwa [← hinit_x_eq]
  have hz0' : z 0 = (x 0 - L - q₀)⁻¹ := hz0.trans hinit_x_eq
  have hsmall_eps' : driftHorizon δ * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ ((x 0 - L - q₀)⁻¹))) *
        driftHorizon δ) * ε ^ 2 ≤ z_min / 2 := by
    rwa [← hinit_x_eq]
  have hres := drift_first_order_implicit_law_full_loop_residual_bound
    hε_pos hε_lt_δ hω hy_min_pos hz_min_pos hΓ' hx_sol hz_sol rfl hz0'
    hy_lo hz_lo hsmall_eps' ht ht1
  exact ⟨δ, hδ, ε, hε_mem, q₀, hq₀_pos, y_min, hy_min_pos, z_min, hz_min_pos, x, z,
    ht1, hΓ', hx_sol, hz_sol, hx0, hz0', hy_lo, hz_lo, hsmall_eps', hres⟩

end Papers.arxiv_2203_11696
