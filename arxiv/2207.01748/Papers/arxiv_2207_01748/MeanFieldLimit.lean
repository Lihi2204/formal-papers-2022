module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01748.DobrushinWasserstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical

/-!
# Mean-Field Convergence (Theorem 2)

Formalization of Section 3.3, Theorem 2 (`schneider_article.tex`, lines 845–1030): almost-sure
convergence in the `1`-Wasserstein distance of the empirical population measure `μ̂_N(t)` of an
i.i.d. sample `(s_n^0, x_n, S_n, γ_n)_{n ∈ ℕ} ~ μ₀^{⊗ ℕ}` to the macroscopic mean-field
distribution `μ_∞(t)` for every `t ≥ 0`.

## Main declarations

* `Papers.arxiv_2207_01748.tendsto_dobrushinFunctionalA_empiricalMeasure_ae` and
  `Papers.arxiv_2207_01748.tendsto_dobrushinFunctionalB_empiricalMeasure_ae` — almost-sure
  convergence of the empirical stability functionals `A(μ̂_N(0))` and `B(μ̂_Nˣ(0), μ₀ˣ)` via
  the strong law of large numbers (`schneider_article.tex`, Eqs. (1003)–(1008)).
* `Papers.arxiv_2207_01748.tendsto_marginal_wassersteinEDist_ae` — almost-sure `W₁`/`W₂`
  convergence of the four initial empirical marginals via Varadarajan's theorem
  (`schneider_article.tex`, Eqs. (1014)–(1025)).
* `Papers.arxiv_2207_01748.tendsto_meanFieldLimit_ae` — **Theorem 2** (`schneider_article.tex`,
  line 861): almost-sure convergence `lim_{N → ∞} W₁(μ̂_N(t), μ_∞(t)) = 0` for all `t ≥ 0`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-! ### Square-root continuity bound and deterministic Dobrushin RHS convergence -/

private lemma abs_sqrt_sub_sqrt_le (a b : ℝ) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have h1 : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
        have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
          calc (Real.sqrt a - Real.sqrt b) ^ 2
              = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
            _ = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
        rw [hsq]
        rcases le_total a b with hab | hba
        · have hmin : a ≤ Real.sqrt a * Real.sqrt b := by
            calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
              _ ≤ Real.sqrt a * Real.sqrt b := by gcongr
          rw [abs_of_nonpos (sub_nonpos.mpr hab)]
          linarith
        · have hmin : b ≤ Real.sqrt a * Real.sqrt b := by
            calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
              _ ≤ Real.sqrt a * Real.sqrt b := by gcongr
          rw [abs_of_nonneg (sub_nonneg.mpr hba)]
          linarith
      calc |Real.sqrt a - Real.sqrt b|
          = Real.sqrt ((Real.sqrt a - Real.sqrt b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt |a - b| := Real.sqrt_le_sqrt h1
    · push Not at hb
      rw [Real.sqrt_eq_zero_of_nonpos hb.le, sub_zero, abs_of_nonneg (Real.sqrt_nonneg a)]
      exact Real.sqrt_le_sqrt ((le_sub_self_iff a).mpr hb.le |>.trans (le_abs_self _))
  · push Not at ha
    rw [Real.sqrt_eq_zero_of_nonpos ha.le, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg b)]
    exact Real.sqrt_le_sqrt (by linarith [neg_le_abs (a - b)])

/-- Convergence of `β_{n+1}` to `β_∞` as `n → ∞` (`schneider_article.tex`, line 1029). -/
theorem tendsto_dobrushinBetaN {sₘ Rₘ σᵣ s₀Max γM : ℝ}
    (hsₘ : 0 < sₘ) (hσᵣ : 0 < σᵣ) :
    Tendsto (fun n : ℕ ↦ dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM) atTop
      (𝓝 ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (sₘ * σᵣ) * (1 + σᵣ / Rₘ + 1 / 2))) := by
  have h_inv : Tendsto (fun n : ℕ ↦ -2 * Rₘ / (2 * ((n + 1 : ℕ) : ℝ) - 3)) atTop (𝓝 0) := by
    have h_denom : Tendsto (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) - 3) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-3)
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    exact tendsto_const_nhds.div_atTop h_denom
  have h_smin : Tendsto (fun n : ℕ ↦ empiricalMinSize (n + 1) sₘ Rₘ) atTop (𝓝 sₘ) := by
    have := (Real.continuous_exp.tendsto 0).comp h_inv
    simp_rw [empiricalMinSize_def]
    simpa [Real.exp_zero, mul_one] using this.const_mul sₘ
  have h_prod : Tendsto (fun n : ℕ ↦ empiricalMinSize (n + 1) sₘ Rₘ * σᵣ) atTop (𝓝 (sₘ * σᵣ)) :=
    h_smin.mul_const σᵣ
  have h_div := Tendsto.div (tendsto_const_nhds (x := s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM)) h_prod
    (mul_ne_zero hsₘ.ne' hσᵣ.ne')
  simp_rw [dobrushinBetaN_def]
  exact h_div.mul_const (1 + σᵣ / Rₘ + 1 / 2)

/-- Vanishing of the Dobrushin stability upper bound as `N = n + 1 → ∞` when `A_n, B_n`
converge and initial marginal Wasserstein distances vanish (`schneider_article.tex`,
lines 1028–1030). -/
theorem tendsto_dobrushinStabilityRhs_zero
    {sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM A_lim B_lim : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hs₀Max : 0 < s₀Max) (hγM : 0 < γM)
    {A_seq B_seq W_s W_x2 W_S W_gamma : ℕ → ℝ}
    (hA : Tendsto A_seq atTop (𝓝 A_lim))
    (hB : Tendsto B_seq atTop (𝓝 B_lim))
    (hWs : Tendsto W_s atTop (𝓝 0))
    (hWx2 : Tendsto W_x2 atTop (𝓝 0))
    (hWS : Tendsto W_S atTop (𝓝 0))
    (hWgamma : Tendsto W_gamma atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦ dobrushinStabilityRhs (n + 1) sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
      (A_seq n) (B_seq n) (W_s n) (W_x2 n) (W_S n) (W_gamma n)) atTop (𝓝 0) := by
  let β_lim : ℝ := (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (sₘ * σᵣ) * (1 + σᵣ / Rₘ + 1 / 2)
  have hβ_lim_pos : 0 < β_lim := by dsimp [β_lim]; positivity
  have hβ := tendsto_dobrushinBetaN (Rₘ := Rₘ) (s₀Max := s₀Max) (γM := γM) hsₘ hσᵣ
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t))
      atTop (𝓝 (Real.exp (β_lim * t))) :=
    (Real.continuous_exp.tendsto (β_lim * t)).comp (hβ.mul_const t)
  have ht1 : Tendsto (fun n : ℕ ↦ (Real.exp (2 * Rₘ) / sₘ) * W_s n *
      Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t)) atTop (𝓝 0) := by
    have := (hWs.const_mul (Real.exp (2 * Rₘ) / sₘ)).mul hexp
    simpa using this
  have ht2 : Tendsto (fun n : ℕ ↦
      (B_seq n / (sₘ * dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM) *
        (Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) - 1) + 1 / ℓ) *
      Real.sqrt (W_x2 n)) atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun n : ℕ ↦
        B_seq n / (sₘ * dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM) *
          (Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) - 1) + 1 / ℓ) atTop
        (𝓝 (B_lim / (sₘ * β_lim) * (Real.exp (β_lim * t) - 1) + 1 / ℓ)) :=
      ((hB.div (hβ.const_mul sₘ) (mul_ne_zero hsₘ.ne' hβ_lim_pos.ne')).mul
        (hexp.sub tendsto_const_nhds)).add tendsto_const_nhds
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (W_x2 n)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hWx2
      rw [Real.sqrt_zero] at h0
      exact h0
    simpa using hcoeff.mul hsqrt
  have ht3 : Tendsto (fun n : ℕ ↦
      ((dobrushinAlphaS sₘ s₀Max *
        Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) + 1) / sₘ) * W_S n)
      atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun n : ℕ ↦
        (dobrushinAlphaS sₘ s₀Max *
          Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) + 1) / sₘ) atTop
        (𝓝 ((dobrushinAlphaS sₘ s₀Max * Real.exp (β_lim * t) + 1) / sₘ)) :=
      ((hexp.const_mul _).add tendsto_const_nhds).div_const sₘ
    simpa using hcoeff.mul hWS
  have ht4 : Tendsto (fun n : ℕ ↦
      ((dobrushinAlphaGamma sₘ Rₘ s₀Max /
        (sₘ * dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM)) *
        (Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) - 1) + τᵣ) * W_gamma n)
      atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun n : ℕ ↦
        (dobrushinAlphaGamma sₘ Rₘ s₀Max /
          (sₘ * dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM)) *
          (Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) - 1) + τᵣ) atTop
        (𝓝 ((dobrushinAlphaGamma sₘ Rₘ s₀Max / (sₘ * β_lim)) *
          (Real.exp (β_lim * t) - 1) + τᵣ)) :=
      (((tendsto_const_nhds (x := dobrushinAlphaGamma sₘ Rₘ s₀Max)).div
        (hβ.const_mul sₘ) (mul_ne_zero hsₘ.ne' hβ_lim_pos.ne')).mul
        (hexp.sub tendsto_const_nhds)).add tendsto_const_nhds
    simpa using hcoeff.mul hWgamma
  have ht5 : Tendsto (fun n : ℕ ↦
      (1 / (sₘ * (((n + 1 : ℕ) : ℝ) - 1))) *
        ((A_seq n / dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM) *
          (Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) - 1) +
          2 * s₀Max * Real.exp (2 * Rₘ + dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) * Rₘ))
      atTop (𝓝 0) := by
    have h_pref : Tendsto (fun n : ℕ ↦ 1 / (sₘ * (((n + 1 : ℕ) : ℝ) - 1))) atTop (𝓝 0) := by
      have h_lin : Tendsto (fun n : ℕ ↦ sₘ * (((n + 1 : ℕ) : ℝ) - 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hsₘ (tendsto_atTop_add_const_right atTop (-1)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      exact tendsto_const_nhds.div_atTop h_lin
    have hexp2 : Tendsto (fun n : ℕ ↦
        Real.exp (2 * Rₘ + dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t)) atTop
        (𝓝 (Real.exp (2 * Rₘ + β_lim * t))) :=
      (Real.continuous_exp.tendsto (2 * Rₘ + β_lim * t)).comp
        ((hβ.mul_const t).const_add (2 * Rₘ))
    have h_inner : Tendsto (fun n : ℕ ↦
        (A_seq n / dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM) *
          (Real.exp (dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) - 1) +
          2 * s₀Max * Real.exp (2 * Rₘ + dobrushinBetaN (n + 1) sₘ Rₘ σᵣ s₀Max γM * t) * Rₘ) atTop
        (𝓝 ((A_lim / β_lim) * (Real.exp (β_lim * t) - 1) +
          2 * s₀Max * Real.exp (2 * Rₘ + β_lim * t) * Rₘ)) :=
      ((hA.div hβ hβ_lim_pos.ne').mul (hexp.sub tendsto_const_nhds)).add
        ((hexp2.const_mul (2 * s₀Max)).mul_const Rₘ)
    simpa using h_pref.mul h_inner
  have hsum := (((ht1.add ht2).add ht3).add ht4).add ht5
  simp_rw [Real.exp_add] at hsum
  simpa [dobrushinStabilityRhs_def, mul_assoc, mul_left_comm, mul_comm] using hsum

/-! ### Strong law of large numbers for `A(μ̂_N)` and `B(μ̂_Nˣ, μ₀ˣ)` (Eqs. (1003)–(1008)) -/

/-- Almost-sure convergence of `A(μ̂_{n+1}(0))` to `A(μ₀)` (`schneider_article.tex`,
Eq. (1003)). -/
theorem tendsto_dobrushinFunctionalA_empiricalMeasure_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {sₘ Rₘ s₀Max γM : ℝ} {μ₀ : ProbabilityMeasure PhasePt}
    {Z : ℕ → Ω → PhasePt}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (μ₀ : Measure PhasePt) P)
    (hintA : Integrable (fun z : PhasePt ↦
      z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) *
        Real.log (z.2.2.1 / sₘ) +
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ))
      (μ₀ : Measure PhasePt)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ dobrushinFunctionalA sₘ Rₘ s₀Max γM
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt))
      atTop (𝓝 (dobrushinFunctionalA sₘ Rₘ s₀Max γM (μ₀ : Measure PhasePt))) := by
  let f : PhasePt → ℝ := fun z ↦
    z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) *
      Real.log (z.2.2.1 / sₘ) +
    s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ)
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  have hident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ (hZ i).identDistrib (hZ 0)
  have hslln := ProbabilityTheory.strong_law_ae (fun i ↦ f ∘ Z i) ((hZ 0).integrable_comp hintA)
    (fun i j hij ↦ (hindep.indepFun hij).comp hf_meas hf_meas)
    (fun i ↦ (hident i).comp hf_meas)
  filter_upwards [hslln] with ω hω
  have h_int_eq : ∀ n : ℕ,
      dobrushinFunctionalA sₘ Rₘ s₀Max γM
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt) =
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM +
        (1 / (2 * Rₘ)) * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), (f ∘ Z i) ω) := by
    intro n
    rw [dobrushinFunctionalA_def]
    rw [TauCeti.Probability.integral_empiricalMeasure hf_meas.stronglyMeasurable]
    simp [f, smul_eq_mul]
  have h_lim_eq : dobrushinFunctionalA sₘ Rₘ s₀Max γM (μ₀ : Measure PhasePt) =
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM + (1 / (2 * Rₘ)) * P[f ∘ Z 0] := by
    rw [dobrushinFunctionalA_def, ← (hZ 0).integral_comp hf_meas.aestronglyMeasurable]
  rw [h_lim_eq]
  refine (tendsto_const_nhds.add
    ((hω.comp (tendsto_add_atTop_nat 1)).const_mul (1 / (2 * Rₘ)))).congr fun n ↦ ?_
  exact (h_int_eq n).symm

/-- Almost-sure convergence of `B(μ̂_{n+1}ˣ(0), μ₀ˣ)` to `B(μ₀ˣ, μ₀ˣ)` (`schneider_article.tex`,
Eq. (1006)). -/
theorem tendsto_dobrushinFunctionalB_empiricalMeasure_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Rₘ σₓ s₀Max γM : ℝ}
    {μ₀x : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (μ₀x : Measure (EuclideanSpace ℝ (Fin 2))) P)
    (hμ₀_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (μ₀x : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ dobrushinFunctionalB Rₘ σₓ s₀Max γM
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin 2)))
        (μ₀x : Measure (EuclideanSpace ℝ (Fin 2))))
      atTop
      (𝓝 (dobrushinFunctionalB Rₘ σₓ s₀Max γM
        (μ₀x : Measure (EuclideanSpace ℝ (Fin 2)))
        (μ₀x : Measure (EuclideanSpace ℝ (Fin 2))))) := by
  let μ := (μ₀x : Measure (EuclideanSpace ℝ (Fin 2)))
  have hμ₀_norm : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hμ₀_sq).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hμ₀_id : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) μ :=
    hμ₀_norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hμ₀_ker : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ spatialQuadKernel x μ μ) μ := by
    let Ck : ℝ := 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 +
      4 * ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖
    have hker_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ spatialQuadKernel x μ μ) := by
      simp_rw [spatialQuadKernel_def]; fun_prop
    refine ((integrable_const Ck).add ((hμ₀_sq.const_mul 4).add
      (hμ₀_norm.const_mul (4 * ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖)))).mono'
      hker_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [spatialQuadKernel_def]
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    set rad : ℝ := 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x‖ ^ 2 -
      4 * inner ℝ x ((∫ y, y ∂μ) + ∫ y, y ∂μ)
    have hcs : -inner ℝ x ((∫ y, y ∂μ) + ∫ y, y ∂μ) ≤
        ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖ * ‖x‖ := by
      rw [mul_comm]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h_nn : 0 ≤ 4 * ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖ := by positivity
    have hrad_le : rad ≤ Ck + (4 * ‖x‖ ^ 2 + 4 * ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖ * ‖x‖) - 4 := by
      dsimp [rad, Ck]
      linarith
    have hpos_rhs : 0 ≤ Ck + (4 * ‖x‖ ^ 2 + 4 * ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖ * ‖x‖) - 4 := by
      dsimp [Ck]
      have hsq_nn : 0 ≤ ∫ y, ‖y‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hnx : 0 ≤ 4 * ‖x‖ ^ 2 + 4 * ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖ * ‖x‖ := by positivity
      linarith
    have hmax : max rad 0 ≤ Ck + (4 * ‖x‖ ^ 2 + 4 * ‖(∫ y, y ∂μ) + ∫ y, y ∂μ‖ * ‖x‖) - 4 :=
      max_le hrad_le hpos_rhs
    have hrad_bound : Real.sqrt rad ≤ 1 + max rad 0 := by
      have h0 : 0 ≤ Real.sqrt rad := Real.sqrt_nonneg _
      have hsq_le : Real.sqrt rad ^ 2 ≤ max rad 0 := by
        calc Real.sqrt rad ^ 2 ≤ Real.sqrt (max rad 0) ^ 2 := by
              gcongr; exact le_max_left rad 0
          _ = max rad 0 := Real.sq_sqrt (le_max_right rad 0)
      nlinarith
    linarith
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hX i).identDistrib (hX 0)
  have hm_norm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) := by fun_prop
  have hm_sq : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by fun_prop
  have hm_id : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) := measurable_id
  have hm_ker : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ spatialQuadKernel x μ μ) := by
    simp_rw [spatialQuadKernel_def]; fun_prop
  have hslln_norm := ProbabilityTheory.strong_law_ae
    (fun i ↦ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) ∘ X i)
    ((hX 0).integrable_comp hμ₀_norm)
    (fun i j hij ↦ (hindep.indepFun hij).comp hm_norm hm_norm)
    (fun i ↦ (hident i).comp hm_norm)
  have hslln_sq := ProbabilityTheory.strong_law_ae
    (fun i ↦ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∘ X i)
    ((hX 0).integrable_comp hμ₀_sq)
    (fun i j hij ↦ (hindep.indepFun hij).comp hm_sq hm_sq)
    (fun i ↦ (hident i).comp hm_sq)
  have hslln_id := ProbabilityTheory.strong_law_ae
    (fun i ↦ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) ∘ X i)
    ((hX 0).integrable_comp hμ₀_id)
    (fun i j hij ↦ (hindep.indepFun hij).comp hm_id hm_id)
    (fun i ↦ (hident i).comp hm_id)
  have hslln_ker := ProbabilityTheory.strong_law_ae
    (fun i ↦ (fun x : EuclideanSpace ℝ (Fin 2) ↦ spatialQuadKernel x μ μ) ∘ X i)
    ((hX 0).integrable_comp hμ₀_ker)
    (fun i j hij ↦ (hindep.indepFun hij).comp hm_ker hm_ker)
    (fun i ↦ (hident i).comp hm_ker)
  filter_upwards [hslln_norm, hslln_sq, hslln_id, hslln_ker] with ω h_norm h_sq h_id h_ker
  let μn : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
      Measure (EuclideanSpace ℝ (Fin 2)))
  have h_tendsto_norm : Tendsto (fun n ↦ ∫ x, ‖x‖ ∂μn n) atTop (𝓝 (∫ x, ‖x‖ ∂μ)) := by
    rw [← (hX 0).integral_comp hm_norm.aestronglyMeasurable]
    refine (h_norm.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [μn]; rw [TauCeti.Probability.integral_empiricalMeasure hm_norm.stronglyMeasurable]
    simp [smul_eq_mul]
  have h_tendsto_sq : Tendsto (fun n ↦ ∫ x, ‖x‖ ^ 2 ∂μn n) atTop (𝓝 (∫ x, ‖x‖ ^ 2 ∂μ)) := by
    rw [← (hX 0).integral_comp hm_sq.aestronglyMeasurable]
    refine (h_sq.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [μn]; rw [TauCeti.Probability.integral_empiricalMeasure hm_sq.stronglyMeasurable]
    simp [smul_eq_mul]
  have h_tendsto_id : Tendsto (fun n ↦ ∫ x, x ∂μn n) atTop (𝓝 (∫ x, x ∂μ)) := by
    rw [← (hX 0).integral_comp hm_id.aestronglyMeasurable]
    refine (h_id.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [μn]; rw [TauCeti.Probability.integral_empiricalMeasure hm_id.stronglyMeasurable]
  have h_tendsto_ker0 : Tendsto (fun n ↦ ∫ x, spatialQuadKernel x μ μ ∂μn n) atTop
      (𝓝 (∫ x, spatialQuadKernel x μ μ ∂μ)) := by
    rw [← (hX 0).integral_comp hm_ker.aestronglyMeasurable]
    refine (h_ker.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [μn]; rw [TauCeti.Probability.integral_empiricalMeasure hm_ker.stronglyMeasurable]
    simp [smul_eq_mul]
  have h_ker_diff_zero : Tendsto (fun n ↦
      |∫ x', spatialQuadKernel x' (μn n) μ ∂μn n -
        ∫ x', spatialQuadKernel x' μ μ ∂μn n|) atTop (𝓝 0) := by
    have h_dom : Tendsto (fun n ↦
        Real.sqrt (2 * (2 * |∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ| +
          4 * ‖∫ y, y ∂μn n - ∫ y, y ∂μ‖ * ∫ x', ‖x'‖ ∂μn n))) atTop (𝓝 0) := by
      have h_in : Tendsto (fun n ↦
          2 * (2 * |∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ| +
            4 * ‖∫ y, y ∂μn n - ∫ y, y ∂μ‖ * ∫ x', ‖x'‖ ∂μn n)) atTop (𝓝 0) := by
        have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp h_tendsto_sq).const_mul 2
        have h2 := ((tendsto_iff_norm_sub_tendsto_zero.mp h_tendsto_id).const_mul 4).mul
          h_tendsto_norm
        simpa using (h1.add h2).const_mul 2
      have h0 := (Real.continuous_sqrt.tendsto 0).comp h_in
      rw [Real.sqrt_zero] at h0
      exact h0
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h_dom
    let a_n : ℝ := 2 * |∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ|
    let b_n : ℝ := 4 * ‖∫ y, y ∂μn n - ∫ y, y ∂μ‖
    have ha_n : 0 ≤ a_n := by positivity
    have hb_n : 0 ≤ b_n := by positivity
    have h_pt : ∀ x' : EuclideanSpace ℝ (Fin 2),
        |spatialQuadKernel x' (μn n) μ - spatialQuadKernel x' μ μ| ≤
          Real.sqrt a_n + Real.sqrt b_n * Real.sqrt ‖x'‖ := by
      intro x'
      rw [spatialQuadKernel_def, spatialQuadKernel_def]
      have harg_diff :
          |(2 * ∫ y, ‖y‖ ^ 2 ∂μn n + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μn n) + ∫ y, y ∂μ)) -
            (2 * ∫ y, ‖y‖ ^ 2 ∂μ + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μ) + ∫ y, y ∂μ))| ≤ a_n + b_n * ‖x'‖ := by
        have hrew :
            (2 * ∫ y, ‖y‖ ^ 2 ∂μn n + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μn n) + ∫ y, y ∂μ)) -
            (2 * ∫ y, ‖y‖ ^ 2 ∂μ + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μ) + ∫ y, y ∂μ)) =
            2 * (∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ) -
              4 * inner ℝ x' (∫ y, y ∂μn n - ∫ y, y ∂μ) := by
          have hlin : inner ℝ x' ((∫ y, y ∂μn n) + ∫ y, y ∂μ) -
              inner ℝ x' ((∫ y, y ∂μ) + ∫ y, y ∂μ) =
              inner ℝ x' (∫ y, y ∂μn n - ∫ y, y ∂μ) := by
            rw [← inner_sub_right]
            congr 1
            abel
          linarith
        rw [hrew]
        calc |2 * (∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ) -
                4 * inner ℝ x' (∫ y, y ∂μn n - ∫ y, y ∂μ)|
            ≤ |2 * (∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ)| +
                |4 * inner ℝ x' (∫ y, y ∂μn n - ∫ y, y ∂μ)| := abs_sub _ _
          _ = 2 * |∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ| +
                4 * |inner ℝ x' (∫ y, y ∂μn n - ∫ y, y ∂μ)| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ ≤ a_n + 4 * (‖x'‖ * ‖∫ y, y ∂μn n - ∫ y, y ∂μ‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = a_n + b_n * ‖x'‖ := by dsimp [a_n, b_n]; ring
      have hsqrt_le : Real.sqrt (a_n + b_n * ‖x'‖) ≤
          Real.sqrt a_n + Real.sqrt (b_n * ‖x'‖) := by
        have hsq : Real.sqrt (a_n + b_n * ‖x'‖) ^ 2 ≤
            (Real.sqrt a_n + Real.sqrt (b_n * ‖x'‖)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt ha_n,
            Real.sq_sqrt (by positivity)]
          nlinarith [Real.sqrt_nonneg a_n, Real.sqrt_nonneg (b_n * ‖x'‖)]
        exact le_of_sq_le_sq hsq (by positivity)
      calc |Real.sqrt (2 * ∫ y, ‖y‖ ^ 2 ∂μn n + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μn n) + ∫ y, y ∂μ)) -
            Real.sqrt (2 * ∫ y, ‖y‖ ^ 2 ∂μ + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μ) + ∫ y, y ∂μ))|
          ≤ Real.sqrt |(2 * ∫ y, ‖y‖ ^ 2 ∂μn n + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μn n) + ∫ y, y ∂μ)) -
            (2 * ∫ y, ‖y‖ ^ 2 ∂μ + 2 * ∫ y, ‖y‖ ^ 2 ∂μ + 4 * ‖x'‖ ^ 2 -
              4 * inner ℝ x' ((∫ y, y ∂μ) + ∫ y, y ∂μ))| :=
            abs_sqrt_sub_sqrt_le _ _
        _ ≤ Real.sqrt (a_n + b_n * ‖x'‖) := Real.sqrt_le_sqrt harg_diff
        _ ≤ Real.sqrt a_n + Real.sqrt (b_n * ‖x'‖) := hsqrt_le
        _ = Real.sqrt a_n + Real.sqrt b_n * Real.sqrt ‖x'‖ := by
            rw [Real.sqrt_mul hb_n]
    have h_int_emp : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable g (μn n) := fun g ↦ by
      simp only [μn, TauCeti.Probability.empiricalMeasure_toMeasure]
      exact integrable_finsetSum_measure.mpr fun i _ ↦ (integrable_dirac (by simp)).smul_measure
        (by simp)
    have h_int_a : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt a_n) (μn n) :=
      integrable_const _
    have h_int_b : Integrable (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt b_n * Real.sqrt ‖x'‖) (μn n) := h_int_emp _
    have h_int_k1 : Integrable (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        spatialQuadKernel x' (μn n) μ) (μn n) := h_int_emp _
    have h_int_k2 : Integrable (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        spatialQuadKernel x' μ μ) (μn n) := h_int_emp _
    have h_jensen : ∫ x', Real.sqrt ‖x'‖ ∂μn n ≤ Real.sqrt (∫ x', ‖x'‖ ∂μn n) := by
      have h_avg : ∫ x', Real.sqrt ‖x'‖ ∂μn n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), Real.sqrt ‖X i ω‖ := by
        dsimp [μn]
        rw [TauCeti.Probability.integral_empiricalMeasure (by fun_prop)]
        simp [smul_eq_mul]
      have h_avg_norm : ∫ x', ‖x'‖ ∂μn n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), ‖X i ω‖ := by
        dsimp [μn]
        rw [TauCeti.Probability.integral_empiricalMeasure hm_norm.stronglyMeasurable]
        simp [smul_eq_mul]
      rw [h_avg, h_avg_norm]
      have h_sum_le : ∑ i ∈ Finset.range (n + 1), Real.sqrt ‖X i ω‖ ≤
          Real.sqrt ((n + 1 : ℕ) : ℝ) *
            Real.sqrt (∑ i ∈ Finset.range (n + 1), ‖X i ω‖) := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (n + 1))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt ‖X i ω‖)
        simpa [Real.sq_sqrt (norm_nonneg _)] using hcs
      have h_inv_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), Real.sqrt ‖X i ω‖
          ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt ((n + 1 : ℕ) : ℝ) *
              Real.sqrt (∑ i ∈ Finset.range (n + 1), ‖X i ω‖)) := by gcongr
        _ = Real.sqrt (((n + 1 : ℕ) : ℝ)⁻¹) *
              Real.sqrt (∑ i ∈ Finset.range (n + 1), ‖X i ω‖) := by
            have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [Real.sqrt_inv, ← mul_assoc]
            congr 1
            calc ((n + 1 : ℕ) : ℝ)⁻¹ * Real.sqrt ((n + 1 : ℕ) : ℝ)
                = (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
                    Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [Real.mul_self_sqrt hpos.le]
              _ = ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) *
                    Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [mul_inv]
              _ = (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
                    ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
                  mul_assoc _ _ _
              _ = (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
                  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_one]
        _ = Real.sqrt (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), ‖X i ω‖) :=
            (Real.sqrt_mul h_inv_nonneg _).symm
    have h_sub_le : Real.sqrt a_n + Real.sqrt b_n * Real.sqrt (∫ x', ‖x'‖ ∂μn n) ≤
        Real.sqrt (2 * a_n + 2 * (b_n * ∫ x', ‖x'‖ ∂μn n)) := by
      have h1 : (Real.sqrt a_n + Real.sqrt b_n * Real.sqrt (∫ x', ‖x'‖ ∂μn n)) ^ 2 ≤
          2 * (Real.sqrt a_n ^ 2 + (Real.sqrt b_n * Real.sqrt (∫ x', ‖x'‖ ∂μn n)) ^ 2) :=
        add_sq_le
      have h_int_nn : 0 ≤ ∫ x', ‖x'‖ ∂μn n := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.sq_sqrt ha_n, mul_pow, Real.sq_sqrt hb_n, Real.sq_sqrt h_int_nn] at h1
      have h2 : (Real.sqrt a_n + Real.sqrt b_n * Real.sqrt (∫ x', ‖x'‖ ∂μn n)) ^ 2 ≤
          Real.sqrt (2 * a_n + 2 * (b_n * ∫ x', ‖x'‖ ∂μn n)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        linarith
      exact le_of_sq_le_sq h2 (by positivity)
    calc |∫ x', spatialQuadKernel x' (μn n) μ ∂μn n -
            ∫ x', spatialQuadKernel x' μ μ ∂μn n|
        = |∫ x', (spatialQuadKernel x' (μn n) μ - spatialQuadKernel x' μ μ) ∂μn n| := by
          rw [← integral_sub h_int_k1 h_int_k2]
      _ ≤ ∫ x', |spatialQuadKernel x' (μn n) μ - spatialQuadKernel x' μ μ| ∂μn n := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun x' ↦ spatialQuadKernel x' (μn n) μ - spatialQuadKernel x' μ μ)
      _ ≤ ∫ x', (Real.sqrt a_n + Real.sqrt b_n * Real.sqrt ‖x'‖) ∂μn n :=
          integral_mono (h_int_k1.sub h_int_k2).norm (h_int_a.add h_int_b) h_pt
      _ = Real.sqrt a_n + Real.sqrt b_n * ∫ x', Real.sqrt ‖x'‖ ∂μn n := by
          have : IsProbabilityMeasure (μn n) := by dsimp [μn]; infer_instance
          rw [integral_add h_int_a h_int_b, integral_const, probReal_univ, one_smul,
            integral_const_mul]
      _ ≤ Real.sqrt a_n + Real.sqrt b_n * Real.sqrt (∫ x', ‖x'‖ ∂μn n) := by gcongr
      _ ≤ Real.sqrt (2 * a_n + 2 * (b_n * ∫ x', ‖x'‖ ∂μn n)) := h_sub_le
      _ = Real.sqrt (2 * (2 * |∫ y, ‖y‖ ^ 2 ∂μn n - ∫ y, ‖y‖ ^ 2 ∂μ| +
            4 * ‖∫ y, y ∂μn n - ∫ y, y ∂μ‖ * ∫ x', ‖x'‖ ∂μn n)) := by
          dsimp [a_n, b_n]; congr 1; ring
  have h_ker_tendsto : Tendsto (fun n ↦ ∫ x', spatialQuadKernel x' (μn n) μ ∂μn n) atTop
      (𝓝 (∫ x', spatialQuadKernel x' μ μ ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_ker_diff_zero.add (tendsto_iff_norm_sub_tendsto_zero.mp h_tendsto_ker0))
    rw [Real.norm_eq_abs]
    exact abs_sub_le _ _ _
  have h_sqrt_tendsto : Tendsto (fun n ↦
      Real.sqrt (2 * ∫ x, ‖x‖ ^ 2 ∂μ + 2 * ∫ x, ‖x‖ ^ 2 ∂μn n)) atTop
      (𝓝 (Real.sqrt (2 * ∫ x, ‖x‖ ^ 2 ∂μ + 2 * ∫ x, ‖x‖ ^ 2 ∂μ))) :=
    (Real.continuous_sqrt.tendsto _).comp
      ((h_tendsto_sq.const_mul 2).const_add (2 * ∫ x, ‖x‖ ^ 2 ∂μ))
  have h_tot := (((tendsto_const_nhds (x := 4 * ∫ x, ‖x‖ ∂μ)).add h_sqrt_tendsto).add
    h_ker_tendsto).const_mul (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2)
  simp_rw [dobrushinFunctionalB_def]
  exact h_tot

/-! ### Varadarajan convergence of the four initial marginals (Eqs. (1014)–(1025)) -/

/-- Almost-sure convergence in `W₁`/`W₂` of the four initial empirical marginals
`μ̂_{n+1}ˢ(0), μ̂_{n+1}ˣ(0), μ̂_{n+1}ˢ(0), μ̂_{n+1}ᵞ(0)` (`schneider_article.tex`,
Eqs. (1014)–(1025)). -/
theorem tendsto_marginal_wassersteinEDist_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ : ProbabilityMeasure PhasePt}
    {Z : ℕ → Ω → PhasePt}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (μ₀ : Measure PhasePt) P)
    (hs_mom : TauCeti.HasFiniteMoment 1
      ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.1)))
    (hx_mom : TauCeti.HasFiniteMoment 2
      ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
    (hS_mom : TauCeti.HasFiniteMoment 1
      ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.2.1)))
    (hγ_mom : TauCeti.HasFiniteMoment 1
      ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.2.2))) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ (Z i ω).1) n : Measure ℝ)
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.1))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasure (fun i ↦ (Z i ω).2.1) n :
          Measure (EuclideanSpace ℝ (Fin 2)))
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ (Z i ω).2.2.1) n : Measure ℝ)
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.2.1))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ (Z i ω).2.2.2) n : Measure ℝ)
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.2.2))) atTop (𝓝 0) := by
  have hm_s : Measurable (fun z : PhasePt ↦ z.1) := by fun_prop
  have hm_x : Measurable (fun z : PhasePt ↦ z.2.1) := by fun_prop
  have hm_S : Measurable (fun z : PhasePt ↦ z.2.2.1) := by fun_prop
  have hm_γ : Measurable (fun z : PhasePt ↦ z.2.2.2) := by fun_prop
  let μs : ProbabilityMeasure ℝ := ⟨(μ₀ : Measure PhasePt).map (fun z ↦ z.1),
    ⟨by rw [Measure.map_apply hm_s MeasurableSet.univ]; simp⟩⟩
  let μx : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(μ₀ : Measure PhasePt).map (fun z ↦ z.2.1),
      ⟨by rw [Measure.map_apply hm_x MeasurableSet.univ]; simp⟩⟩
  let μS : ProbabilityMeasure ℝ := ⟨(μ₀ : Measure PhasePt).map (fun z ↦ z.2.2.1),
    ⟨by rw [Measure.map_apply hm_S MeasurableSet.univ]; simp⟩⟩
  let μγ : ProbabilityMeasure ℝ := ⟨(μ₀ : Measure PhasePt).map (fun z ↦ z.2.2.2),
    ⟨by rw [Measure.map_apply hm_γ MeasurableSet.univ]; simp⟩⟩
  have h1 := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (P := P)
    (Y := fun i ω ↦ (Z i ω).1) (μ := μs) (p := 1) one_ne_zero (by norm_num) hs_mom
    (hindep.comp (fun _ (z : PhasePt) ↦ z.1) fun _ ↦ hm_s)
    (fun i ↦ ⟨hm_s.comp_aemeasurable (hZ i).aemeasurable, by
      change Measure.map ((fun z : PhasePt ↦ z.1) ∘ Z i) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm_s.aemeasurable (hZ i).aemeasurable,
        (hZ i).map_eq]
      rfl⟩)
  have h2 := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (P := P)
    (Y := fun i ω ↦ (Z i ω).2.1) (μ := μx) (p := 2) two_ne_zero (by norm_num) hx_mom
    (hindep.comp (fun _ (z : PhasePt) ↦ z.2.1) fun _ ↦ hm_x)
    (fun i ↦ ⟨hm_x.comp_aemeasurable (hZ i).aemeasurable, by
      change Measure.map ((fun z : PhasePt ↦ z.2.1) ∘ Z i) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm_x.aemeasurable (hZ i).aemeasurable,
        (hZ i).map_eq]
      rfl⟩)
  have h3 := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (P := P)
    (Y := fun i ω ↦ (Z i ω).2.2.1) (μ := μS) (p := 1) one_ne_zero (by norm_num) hS_mom
    (hindep.comp (fun _ (z : PhasePt) ↦ z.2.2.1) fun _ ↦ hm_S)
    (fun i ↦ ⟨hm_S.comp_aemeasurable (hZ i).aemeasurable, by
      change Measure.map ((fun z : PhasePt ↦ z.2.2.1) ∘ Z i) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm_S.aemeasurable (hZ i).aemeasurable,
        (hZ i).map_eq]
      rfl⟩)
  have h4 := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (P := P)
    (Y := fun i ω ↦ (Z i ω).2.2.2) (μ := μγ) (p := 1) one_ne_zero (by norm_num) hγ_mom
    (hindep.comp (fun _ (z : PhasePt) ↦ z.2.2.2) fun _ ↦ hm_γ)
    (fun i ↦ ⟨hm_γ.comp_aemeasurable (hZ i).aemeasurable, by
      change Measure.map ((fun z : PhasePt ↦ z.2.2.2) ∘ Z i) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm_γ.aemeasurable (hZ i).aemeasurable,
        (hZ i).map_eq]
      rfl⟩)
  filter_upwards [h1, h2, h3, h4] with ω hω1 hω2 hω3 hω4
  exact ⟨hω1, hω2, hω3, hω4⟩

/-! ### Theorem 2 (`schneider_article.tex`, Section 3.3, line 861) -/

/-- **Theorem 2 (`schneider_article.tex`, Section 3.3, lines 845–864)**: Almost-sure convergence
of the empirical population measure `μ̂_N(t)` of an i.i.d. sequence `(s_n^0, x_n, S_n, γ_n) ~ μ₀`
to the macroscopic mean-field measure `μ_∞(t)` in the `1`-Wasserstein metric `W₁` on `ℝ₊* × Θ`,
for every `t ≥ 0`. -/
theorem tendsto_meanFieldLimit_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {sₘ Rₘ σᵣ σₓ ℓ τᵣ s₀Max γM : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hσₓ : 0 < σₓ)
    (hℓ : 0 < ℓ) (hτᵣ : 0 < τᵣ) (hs₀Max_gt : sₘ < s₀Max) (hγM : 0 < γM)
    {μ₀ : ProbabilityMeasure PhasePt}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      sₘ < z.1 ∧ z.1 ≤ s₀Max ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧
        0 < z.2.2.2 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM)
    (hμ₀_int : Integrable (fun z : PhasePt ↦ (Real.log (z.1 / sₘ)) ^ 2)
      (μ₀ : Measure PhasePt))
    (hμ₀x_sq : Integrable (fun z : PhasePt ↦ ‖z.2.1‖ ^ 2)
      (μ₀ : Measure PhasePt))
    (hintA : Integrable (fun z : PhasePt ↦
      z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) *
        Real.log (z.2.2.1 / sₘ) +
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ))
      (μ₀ : Measure PhasePt))
    (hZ_mom : TauCeti.HasFiniteMoment 2 (μ₀ : Measure PhasePt))
    {Z : ℕ → Ω → PhasePt}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (μ₀ : Measure PhasePt) P) :
    let hsupp' : ∀ᵐ z ∂(μ₀ : Measure PhasePt), 0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
      hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1, h.2.2.2.2.2⟩
    ∀ᵐ ω ∂P,
      ∀ (hω_supp : ∀ i : ℕ,
        sₘ < (Z i ω).1 ∧ (Z i ω).1 ≤ s₀Max ∧ (Z i ω).1 < (Z i ω).2.2.1 ∧
          (Z i ω).2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < (Z i ω).2.2.2),
      ∀ t : ℝ, ∀ (ht : 0 ≤ t),
        let μ_inf_t : ProbabilityMeasure PhasePt :=
          ⟨meanFieldMeasure sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t, by
            refine ⟨?_⟩
            rw [meanFieldMeasure_def]
            have hm_inf : Measurable (fun z : PhasePt ↦
                (meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t z.1 z.2, z.2)) := by
              classical
              let U₀ : Set PhasePt := {z' | 0 < z'.1 ∧ z'.2 ∈ ThetaSet sₘ Rₘ γM}
              have hU₀_meas : MeasurableSet U₀ :=
                (isOpen_lt continuous_const continuous_fst).measurableSet.inter
                  ((isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
                    measurable_snd)
              have hcont_U₀ : ContinuousOn (fun z' : PhasePt ↦
                  meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t z'.1 z'.2) U₀ := by
                have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
                  hμ₀_int).choose_spec.1.1
                exact h1.comp
                  (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
                  fun z' hz' ↦ ⟨ht, hz'.1, hz'.2⟩
              have heq_pw : (fun z' : PhasePt ↦
                  meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t z'.1 z'.2) =
                  U₀.piecewise (fun z' : PhasePt ↦
                    meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t z'.1 z'.2)
                    Prod.fst := by
                ext z'; by_cases hz' : z' ∈ U₀
                · simp [Set.piecewise, hz']
                · simp only [Set.piecewise, hz', ↓reduceIte]
                  exact (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
                    hμ₀_int).choose_spec.1.2.2.2.2.2 t z'.1 z'.2 fun h ↦ hz' ⟨h.2.1, h.2.2⟩
              have hm1 : Measurable (fun z' : PhasePt ↦
                  meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t z'.1 z'.2) := by
                rw [heq_pw]
                exact hcont_U₀.measurable_piecewise continuous_fst.continuousOn hU₀_meas
              exact hm1.prodMk measurable_snd
            rw [Measure.map_apply hm_inf MeasurableSet.univ]
            simp⟩
        Tendsto
          (fun n : ℕ ↦
            if hn : 1 ≤ n then
              wassersteinPhaseCost sₘ ℓ τᵣ
                (populationEmpiricalMeasure (by omega : 2 ≤ n + 1) sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
                  (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.1)
                  (fun i : Fin (n + 1) ↦ (Z i.1 ω).1)
                  (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.2.1)
                  (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.2.2)
                  (fun i ↦ (hω_supp i.1).1)
                  (fun i ↦ (hω_supp i.1).2.2.1)
                  (fun i ↦ (hω_supp i.1).2.2.2.1)
                  (fun i ↦ (hω_supp i.1).2.2.2.2) t)
                μ_inf_t
            else 0)
          atTop (𝓝 0) := by
  intro hsupp'
  have hm_x : Measurable (fun z : PhasePt ↦ z.2.1) := by fun_prop
  let μ₀x : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(μ₀ : Measure PhasePt).map (fun z ↦ z.2.1),
      ⟨by rw [Measure.map_apply hm_x MeasurableSet.univ]; simp⟩⟩
  have hμ₀x_sq' : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (μ₀x : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (integrable_map_measure (by fun_prop) hm_x.aemeasurable).mpr hμ₀x_sq
  have hA_ae := tendsto_dobrushinFunctionalA_empiricalMeasure_ae
    (sₘ := sₘ) (Rₘ := Rₘ) (s₀Max := s₀Max) (γM := γM) hindep hZ hintA
  have hB_ae := tendsto_dobrushinFunctionalB_empiricalMeasure_ae
    (Rₘ := Rₘ) (σₓ := σₓ) (s₀Max := s₀Max) (γM := γM) (μ₀x := μ₀x)
    (hindep.comp (fun _ (z : PhasePt) ↦ z.2.1) fun _ ↦ hm_x)
    (fun i ↦ ⟨hm_x.comp_aemeasurable (hZ i).aemeasurable, by
      rw [← AEMeasurable.map_map_of_aemeasurable hm_x.aemeasurable (hZ i).aemeasurable,
        (hZ i).map_eq]
      rfl⟩)
    hμ₀x_sq'
  have hW2_ae := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (P := P)
    (Y := Z) (μ := μ₀) (p := 2) two_ne_zero (by norm_num) hZ_mom hindep hZ
  filter_upwards [hA_ae, hB_ae, hW2_ae] with ω hA hB hW2 hω_supp t ht μ_inf_t
  have hs₀Max_pos : 0 < s₀Max := hsₘ.trans hs₀Max_gt
  have hW2_r : Tendsto (fun n ↦ (TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt)
      (μ₀ : Measure PhasePt)).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hW2
  have hW2_sq : Tendsto (fun n ↦ (TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt)
      (μ₀ : Measure PhasePt)).toReal ^ 2) atTop (𝓝 0) := by
    simpa using hW2_r.pow 2
  have h3B : Tendsto (fun n ↦ 3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
      (TauCeti.Probability.empiricalMeasure (fun i ↦ (Z i ω).2.1) n :
        Measure (EuclideanSpace ℝ (Fin 2)))
      ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1))) atTop
      (𝓝 (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1))
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))) :=
    hB.const_mul 3
  have hrhs := tendsto_dobrushinStabilityRhs_zero
    (ℓ := ℓ) (τᵣ := τᵣ) hsₘ hRₘ hσᵣ hs₀Max_pos hγM hA h3B hW2_r hW2_sq hW2_r hW2_r t
  let rhs_enn : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal
    (dobrushinStabilityRhs (n + 1) sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
      (dobrushinFunctionalA sₘ Rₘ s₀Max γM
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt))
      (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
        (TauCeti.Probability.empiricalMeasure (fun i ↦ (Z i ω).2.1) n :
          Measure (EuclideanSpace ℝ (Fin 2)))
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
      (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt)
        (μ₀ : Measure PhasePt)).toReal
      ((TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt)
        (μ₀ : Measure PhasePt)).toReal ^ 2)
      (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt)
        (μ₀ : Measure PhasePt)).toReal
      (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt)
        (μ₀ : Measure PhasePt)).toReal)
  have hrhs_enn : Tendsto rhs_enn atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hrhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_enn
    (Eventually.of_forall fun _ ↦ zero_le)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  simp only [hn, ↓reduceDIte]
  have hN : 2 ≤ n + 1 := by omega
  have hemp0_eq : (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
      (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.1)
      (fun i : Fin (n + 1) ↦ (Z i.1 ω).1)
      (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.2.1)
      (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.2.2)
      (fun i ↦ (hω_supp i.1).1)
      (fun i ↦ (hω_supp i.1).2.2.1)
      (fun i ↦ (hω_supp i.1).2.2.2.1)
      (fun i ↦ (hω_supp i.1).2.2.2.2) 0 : Measure PhasePt) =
      (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure PhasePt) := by
    have hpt : (fun i : Fin (n + 1) ↦
        (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
          (fun j : Fin (n + 1) ↦ (Z j.1 ω).2.1)
          (fun j : Fin (n + 1) ↦ (Z j.1 ω).1)
          (fun j : Fin (n + 1) ↦ (Z j.1 ω).2.2.1)
          (fun j : Fin (n + 1) ↦ (Z j.1 ω).2.2.2)
          (fun j ↦ (hω_supp j.1).1)
          (fun j ↦ (hω_supp j.1).2.2.1)
          (fun j ↦ (hω_supp j.1).2.2.2.1)
          (fun j ↦ (hω_supp j.1).2.2.2.2) 0 i,
          ((Z i.1 ω).2.1, (Z i.1 ω).2.2.1, (Z i.1 ω).2.2.2))) =
        fun i : Fin (n + 1) ↦ Z i.1 ω := by
      funext i
      rw [congrFun (finitePlantSol_zero hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        (fun j : Fin (n + 1) ↦ (Z j.1 ω).2.1)
        (fun j : Fin (n + 1) ↦ (Z j.1 ω).1)
        (fun j : Fin (n + 1) ↦ (Z j.1 ω).2.2.1)
        (fun j : Fin (n + 1) ↦ (Z j.1 ω).2.2.2)
        (fun j ↦ (hω_supp j.1).1)
        (fun j ↦ (hω_supp j.1).2.2.1)
        (fun j ↦ (hω_supp j.1).2.2.2.1)
        (fun j ↦ (hω_supp j.1).2.2.2.2)) i]
    have heq_fintype : populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.1)
        (fun i : Fin (n + 1) ↦ (Z i.1 ω).1)
        (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.2.1)
        (fun i : Fin (n + 1) ↦ (Z i.1 ω).2.2.2)
        (fun i ↦ (hω_supp i.1).1)
        (fun i ↦ (hω_supp i.1).2.2.1)
        (fun i ↦ (hω_supp i.1).2.2.2.1)
        (fun i ↦ (hω_supp i.1).2.2.2.2) 0 =
        TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ Z i.1 ω) := by
      rw [populationEmpiricalMeasure_def]
      exact congrArg TauCeti.Probability.empiricalMeasureOfFintype hpt
    rw [heq_fintype, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
      TauCeti.Probability.empiricalMeasure_toMeasure, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (↑(n + 1) : ℝ≥0∞)⁻¹ • Measure.dirac (Z k ω)) (n + 1)]
  have hemp_x_eq : (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n :
      Measure PhasePt).map (fun z : PhasePt ↦ z.2.1) =
      (TauCeti.Probability.empiricalMeasure (fun i ↦ (Z i ω).2.1) n :
        Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [TauCeti.Probability.empiricalMeasure_toMeasure,
      TauCeti.Probability.empiricalMeasure_toMeasure]
    refine Finset.induction_on (Finset.range (n + 1)) (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hm_x,
      Measure.map_smul, Measure.map_dirac, ih]
    exact hm_x.aemeasurable
  have hbound := dobrushin_wasserstein_bound hN hsₘ hRₘ hσᵣ hσₓ hℓ hτᵣ hs₀Max_gt hγM
    (x := fun i : Fin (n + 1) ↦ (Z i.1 ω).2.1)
    (fun i ↦ (hω_supp i.1).1) (fun i ↦ (hω_supp i.1).2.1)
    (fun i ↦ (hω_supp i.1).2.2.1) (fun i ↦ (hω_supp i.1).2.2.2.1)
    (fun i ↦ (hω_supp i.1).2.2.2.2) hsupp hμ₀_int hμ₀x_sq ht
  dsimp only at hbound
  rw [hemp0_eq, hemp_x_eq] at hbound
  exact hbound

end

end Papers.arxiv_2207_01748
