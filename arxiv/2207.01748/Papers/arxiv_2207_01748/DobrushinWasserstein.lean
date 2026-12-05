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

public import Papers.arxiv_2207_01748.DobrushinGronwall
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Dobrushin Wasserstein Stability Inequality (`W₁` Bound, Eq. (27))

Formalization of Section 3.3, Eq. (27) (`schneider_article.tex`, lines 920–970) of Della Noce and
Cournède (`arXiv:2207.01748`):

* `Papers.arxiv_2207_01748.dobrushin_coupling_wasserstein_bound` — `W₁(μ̂_N(t), μ_∞(t))` bound
  via the pushed-forward coupling `π_t` for any initial coupling `π₀ ∈ Π(μ̂_N(0), μ₀)`.
* `Papers.arxiv_2207_01748.dobrushin_wasserstein_bound` — intrinsic Dobrushin `W₁` stability
  bound in terms of the `2`-Wasserstein distance `W₂(μ̂_N(0), μ₀)` on `ℝ₊* × Θ`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-- **Section 3.3 (`schneider_article.tex`, Eq. (27))**: Dobrushin `W₁` stability inequality
along any initial coupling `π₀ ∈ Π(μ̂_N(0), μ₀)`. -/
theorem dobrushin_coupling_wasserstein_bound {N : ℕ} (hN : 2 ≤ N)
    {sₘ Rₘ σᵣ σₓ ℓ τᵣ s₀Max γM : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hσₓ : 0 < σₓ)
    (hℓ : 0 < ℓ) (hτᵣ : 0 < τᵣ) (hs₀Max_gt : sₘ < s₀Max) (hγM : 0 < γM)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {s₀ S γ : Fin N → ℝ}
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_sMax : ∀ i, s₀ i ≤ s₀Max)
    (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      sₘ < z.1 ∧ z.1 ≤ s₀Max ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧
        0 < z.2.2.2 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (hμ₀x_sq : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ‖z.2.1‖ ^ 2) μ₀)
    {π₀ : Measure ((ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ×
      (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))}
    (hπ₀ : TauCeti.IsCoupling π₀
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ 0 :
        Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
      (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    let hsupp' : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
        0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
      hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1, h.2.2.2.2.2⟩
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
    wassersteinPhaseCost sₘ ℓ τᵣ
        (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ t)
        μ_inf_t ≤
      ENNReal.ofReal (dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
        (dobrushinFunctionalA sₘ Rₘ s₀Max γM
          (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt))
        (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
          ((populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
        (∫ w, |w.1.1 - w.2.1| ∂π₀)
        (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀)
        (∫ w, |w.1.2.2.1 - w.2.2.2.1| ∂π₀)
        (∫ w, |w.1.2.2.2 - w.2.2.2.2| ∂π₀)) := by
  intro hsupp' μ_inf_t
  have hsupp_pt : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
    hsupp.mono fun _ hz ↦ ⟨hz.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.2⟩
  let s_inf := meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
  let T_emp : PhasePt → PhasePt := fun z ↦
    (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ z.1 z.2 t, z.2)
  let T_inf : PhasePt → PhasePt := fun z ↦ (s_inf t z.1 z.2, z.2)
  have hm_emp : Measurable T_emp :=
    measurable_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t
  have hm_inf : Measurable T_inf := by
    classical
    let U₀ : Set PhasePt := {z' | 0 < z'.1 ∧ z'.2 ∈ ThetaSet sₘ Rₘ γM}
    have hU₀_meas : MeasurableSet U₀ :=
      (isOpen_lt continuous_const continuous_fst).measurableSet.inter
        ((isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
          measurable_snd)
    have hcont_U₀ : ContinuousOn (fun z' : PhasePt ↦ s_inf t z'.1 z'.2) U₀ := by
      have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
        hμ₀_int).choose_spec.1.1
      exact h1.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
        fun z' hz' ↦ ⟨ht, hz'.1, hz'.2⟩
    have heq_pw : (fun z' : PhasePt ↦ s_inf t z'.1 z'.2) =
        U₀.piecewise (fun z' : PhasePt ↦ s_inf t z'.1 z'.2) Prod.fst := by
      ext z'; by_cases hz' : z' ∈ U₀
      · simp [Set.piecewise, hz']
      · simp only [Set.piecewise, hz', ↓reduceIte]
        exact (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
          hμ₀_int).choose_spec.1.2.2.2.2.2 t z'.1 z'.2 fun h ↦ hz' ⟨h.2.1, h.2.2⟩
    have hm1 : Measurable (fun z' : PhasePt ↦ s_inf t z'.1 z'.2) := by
      rw [heq_pw]
      exact hcont_U₀.measurable_piecewise continuous_fst.continuousOn hU₀_meas
    exact hm1.prodMk measurable_snd
  let π_t : Measure (PhasePt × PhasePt) :=
    π₀.map (fun w : PhasePt × PhasePt ↦ (T_emp w.1, T_inf w.2))
  have hm_pair : Measurable (fun w : PhasePt × PhasePt ↦ (T_emp w.1, T_inf w.2)) :=
    (hm_emp.comp measurable_fst).prodMk (hm_inf.comp measurable_snd)
  have hπ_t : TauCeti.IsCoupling π_t
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ t : Measure PhasePt)
      (μ_inf_t : Measure PhasePt) := by
    refine ⟨?_, ?_⟩
    · dsimp [π_t]
      rw [Measure.fst, Measure.map_map measurable_fst hm_pair]
      have hcomp : Prod.fst ∘ (fun w : PhasePt × PhasePt ↦ (T_emp w.1, T_inf w.2)) =
          T_emp ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hm_emp measurable_fst, ← Measure.fst, hπ₀.fst_eq,
        populationEmpiricalMeasure_eq_map_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
          x s₀ S γ hs₀_low hs₀_high hS_high hγ t,
        ProbabilityMeasure.toMeasure_map]
    · dsimp [π_t, μ_inf_t, T_inf, s_inf]; rw [meanFieldMeasure_def]
      rw [Measure.snd, Measure.map_map measurable_snd hm_pair]
      have hcomp : Prod.snd ∘ (fun w : PhasePt × PhasePt ↦
          (T_emp w.1, meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t w.2.1 w.2.2,
            w.2.2)) =
          (fun z : PhasePt ↦
            (meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t z.1 z.2, z.2)) ∘
            Prod.snd := rfl
      have hm_inf' : Measurable (fun z : PhasePt ↦
          (meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int t z.1 z.2, z.2)) := hm_inf
      rw [hcomp, ← Measure.map_map hm_inf' measurable_snd, ← Measure.snd, hπ₀.snd_eq]
  have hcost_le := wassersteinPhaseCost_le_of_isCoupling (sₘ := sₘ) (ℓ := ℓ) (τᵣ := τᵣ) hπ_t
  have h_lint_eq : ∫⁻ u, ENNReal.ofReal (phaseDist sₘ ℓ τᵣ u.1 u.2) ∂π_t =
      ∫⁻ w, ENNReal.ofReal (phaseDist sₘ ℓ τᵣ (T_emp w.1) (T_inf w.2)) ∂π₀ := by
    dsimp [π_t]
    rw [lintegral_map (by
      simp only [phaseDist_def, thetaDist_def]
      fun_prop) hm_pair]
  have hπ₀_prob : IsProbabilityMeasure π₀ := by
    refine ⟨?_⟩
    have := congrArg (fun m ↦ m univ) hπ₀.fst_eq
    simpa [Measure.fst_apply] using this
  let μ_emp0 : Measure PhasePt :=
    (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt)
  have h_emp0_int : ∀ g : PhasePt → ℝ, Integrable g μ_emp0 := fun g ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hN0 : N ≠ 0 := by omega
    dsimp only [μ_emp0]; rw [populationEmpiricalMeasure_def]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp [hN0])
  have hsupp_Ioo : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      z.1 ∈ Ioo sₘ (sₘ * Real.exp Rₘ) ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
    hsupp_pt.mono fun z hz ↦ ⟨⟨hz.1, hz.2.1.trans hz.2.2.1⟩, hz.2.2.2⟩
  have hint_gap : Integrable (fun w : PhasePt × PhasePt ↦
      |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 t - s_inf t w.2.1 w.2.2|) π₀ := by
    have h1 : Integrable (fun w : PhasePt × PhasePt ↦
        empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 t) π₀ :=
      hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦
        empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 t))
    have h2 : Integrable (fun w : PhasePt × PhasePt ↦ s_inf t w.2.1 w.2.2) π₀ := by
      refine hπ₀.integrable_comp_snd (f := fun z' : PhasePt ↦ s_inf t z'.1 z'.2) ?_
      refine (integrable_const (sₘ * Real.exp Rₘ)).mono' ?_ ?_
      · exact (hm_inf.fst).aestronglyMeasurable
      · filter_upwards [hsupp_pt] with z' ⟨hz'1, hz'2, _, hz'θ⟩
        obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
          ht hz'1 hz'θ hz'2
        have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
        rw [Real.norm_of_nonneg (hsₘ.trans hlo).le]
        exact hhi.le.trans hθ'.1.2
    exact (h1.sub h2).abs
  have hint_x : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖) π₀ := by
    have hw1_sq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1‖ ^ 2) π₀ :=
      hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ ‖z.2.1‖ ^ 2))
    have hw2_sq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.2.2.1‖ ^ 2) π₀ :=
      hπ₀.integrable_comp_snd hμ₀x_sq
    have hsq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖ ^ 2) π₀ := by
      refine ((hw1_sq.const_mul 2).add (hw2_sq.const_mul 2)).mono' (by fun_prop)
        (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le w.1.2.1 w.2.2.1
      have hsq' : ‖w.1.2.1 - w.2.2.1‖ ^ 2 ≤ (‖w.1.2.1‖ + ‖w.2.2.1‖) ^ 2 := by gcongr
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖w.1.2.1‖ - ‖w.2.2.1‖)]
    refine ((integrable_const (1 : ℝ)).add hsq).mono' (by fun_prop)
      (Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖w.1.2.1 - w.2.2.1‖ - 1)]
  have hint_S : Integrable (fun w : PhasePt × PhasePt ↦ |w.1.2.2.1 - w.2.2.2.1|) π₀ := by
    have h1 := hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ z.2.2.1))
    have h2 : Integrable (fun w : PhasePt × PhasePt ↦ w.2.2.2.1) π₀ := by
      refine hπ₀.integrable_comp_snd (f := fun z : PhasePt ↦ z.2.2.1) ?_
      refine (integrable_const (sₘ * Real.exp Rₘ)).mono' (by fun_prop) ?_
      filter_upwards [hsupp_pt] with z hz
      rw [Real.norm_of_nonneg (hsₘ.trans (hz.1.trans hz.2.1)).le]
      exact hz.2.2.1.le
    exact (h1.sub h2).abs
  have hint_gamma : Integrable (fun w : PhasePt × PhasePt ↦ |w.1.2.2.2 - w.2.2.2.2|) π₀ := by
    have h1 := hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ z.2.2.2))
    have h2 : Integrable (fun w : PhasePt × PhasePt ↦ w.2.2.2.2) π₀ := by
      refine hπ₀.integrable_comp_snd (f := fun z : PhasePt ↦ z.2.2.2) ?_
      refine (integrable_const γM).mono' (by fun_prop) ?_
      filter_upwards [hsupp_pt] with z hz
      have hθ := hz.2.2.2; simp only [mem_thetaSet_iff] at hθ
      rw [Real.norm_of_nonneg hθ.2.1]; exact hθ.2.2
    exact (h1.sub h2).abs
  have hint_phase : Integrable (fun w : PhasePt × PhasePt ↦
      phaseDist sₘ ℓ τᵣ (T_emp w.1) (T_inf w.2)) π₀ := by
    dsimp [T_emp, T_inf]; simp_rw [phaseDist_def, thetaDist_def]
    exact (hint_gap.div_const sₘ).add
      (((hint_x.div_const ℓ).add (hint_S.div_const sₘ)).add (hint_gamma.const_mul τᵣ))
  rw [h_lint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_phase
    (Eventually.of_forall fun w ↦ phaseDist_nonneg hsₘ hℓ hτᵣ _ _)] at hcost_le
  refine hcost_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlin : ∫ w : PhasePt × PhasePt, phaseDist sₘ ℓ τᵣ (T_emp w.1) (T_inf w.2) ∂π₀ =
      (∫ w : PhasePt × PhasePt,
        |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 t - s_inf t w.2.1 w.2.2| ∂π₀) / sₘ +
      ((∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ∂π₀) / ℓ +
        (∫ w : PhasePt × PhasePt, |w.1.2.2.1 - w.2.2.2.1| ∂π₀) / sₘ +
        τᵣ * ∫ w : PhasePt × PhasePt, |w.1.2.2.2 - w.2.2.2.2| ∂π₀) := by
    have h1 := integral_add (hint_gap.div_const sₘ)
      (((hint_x.div_const ℓ).add (hint_S.div_const sₘ)).add (hint_gamma.const_mul τᵣ))
    have h2 := integral_add ((hint_x.div_const ℓ).add (hint_S.div_const sₘ))
      (hint_gamma.const_mul τᵣ)
    have h3 := integral_add (hint_x.div_const ℓ) (hint_S.div_const sₘ)
    simp only [Pi.add_apply, integral_div, MeasureTheory.integral_const_mul] at h1 h2 h3
    dsimp only [T_emp, T_inf]; simp_rw [phaseDist_def, thetaDist_def]
    rw [h1, h2, h3]
  rw [hlin]
  have hgron := dobrushin_gap_gronwall hN hsₘ hRₘ hσᵣ hσₓ hs₀Max_gt hγM
    hs₀_low hs₀_sMax hs₀_high hS_high hγ hsupp hμ₀_int hμ₀x_sq hπ₀ ht
  have hx_cs : (∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ∂π₀) / ℓ ≤
      Real.sqrt (∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) / ℓ := by
    have hw1_sq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1‖ ^ 2) π₀ :=
      hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ ‖z.2.1‖ ^ 2))
    have hw2_sq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.2.2.1‖ ^ 2) π₀ :=
      hπ₀.integrable_comp_snd hμ₀x_sq
    have hsq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖ ^ 2) π₀ := by
      refine ((hw1_sq.const_mul 2).add (hw2_sq.const_mul 2)).mono' (by fun_prop)
        (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le w.1.2.1 w.2.2.1
      have hsq' : ‖w.1.2.1 - w.2.2.1‖ ^ 2 ≤ (‖w.1.2.1‖ + ‖w.2.2.1‖) ^ 2 := by gcongr
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖w.1.2.1‖ - ‖w.2.2.1‖)]
    set mx : ℝ := ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ∂π₀
    have hmx_nn : 0 ≤ mx := integral_nonneg fun _ ↦ norm_nonneg _
    have hvar_int : Integrable (fun w : PhasePt × PhasePt ↦
        (‖w.1.2.1 - w.2.2.1‖ - mx) ^ 2) π₀ := by
      have heq : (fun w : PhasePt × PhasePt ↦ (‖w.1.2.1 - w.2.2.1‖ - mx) ^ 2) =
          fun w ↦ ‖w.1.2.1 - w.2.2.1‖ ^ 2 - (2 * mx) * ‖w.1.2.1 - w.2.2.1‖ + mx ^ 2 := by
        ext w; ring
      rw [heq]
      exact (hsq.sub (hint_x.const_mul (2 * mx))).add (integrable_const _)
    have hvar_nn : 0 ≤ ∫ w : PhasePt × PhasePt, (‖w.1.2.1 - w.2.2.1‖ - mx) ^ 2 ∂π₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hvar_eq : ∫ w : PhasePt × PhasePt, (‖w.1.2.1 - w.2.2.1‖ - mx) ^ 2 ∂π₀ =
        (∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) - mx ^ 2 := by
      have heq : (fun w : PhasePt × PhasePt ↦ (‖w.1.2.1 - w.2.2.1‖ - mx) ^ 2) =
          fun w ↦ ‖w.1.2.1 - w.2.2.1‖ ^ 2 - (2 * mx) * ‖w.1.2.1 - w.2.2.1‖ + mx ^ 2 := by
        ext w; ring
      rw [heq, integral_add _ (integrable_const _),
        integral_sub hsq (hint_x.const_mul (2 * mx)), integral_const_mul, integral_const]
      · simp [mx]; ring
      · exact hsq.sub (hint_x.const_mul (2 * mx))
    have hmx_sq : mx ^ 2 ≤ ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀ := by linarith
    have hcs : mx ≤ Real.sqrt (∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) := by
      calc mx = Real.sqrt (mx ^ 2) := (Real.sqrt_sq hmx_nn).symm
        _ ≤ Real.sqrt (∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) :=
          Real.sqrt_le_sqrt hmx_sq
    exact div_le_div_of_nonneg_right hcs hℓ.le
  have h_gap_div : (∫ w : PhasePt × PhasePt,
      |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 t - s_inf t w.2.1 w.2.2| ∂π₀) / sₘ ≤
      _ / sₘ := div_le_div_of_nonneg_right hgron hsₘ.le
  rw [dobrushinStabilityRhs_def]
  have h_alg :
      ((2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
        Real.exp (2 * Rₘ) * ∫ w, |w.1.1 - w.2.1| ∂π₀ +
        dobrushinAlphaS sₘ s₀Max * ∫ w, |w.1.2.2.1 - w.2.2.2.1| ∂π₀) *
        Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) / sₘ +
      ((dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0 / ((N : ℝ) - 1) +
        3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) *
          Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) +
        dobrushinAlphaGamma sₘ Rₘ s₀Max * ∫ w, |w.1.2.2.2 - w.2.2.2.2| ∂π₀) /
        dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM) *
        (Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) - 1) / sₘ +
      Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) / ℓ +
      (∫ w, |w.1.2.2.1 - w.2.2.2.1| ∂π₀) / sₘ +
      τᵣ * ∫ w, |w.1.2.2.2 - w.2.2.2.2| ∂π₀ =
      (Real.exp (2 * Rₘ) / sₘ) * (∫ w, |w.1.1 - w.2.1| ∂π₀) *
        Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) +
      (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) /
          (sₘ * dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM) *
          (Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) - 1) + 1 / ℓ) *
        Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) +
      ((dobrushinAlphaS sₘ s₀Max *
          Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) + 1) / sₘ) *
        (∫ w, |w.1.2.2.1 - w.2.2.2.1| ∂π₀) +
      ((dobrushinAlphaGamma sₘ Rₘ s₀Max /
          (sₘ * dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM)) *
          (Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) - 1) + τᵣ) *
        (∫ w, |w.1.2.2.2 - w.2.2.2.2| ∂π₀) +
      (1 / (sₘ * ((N : ℝ) - 1))) *
        ((dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0 /
            dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM) *
            (Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) - 1) +
          2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ *
            Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  dsimp only [μ_emp0] at h_alg
  rw [add_div] at h_gap_div
  linarith [h_gap_div, hx_cs, h_alg]

/-- **Section 3.3 (`schneider_article.tex`, Eq. (27))**: Intrinsic Dobrushin `W₁` stability
bound in terms of the `2`-Wasserstein distance `W₂(μ̂_N(0), μ₀)` on `ℝ₊* × Θ`. -/
theorem dobrushin_wasserstein_bound {N : ℕ} (hN : 2 ≤ N)
    {sₘ Rₘ σᵣ σₓ ℓ τᵣ s₀Max γM : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hσₓ : 0 < σₓ)
    (hℓ : 0 < ℓ) (hτᵣ : 0 < τᵣ) (hs₀Max_gt : sₘ < s₀Max) (hγM : 0 < γM)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {s₀ S γ : Fin N → ℝ}
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_sMax : ∀ i, s₀ i ≤ s₀Max)
    (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      sₘ < z.1 ∧ z.1 ≤ s₀Max ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧
        0 < z.2.2.2 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (hμ₀x_sq : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ‖z.2.1‖ ^ 2) μ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let hsupp' : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
        0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
      hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1, h.2.2.2.2.2⟩
    let μ_emp0 : Measure PhasePt :=
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt)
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
    let W₂ : ℝ := (TauCeti.wassersteinEDist 2 μ_emp0 (μ₀ : Measure PhasePt)).toReal
    wassersteinPhaseCost sₘ ℓ τᵣ
        (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ t)
        μ_inf_t ≤
      ENNReal.ofReal (dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
        (dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0)
        (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
        W₂ (W₂ ^ 2) W₂ W₂) := by
  intro hsupp' μ_emp0 μ_inf_t W₂
  have hsupp_pt : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
    hsupp.mono fun _ hz ↦ ⟨hz.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.2⟩
  have hs₀Max_pos : 0 < s₀Max := hsₘ.trans hs₀Max_gt
  have h_emp0_int : ∀ g : PhasePt → ℝ, Integrable g μ_emp0 := fun g ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hN0 : N ≠ 0 := by omega
    dsimp only [μ_emp0]; rw [populationEmpiricalMeasure_def]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp [hN0])
  -- Show `TauCeti.wassersteinEDist 2 μ_emp0 μ₀ ≠ ⊤` via the independent coupling `μ_emp0.prod μ₀`
  have hW2_ne_top : TauCeti.wassersteinEDist 2 μ_emp0 (μ₀ : Measure PhasePt) ≠ ⊤ := by
    have hprod_coup : TauCeti.IsCoupling (μ_emp0.prod (μ₀ : Measure PhasePt))
        μ_emp0 (μ₀ : Measure PhasePt) :=
      ⟨Measure.fst_prod, Measure.snd_prod⟩
    refine ne_of_lt ((TauCeti.wassersteinEDist_le hprod_coup 2).trans_lt ?_)
    have h_dist_sq_int : Integrable (fun w : PhasePt × PhasePt ↦ dist w.1 w.2 ^ 2)
        (μ_emp0.prod (μ₀ : Measure PhasePt)) := by
      have h1 : Integrable (fun w : PhasePt × PhasePt ↦ dist w.1 0 ^ 2)
          (μ_emp0.prod (μ₀ : Measure PhasePt)) :=
        hprod_coup.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ dist z 0 ^ 2))
      have h2 : Integrable (fun w : PhasePt × PhasePt ↦ dist w.2 0 ^ 2)
          (μ_emp0.prod (μ₀ : Measure PhasePt)) := by
        refine hprod_coup.integrable_comp_snd (f := fun z : PhasePt ↦ dist z 0 ^ 2) ?_
        let C0 : ℝ := (sₘ * Real.exp Rₘ) ^ 2 + γM ^ 2
        refine ((integrable_const C0).add hμ₀x_sq).mono' (by fun_prop) ?_
        filter_upwards [hsupp_pt] with z hz
        have hθ := hz.2.2.2; simp only [mem_thetaSet_iff] at hθ
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hd0 : dist z 0 = max |z.1| (max ‖z.2.1‖ (max |z.2.2.1| |z.2.2.2|)) := by
          rw [dist_zero_right, Prod.norm_def, Prod.norm_def, Prod.norm_def]
          simp only [Real.norm_eq_abs]
        rw [hd0]
        have ha : |z.1| ≤ sₘ * Real.exp Rₘ := by
          rw [abs_of_pos (hsₘ.trans hz.1)]
          exact (hz.2.1.trans hz.2.2.1).le
        have hb : |z.2.2.1| ≤ sₘ * Real.exp Rₘ := by
          rw [abs_of_pos (hsₘ.trans (hz.1.trans hz.2.1))]
          exact hz.2.2.1.le
        have hc : |z.2.2.2| ≤ γM := by
          rw [abs_of_nonneg hθ.2.1]; exact hθ.2.2
        have ha2 : |z.1| ^ 2 ≤ (sₘ * Real.exp Rₘ) ^ 2 := by gcongr
        have hb2 : |z.2.2.1| ^ 2 ≤ (sₘ * Real.exp Rₘ) ^ 2 := by gcongr
        have hc2 : |z.2.2.2| ^ 2 ≤ γM ^ 2 := by gcongr
        have hm1 : max |z.1| (max ‖z.2.1‖ (max |z.2.2.1| |z.2.2.2|)) ^ 2 ≤
            (sₘ * Real.exp Rₘ) ^ 2 + ‖z.2.1‖ ^ 2 + γM ^ 2 := by
          rcases le_total |z.1| (max ‖z.2.1‖ (max |z.2.2.1| |z.2.2.2|)) with h12 | h12
          · rw [max_eq_right h12]
            rcases le_total ‖z.2.1‖ (max |z.2.2.1| |z.2.2.2|) with h23 | h23
            · rw [max_eq_right h23]
              rcases le_total |z.2.2.1| |z.2.2.2| with h34 | h34
              · rw [max_eq_right h34]
                nlinarith [sq_nonneg (sₘ * Real.exp Rₘ), sq_nonneg ‖z.2.1‖]
              · rw [max_eq_left h34]
                nlinarith [sq_nonneg γM, sq_nonneg ‖z.2.1‖]
            · rw [max_eq_left h23]; nlinarith [sq_nonneg (sₘ * Real.exp Rₘ), sq_nonneg γM]
          · rw [max_eq_left h12]; nlinarith [sq_nonneg ‖z.2.1‖, sq_nonneg γM]
        dsimp [C0, Pi.add_apply]; linarith
      refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' (by fun_prop)
        (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : dist w.1 w.2 ≤ dist w.1 0 + dist w.2 0 := dist_triangle_right w.1 w.2 0
      have hsq : dist w.1 w.2 ^ 2 ≤ (dist w.1 0 + dist w.2 0) ^ 2 := by gcongr
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (dist w.1 0 - dist w.2 0)]
    have hmem : MemLp (fun w : PhasePt × PhasePt ↦ dist w.1 w.2) 2
        (μ_emp0.prod (μ₀ : Measure PhasePt)) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr h_dist_sq_int
    change eLpNorm (fun w : PhasePt × PhasePt ↦ edist w.1 w.2) 2
      (μ_emp0.prod (μ₀ : Measure PhasePt)) < ⊤
    change eLpNorm (fun w : PhasePt × PhasePt ↦ dist w.1 w.2) 2
      (μ_emp0.prod (μ₀ : Measure PhasePt)) < ⊤ at hmem
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'] at hmem ⊢
    · simp_rw [edist_dist, eNorm_eq_self, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg dist_nonneg] at hmem ⊢
      exact hmem
    · exact (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable
    · exact (by fun_prop : Continuous fun w : PhasePt × PhasePt ↦ dist w.1 w.2).aestronglyMeasurable
  -- Approximate `W₂` from above by near-optimal couplings `π₀`
  have h_eps : ∀ ε : ℝ, 0 < ε →
      wassersteinPhaseCost sₘ ℓ τᵣ
          (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ t)
          μ_inf_t ≤
        ENNReal.ofReal (dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
          (dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0)
          (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
            (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
            ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
          (W₂ + ε) ((W₂ + ε) ^ 2) (W₂ + ε) (W₂ + ε)) := by
    intro ε hε
    have hlt : TauCeti.wassersteinEDist 2 μ_emp0 (μ₀ : Measure PhasePt) <
        ENNReal.ofReal (W₂ + ε) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hW2_ne_top]
      exact ENNReal.lt_add_right hW2_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨π₀, hπ₀, hπ₀_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
    have hπ₀_prob : IsProbabilityMeasure π₀ := by
      refine ⟨?_⟩
      have := congrArg (fun m ↦ m univ) hπ₀.fst_eq
      simpa [Measure.fst_apply] using this
    have hmem_lp : MemLp (fun w : PhasePt × PhasePt ↦ dist w.1 w.2) 2 π₀ := by
      change eLpNorm (fun w : PhasePt × PhasePt ↦ dist w.1 w.2) 2 π₀ < ⊤
      have hlt_top : eLpNorm (fun z : PhasePt × PhasePt ↦ edist z.1 z.2) 2 π₀ < ⊤ :=
        hπ₀_lt.trans ENNReal.ofReal_lt_top
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'] at hlt_top ⊢
      · simp_rw [edist_dist, eNorm_eq_self, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg dist_nonneg] at hlt_top ⊢
        exact hlt_top
      · exact (by fun_prop : Continuous fun w : PhasePt × PhasePt ↦
          dist w.1 w.2).aestronglyMeasurable
      · exact (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable
    have h_dist_meas : AEStronglyMeasurable (fun w : PhasePt × PhasePt ↦ dist w.1 w.2) π₀ :=
      (by fun_prop : Continuous fun w : PhasePt × PhasePt ↦ dist w.1 w.2).aestronglyMeasurable
    have h_dist_int : Integrable (fun w : PhasePt × PhasePt ↦ dist w.1 w.2) π₀ :=
      hmem_lp.integrable (by norm_num)
    have h_dist_sq_int : Integrable (fun w : PhasePt × PhasePt ↦ dist w.1 w.2 ^ 2) π₀ :=
      (memLp_two_iff_integrable_sq h_dist_meas).mp hmem_lp
    have h_lint_le : ∫⁻ w, ENNReal.ofReal (dist w.1 w.2 ^ 2) ∂π₀ ≤
        ENNReal.ofReal ((W₂ + ε) ^ 2) := by
      have h_rpow : (∫⁻ w, ENNReal.ofReal (dist w.1 w.2) ^ (2 : ℝ) ∂π₀) ^ (1 / (2 : ℝ)) ≤
          ENNReal.ofReal (W₂ + ε) := by
        simp_rw [← edist_dist]
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'] at hπ₀_lt
        · simpa [eNorm_eq_self] using hπ₀_lt.le
        · exact (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable
      have hpow2 := ENNReal.rpow_le_rpow h_rpow (show (0 : ℝ) ≤ 2 by norm_num)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity) 2] at hpow2
      have h_in : (fun w : PhasePt × PhasePt ↦ ENNReal.ofReal (dist w.1 w.2) ^ (2 : ℝ)) =
          fun w ↦ ENNReal.ofReal (dist w.1 w.2 ^ 2) := by
        ext w
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg 2]
      rwa [h_in] at hpow2
    have h_real_sq_le : ∫ w, dist w.1 w.2 ^ 2 ∂π₀ ≤ (W₂ + ε) ^ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal h_dist_sq_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)] at h_lint_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_lint_le
    have h_real_dist_le : ∫ w, dist w.1 w.2 ∂π₀ ≤ W₂ + ε := by
      set m : ℝ := ∫ w, dist w.1 w.2 ∂π₀
      have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ dist_nonneg
      have hvar_int : Integrable (fun w : PhasePt × PhasePt ↦ (dist w.1 w.2 - m) ^ 2) π₀ := by
        have heq : (fun w : PhasePt × PhasePt ↦ (dist w.1 w.2 - m) ^ 2) =
            fun w ↦ dist w.1 w.2 ^ 2 - (2 * m) * dist w.1 w.2 + m ^ 2 := by
          ext w; ring
        rw [heq]
        exact (h_dist_sq_int.sub (h_dist_int.const_mul (2 * m))).add (integrable_const _)
      have hvar_nn : 0 ≤ ∫ w, (dist w.1 w.2 - m) ^ 2 ∂π₀ := integral_nonneg fun _ ↦ sq_nonneg _
      have hvar_eq : ∫ w, (dist w.1 w.2 - m) ^ 2 ∂π₀ = (∫ w, dist w.1 w.2 ^ 2 ∂π₀) - m ^ 2 := by
        have heq : (fun w : PhasePt × PhasePt ↦ (dist w.1 w.2 - m) ^ 2) =
            fun w ↦ dist w.1 w.2 ^ 2 - (2 * m) * dist w.1 w.2 + m ^ 2 := by
          ext w; ring
        rw [heq, integral_add _ (integrable_const _),
          integral_sub h_dist_sq_int (h_dist_int.const_mul (2 * m)),
          integral_const_mul, integral_const]
        · simp [m]; ring
        · exact h_dist_sq_int.sub (h_dist_int.const_mul (2 * m))
      have hm_sq : m ^ 2 ≤ ∫ w, dist w.1 w.2 ^ 2 ∂π₀ := by linarith
      calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
        _ ≤ Real.sqrt (∫ w, dist w.1 w.2 ^ 2 ∂π₀) := Real.sqrt_le_sqrt hm_sq
        _ ≤ Real.sqrt ((W₂ + ε) ^ 2) := Real.sqrt_le_sqrt h_real_sq_le
        _ = W₂ + ε := Real.sqrt_sq (by positivity)
    -- Bound the four coordinate discrepancies by `dist w.1 w.2`
    have hd_s : ∀ w : PhasePt × PhasePt, |w.1.1 - w.2.1| ≤ dist w.1 w.2 := fun w ↦ by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hd_x : ∀ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ≤ dist w.1 w.2 ^ 2 := fun w ↦ by
      have h1 : ‖w.1.2.1 - w.2.2.1‖ ≤ dist w.1 w.2 := by
        rw [← dist_eq_norm, Prod.dist_eq]
        exact (le_max_left _ _).trans (le_max_right _ _)
      gcongr
    have hd_S : ∀ w : PhasePt × PhasePt, |w.1.2.2.1 - w.2.2.2.1| ≤ dist w.1 w.2 := fun w ↦ by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hd_gamma : ∀ w : PhasePt × PhasePt, |w.1.2.2.2 - w.2.2.2.2| ≤ dist w.1 w.2 := fun w ↦ by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hWs_le : ∫ w, |w.1.1 - w.2.1| ∂π₀ ≤ W₂ + ε :=
      (integral_mono (h_dist_int.mono' (by fun_prop) (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hd_s w)) h_dist_int hd_s).trans
        h_real_dist_le
    have hWx2_le : ∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀ ≤ (W₂ + ε) ^ 2 :=
      (integral_mono (h_dist_sq_int.mono' (by fun_prop) (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hd_x w)) h_dist_sq_int hd_x).trans
        h_real_sq_le
    have hWS_le : ∫ w, |w.1.2.2.1 - w.2.2.2.1| ∂π₀ ≤ W₂ + ε :=
      (integral_mono (h_dist_int.mono' (by fun_prop) (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hd_S w)) h_dist_int hd_S).trans
        h_real_dist_le
    have hWgamma_le : ∫ w, |w.1.2.2.2 - w.2.2.2.2| ∂π₀ ≤ W₂ + ε :=
      (integral_mono (h_dist_int.mono' (by fun_prop) (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hd_gamma w)) h_dist_int hd_gamma).trans
        h_real_dist_le
    have hcoup := dobrushin_coupling_wasserstein_bound hN hsₘ hRₘ hσᵣ hσₓ hℓ hτᵣ
      hs₀Max_gt hγM hs₀_low hs₀_sMax hs₀_high hS_high hγ hsupp hμ₀_int hμ₀x_sq hπ₀ ht
    refine hcoup.trans (ENNReal.ofReal_le_ofReal ?_)
    -- Monotonicity of `dobrushinStabilityRhs` in `(W_s, W_x2, W_S, W_gamma)`
    have hβN_pos := dobrushinBetaN_pos (N := N) hsₘ hRₘ hσᵣ hs₀Max_pos hγM
    have hexp_ge1 : 1 ≤ Real.exp (dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM * t) :=
      Real.one_le_exp (mul_nonneg hβN_pos.le ht)
    have hB_nn : 0 ≤ 3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
        (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) := by
      rw [dobrushinFunctionalB_def]
      have h1 : 0 ≤ ∫ x, ‖x‖ ∂((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have h2 : 0 ≤ Real.sqrt
          (∫ x, ‖x‖ ^ 2 ∂((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1))) :=
        Real.sqrt_nonneg _
      have h3 : 0 ≤ ∫ x', spatialQuadKernel x'
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) ∂
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1)) :=
        integral_nonneg fun _ ↦ Real.sqrt_nonneg _
      positivity
    have haS_nn : 0 ≤ dobrushinAlphaS sₘ s₀Max := by rw [dobrushinAlphaS_def]; positivity
    have haG_nn : 0 ≤ dobrushinAlphaGamma sₘ Rₘ s₀Max := by
      rw [dobrushinAlphaGamma_def]
      have : 0 ≤ Real.log (s₀Max / sₘ) := Real.log_nonneg ((one_le_div hsₘ).mpr hs₀Max_gt.le)
      positivity
    have hsqrt_le : Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) ≤ Real.sqrt ((W₂ + ε) ^ 2) :=
      Real.sqrt_le_sqrt hWx2_le
    rw [dobrushinStabilityRhs_def, dobrushinStabilityRhs_def]
    dsimp only
    gcongr
  -- Pass to the limit `ε = 1 / (k + 1) → 0`
  have ht_rhs : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
        (dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0)
        (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
        (W₂ + 1 / ((k : ℝ) + 1)) ((W₂ + 1 / ((k : ℝ) + 1)) ^ 2)
        (W₂ + 1 / ((k : ℝ) + 1)) (W₂ + 1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal (dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
        (dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0)
        (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
        W₂ (W₂ ^ 2) W₂ W₂))) := by
    have h_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h_w : Tendsto (fun k : ℕ ↦ W₂ + 1 / ((k : ℝ) + 1)) atTop (𝓝 W₂) := by
      simpa using tendsto_const_nhds.add h_inv
    have h_w2 : Tendsto (fun k : ℕ ↦ (W₂ + 1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 (W₂ ^ 2)) :=
      h_w.pow 2
    have h_sqrt : Tendsto (fun k : ℕ ↦ Real.sqrt ((W₂ + 1 / ((k : ℝ) + 1)) ^ 2)) atTop
        (𝓝 (Real.sqrt (W₂ ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp h_w2
    have h_real : Tendsto (fun k : ℕ ↦
        dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
          (dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0)
          (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
            (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
            ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
          (W₂ + 1 / ((k : ℝ) + 1)) ((W₂ + 1 / ((k : ℝ) + 1)) ^ 2)
          (W₂ + 1 / ((k : ℝ) + 1)) (W₂ + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t
          (dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0)
          (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
            (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
            ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)))
          W₂ (W₂ ^ 2) W₂ W₂)) := by
      simp only [dobrushinStabilityRhs_def]
      exact (((((tendsto_const_nhds.mul h_w).mul tendsto_const_nhds).add
        (tendsto_const_nhds.mul h_sqrt)).add
        (tendsto_const_nhds.mul h_w)).add
        (tendsto_const_nhds.mul h_w)).add tendsto_const_nhds
    exact (ENNReal.continuous_ofReal.tendsto _).comp h_real
  exact ge_of_tendsto' ht_rhs fun k ↦ h_eps (1 / ((k : ℝ) + 1)) (by positivity)

end

end Papers.arxiv_2207_01748
