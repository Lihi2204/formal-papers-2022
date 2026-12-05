module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F Rousse, M Carlsson, M Ogren, B Kalischer
   Wellander, "The role of super-spreaders in modeling of SARS-CoV-2", arXiv:2212.04545 (v1),
   https://arxiv.org/abs/2212.04545, DOI: https://doi.org/10.1016/j.idm.2022.10.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04545.TransitionMoments

/-!
# Convergence of Agent-Based Model 1 to Discrete Deterministic SEIR

This module completes the proof of the main theoretical convergence results of Rousse, Carlsson,
Ögren, and Kalischer Wellander (`arXiv:2212.04545v1`):
- `abm_tendstoInProbConst_compartments`: inductive convergence in probability of the normalized
  compartment fractions `s(t)`, `e(t)`, `i(t)`, and `r(t)` of Agent-Based Model 1 to the
  discrete deterministic SEIR trajectory `(s_d(t), e_d(t), i_d(t), r_d(t))` (`\eqref{eq:seir2}`)
  for every `t ≤ T` as `N → ∞`, whenever the offspring distribution `ν` has finite variance and
  `α i_d(k) ≤ 1` (`α = γ R₀`) for all `k < T`.
- `theorem_t1` (`Theorem t1`, `Appendix A.4`, lines 753–756): simultaneous trajectory convergence
  `lim_{N → ∞} ℙ(Ω_N) = 1` over `t ∈ {1, …, T}`.
- `theorem_t0` (`Theorem t0`, `Section 3.1`, lines 328–330): main-text existence and per-day
  convergence in probability to a discrete deterministic SEIR solution on `{1, …, T}`.
- `theorem_t1_counterexample_t0`: concrete counterexample demonstrating that the sub-saturation
  hypothesis `α i_d(t) < 1` in `Theorem t1` must also cover `t = 0` (`k < T` rather than
  `1 ≤ t ≤ T`).

All declarations are confined to `namespace Papers.arxiv_2212_04545`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2212_04545

public section

/-! ### Initial Condition Bounds at `t = 0` -/

private lemma abmInit_iCount {N : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Finset.univ.filter fun k : Fin N ↦ abmInitState N ε k = .I).card =
      Int.toNat ⌊ε * (N : ℝ)⌋ := by
  set m : ℕ := Int.toNat ⌊ε * (N : ℝ)⌋
  have hfl0 : (0 : ℤ) ≤ ⌊ε * (N : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hmZ : (m : ℤ) = ⌊ε * (N : ℝ)⌋ := Int.toNat_of_nonneg hfl0
  have hflN : ⌊ε * (N : ℝ)⌋ ≤ (N : ℤ) := by
    rw [Int.floor_le_iff]
    have h1 : ε * (N : ℝ) ≤ 1 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg N)
    push_cast
    linarith
  have hmN : m ≤ N := by omega
  have hfeq :
      (Finset.univ.filter fun k : Fin N ↦ abmInitState N ε k = .I) =
      (Finset.univ.filter fun k : Fin N ↦ k.val < m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [abmInitState_apply]
    split_ifs with hlt <;> simp <;> omega
  rw [hfeq]
  have himg : (Finset.univ.filter fun k : Fin N ↦ k.val < m).image Fin.val = Finset.range m := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hr, he⟩ ↦ he ▸ hr, fun hr ↦ ⟨⟨r, lt_of_lt_of_le hr hmN⟩, hr, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma abmInit_frac_bounds {N : ℕ} (hN : 1 ≤ N) {γ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin N → ℕ) (steps : ℕ → StepData N) :
    |sFrac N γ ε x steps 0 - (1 - ε)| ≤ 1 / (N : ℝ) ∧
    eFrac N γ ε x steps 0 = 0 ∧
    |iFrac N γ ε x steps 0 - ε| ≤ 1 / (N : ℝ) ∧
    rFrac N γ ε x steps 0 = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set m : ℕ := Int.toNat ⌊ε * (N : ℝ)⌋
  have hfl0 : (0 : ℤ) ≤ ⌊ε * (N : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hmR : (m : ℝ) = (⌊ε * (N : ℝ)⌋ : ℝ) := by
    have : ((m : ℤ) : ℝ) = (⌊ε * (N : ℝ)⌋ : ℝ) := congrArg Int.cast (Int.toNat_of_nonneg hfl0)
    simpa using this
  have hiC : iCount N γ ε x steps 0 = m := by
    rw [iCount_def, abmState_zero]; exact abmInit_iCount hε0 hε1
  have heC : eCount N γ ε x steps 0 = 0 := by
    rw [eCount_def, abmState_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    simp only [abmInitState_apply]
    split_ifs <;> simp
  have hrC : rCount N γ ε x steps 0 = 0 := by
    rw [rCount_def, abmState_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    simp only [abmInitState_apply]
    split_ifs <;> simp
  have hsumN := abmCount_sum_eq_N N γ ε x steps 0
  have hsC : sCount N γ ε x steps 0 + m = N := by omega
  have hi_bound : |iFrac N γ ε x steps 0 - ε| ≤ 1 / (N : ℝ) := by
    rw [iFrac_def, hiC, hmR, abs_le]
    have hle : (⌊ε * (N : ℝ)⌋ : ℝ) ≤ ε * (N : ℝ) := Int.floor_le _
    have hgt : ε * (N : ℝ) - 1 < (⌊ε * (N : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
    refine ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hNpos]
      have : (-(1 / (N : ℝ)) + ε) * (N : ℝ) = ε * (N : ℝ) - 1 := by field_simp [hNpos.ne']; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hNpos]
      have : (1 / (N : ℝ) + ε) * (N : ℝ) = ε * (N : ℝ) + 1 := by field_simp [hNpos.ne']; ring
      linarith
  have hs_eq : sFrac N γ ε x steps 0 = 1 - iFrac N γ ε x steps 0 := by
    have hsCR : (sCount N γ ε x steps 0 : ℝ) + (m : ℝ) = (N : ℝ) := by exact_mod_cast hsC
    rw [sFrac_def, iFrac_def, hiC]
    field_simp [hNpos.ne']
    linarith
  refine ⟨?_, ?_, hi_bound, ?_⟩
  · have : sFrac N γ ε x steps 0 - (1 - ε) = -(iFrac N γ ε x steps 0 - ε) := by linarith
    rw [this, abs_neg]
    exact hi_bound
  · rw [eFrac_def, heC]; simp
  · rw [rFrac_def, hrC]; simp

private lemma tendstoInProbConst_of_abs_sub_le_inv_succ {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    {X : ∀ N, Ω N → ℝ} {c : ℝ}
    (hb : ∀ N ω, |X N ω - c| ≤ 1 / ((N + 1 : ℕ) : ℝ)) :
    TendstoInProbConst μ X c := by
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  have hev : ∀ᶠ N in atTop, μ N {ω | δ ≤ |X N ω - c|} = 0 := by
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hNgt : 1 / δ < ((N + 1 : ℕ) : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast; linarith
    have hinv : 1 / ((N + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hNgt
      linarith
    have hempty : {ω | δ ≤ |X N ω - c|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (hb N ω).trans_lt hinv
    rw [hempty, measure_empty]
  exact tendsto_nhds_of_eventually_eq hev

private lemma tendstoInProbConst_of_transition_moments {T : ℕ} {ν : PMF ℕ}
    {σ γ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {Y M : ∀ N, ABMSampleSpace (N + 1) T → ℝ}
    (hY_bound : ∀ N ω, |Y N ω| ≤ 1) (hM_bound : ∀ N ω, |M N ω| ≤ 1)
    {mStar : ℝ}
    (hM_prob : TendstoInProbConst
      (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1) M mStar)
    (hexp : ∀ N ≥ 1,
      ∫ ω, Y N ω ∂(abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1) =
        ∫ ω, M N ω ∂(abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1))
    {cSeq : ℕ → ℝ} (hc_lim : Tendsto cSeq atTop (𝓝 0))
    (hvar : ∀ N ≥ 1,
      ProbabilityTheory.variance (Y N) (abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1) ≤
        cSeq N +
          ProbabilityTheory.variance (M N) (abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)) :
    TendstoInProbConst (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1) Y mStar := by
  let μN := fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1
  obtain ⟨hM_mean, hM_var⟩ :=
    (lemma_l1_iff μN (fun _ ↦ measurable_of_abmSampleSpace _) hM_bound mStar).mp hM_prob
  have hY_mean : Tendsto (fun N ↦ ∫ ω, Y N ω ∂(μN N)) atTop (𝓝 mStar) :=
    hM_mean.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hexp N hN).symm⟩)
  have hY_var_ub :
      Tendsto (fun N ↦ cSeq N + ProbabilityTheory.variance (M N) (μN N)) atTop (𝓝 0) := by
    simpa using hc_lim.add hM_var
  have hY_var : Tendsto (fun N ↦ ProbabilityTheory.variance (Y N) (μN N)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY_var_ub
      (Eventually.of_forall fun _ ↦ variance_nonneg _ _)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ hvar N hN⟩)
  exact (lemma_l1_iff μN (fun _ ↦ measurable_of_abmSampleSpace _) hY_bound mStar).mpr
    ⟨hY_mean, hY_var⟩

private lemma compartmentFrac_abs_le_one {N : ℕ} (c : ℕ) (hc : c ≤ N) :
    |(c : ℝ) / (N : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  cases N with
  | zero => simp
  | succ n =>
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hNpos]
    exact_mod_cast hc

/-! ### Per-Day Inductive Convergence of All Four Compartments -/

/-- For any finite horizon `T`, if `ν` has finite variance and `α i_d(k) ≤ 1` (`α = γ R₀`) for
all `k < T`, then each normalized compartment fraction `s(t)`, `e(t)`, `i(t)`, and `r(t)` of
Agent-Based Model 1 converges in probability as `N → ∞` to `s_d(t)`, `e_d(t)`, `i_d(t)`, and
`r_d(t)` for all `t ≤ T` (`Appendix A.4`, `\eqref{trs}`). -/
theorem abm_tendstoInProbConst_compartments {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {σ γ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hi_bound : ∀ k < T, (γ * offspringMean ν) * iDet (γ * offspringMean ν) σ γ ε k ≤ 1) :
    let α := γ * offspringMean ν
    let μN := fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1
    ∀ t ≤ T,
      TendstoInProbConst μN (fun N ω ↦ sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
        (sDet α σ γ ε t) ∧
      TendstoInProbConst μN (fun N ω ↦ eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
        (eDet α σ γ ε t) ∧
      TendstoInProbConst μN (fun N ω ↦ iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
        (iDet α σ γ ε t) ∧
      TendstoInProbConst μN (fun N ω ↦ rFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
        (rDet α σ γ ε t) := by
  intro α μN t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact tendstoInProbConst_of_abs_sub_le_inv_succ μN fun N ω ↦
        (abmInit_frac_bounds (Nat.succ_pos N) hε0 hε1 ω.1 (extendSteps ω.2)).1
    · exact tendstoInProbConst_of_abs_sub_le_inv_succ μN fun N ω ↦ by
        rw [(abmInit_frac_bounds (Nat.succ_pos N) hε0 hε1 ω.1 (extendSteps ω.2)).2.1,
          eDet_zero, sub_self, abs_zero]
        positivity
    · exact tendstoInProbConst_of_abs_sub_le_inv_succ μN fun N ω ↦
        (abmInit_frac_bounds (Nat.succ_pos N) hε0 hε1 ω.1 (extendSteps ω.2)).2.2.1
    · exact tendstoInProbConst_of_abs_sub_le_inv_succ μN fun N ω ↦ by
        rw [(abmInit_frac_bounds (Nat.succ_pos N) hε0 hε1 ω.1 (extendSteps ω.2)).2.2.2,
          rDet_zero, sub_self, abs_zero]
        positivity
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hs_t, he_t, hi_t, hr_t⟩ := ih (Nat.le_of_succ_le ht)
    have hn_prob := proposition_p2 hν hγ0 hγ1 hσ0 hσ1 T t hi_t
    have hmin_eq : min (α * iDet α σ γ ε t) 1 = α * iDet α σ γ ε t :=
      min_eq_left (hi_bound t ht_lt)
    rw [hmin_eq] at hn_prob
    have hns_bound : ∀ N (ω : ABMSampleSpace (N + 1) T),
        |nContactsFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t| ≤ 1 ∧
        |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t| ≤ 1 := by
      intro N ω
      refine ⟨?_, ?_⟩
      · rw [nContactsFrac_def]
        exact compartmentFrac_abs_le_one _ (min_le_right _ (N + 1))
      · rw [sFrac_def]
        exact compartmentFrac_abs_le_one _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    have hns_mean := lemma_l2_expectation μN
      (fun _ ↦ measurable_of_abmSampleSpace _) (fun _ ↦ measurable_of_abmSampleSpace _)
      hns_bound hn_prob hs_t (f := fun a b ↦ a * b) continuous_mul
    have hns_var := lemma_l2_variance μN
      (fun _ ↦ measurable_of_abmSampleSpace _) (fun _ ↦ measurable_of_abmSampleSpace _)
      hns_bound hn_prob hs_t (f := fun a b ↦ a * b) continuous_mul
    have hns_prob :
        TendstoInProbConst μN
          (fun N ω ↦ nContactsFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t *
            sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
          (α * sDet α σ γ ε t * iDet α σ γ ε t) := by
      have hprod_eq :
          (α * iDet α σ γ ε t) * sDet α σ γ ε t = α * sDet α σ γ ε t * iDet α σ γ ε t := by
        ring
      rw [← hprod_eq]
      refine (lemma_l1_iff μN (fun _ ↦ measurable_of_abmSampleSpace _) (R := 1)
        (fun N ω ↦ ?_) _).mpr ⟨hns_mean, hns_var⟩
      rw [abs_mul]
      have h2 := (hns_bound N ω).2
      exact (mul_le_mul_of_nonneg_right (hns_bound N ω).1 (abs_nonneg _)).trans (by linarith)
    have hinv_N_lim : Tendsto (fun N : ℕ ↦ 1 / (((N + 1 : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
      have hrew : (fun N : ℕ ↦ 1 / (((N + 1 : ℕ) : ℝ) - 1)) = (fun N : ℕ ↦ 1 / (N : ℝ)) := by
        ext N; push_cast; ring
      rw [hrew]
      exact tendsto_one_div_atTop_nhds_zero_nat
    have hmSE_prob :
        TendstoInProbConst μN (fun N ω ↦ mSEFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
          (α * sDet α σ γ ε t * iDet α σ γ ε t) := by
      refine tendstoInProbConst_of_transition_moments hσ0 hσ1 hγ0 hγ1
        (fun N ω ↦ by
          rw [mSEFrac_def]
          exact compartmentFrac_abs_le_one _
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
        (fun N ω ↦ by
          rw [abs_mul]
          have h2 := (hns_bound N ω).2
          exact (mul_le_mul_of_nonneg_right (hns_bound N ω).1 (abs_nonneg _)).trans (by linarith))
        hns_prob
        (fun N _ ↦
          (mSEFrac_expectation_and_variance (by omega : 2 ≤ N + 1) ht_lt ν hσ0 hσ1 hγ0 hγ1).1)
        hinv_N_lim
        (fun N _ ↦
          (mSEFrac_expectation_and_variance (by omega : 2 ≤ N + 1) ht_lt ν hσ0 hσ1 hγ0 hγ1).2)
    have hinv_N1_lim : Tendsto (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hrew : (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℝ)) = (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) := by
        ext N; push_cast; rfl
      rw [hrew]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hmEI_prob :
        TendstoInProbConst μN (fun N ω ↦ mEIFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
          (σ * eDet α σ γ ε t) := by
      refine tendstoInProbConst_of_transition_moments hσ0 hσ1 hγ0 hγ1
        (fun N ω ↦ by
          rw [mEIFrac_def]
          exact compartmentFrac_abs_le_one _
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
        (fun N ω ↦ by
          rw [abs_mul, abs_of_nonneg hσ0]
          have he1 : |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t| ≤ 1 := by
            rw [eFrac_def]
            exact compartmentFrac_abs_le_one _
              ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
          exact (mul_le_mul_of_nonneg_right hσ1 (abs_nonneg _)).trans (by linarith))
        (tendstoInProbConst_const_mul μN σ he_t)
        (fun N _ ↦ by
          rw [(mEIFrac_expectation_and_variance (Nat.succ_pos N) ht_lt ν hσ0 hσ1 hγ0 hγ1).1,
            integral_const_mul])
        hinv_N1_lim
        (fun N _ ↦
          (mEIFrac_expectation_and_variance (Nat.succ_pos N) ht_lt ν hσ0 hσ1 hγ0 hγ1).2)
    have hmIR_prob :
        TendstoInProbConst μN (fun N ω ↦ mIRFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t)
          (γ * iDet α σ γ ε t) := by
      refine tendstoInProbConst_of_transition_moments hσ0 hσ1 hγ0 hγ1
        (fun N ω ↦ by
          rw [mIRFrac_def]
          exact compartmentFrac_abs_le_one _
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
        (fun N ω ↦ by
          rw [abs_mul, abs_of_nonneg hγ0]
          have hi1 : |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t| ≤ 1 := by
            rw [iFrac_def]
            exact compartmentFrac_abs_le_one _
              ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
          exact (mul_le_mul_of_nonneg_right hγ1 (abs_nonneg _)).trans (by linarith))
        (tendstoInProbConst_const_mul μN γ hi_t)
        (fun N _ ↦ by
          rw [(mIRFrac_expectation_and_variance (Nat.succ_pos N) ht_lt ν hσ0 hσ1 hγ0 hγ1).1,
            integral_const_mul])
        hinv_N1_lim
        (fun N _ ↦
          (mIRFrac_expectation_and_variance (Nat.succ_pos N) ht_lt ν hσ0 hσ1 hγ0 hγ1).2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hS := tendstoInProbConst_sub μN hs_t hmSE_prob
      refine fun δ hδ ↦ (hS δ hδ).congr fun N ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, sDet_succ,
        (abmFrac_balance (Nat.succ_pos N) γ ε ω.1 (extendSteps ω.2) t).1]
    · have hE := tendstoInProbConst_sub μN (tendstoInProbConst_add μN he_t hmSE_prob) hmEI_prob
      refine fun δ hδ ↦ (hE δ hδ).congr fun N ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, eDet_succ,
        (abmFrac_balance (Nat.succ_pos N) γ ε ω.1 (extendSteps ω.2) t).2.1]
    · have hI := tendstoInProbConst_sub μN (tendstoInProbConst_add μN hi_t hmEI_prob) hmIR_prob
      refine fun δ hδ ↦ (hI δ hδ).congr fun N ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, iDet_succ,
        (abmFrac_balance (Nat.succ_pos N) γ ε ω.1 (extendSteps ω.2) t).2.2.1]
    · have hR := tendstoInProbConst_add μN hr_t hmIR_prob
      refine fun δ hδ ↦ (hR δ hδ).congr fun N ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, rDet_succ,
        (abmFrac_balance (Nat.succ_pos N) γ ε ω.1 (extendSteps ω.2) t).2.2.2]

/-! ### Main Convergence Theorems `Theorem t1` and `Theorem t0` -/

/-- `Theorem t1` (`Appendix A.4`, lines 753–756): assuming the offspring distribution `ν` has
finite variance and `α i_d(k) ≤ 1` (`α = γ R₀`) for all `k < T`, for any fixed `T : ℕ` and
`δ > 0`, the probability that all four normalized compartment fractions `(s(t), e(t), i(t), r(t))`
of Agent-Based Model 1 stay within `δ` of the discrete deterministic SEIR solution
`(s_d(t), e_d(t), i_d(t), r_d(t))` simultaneously for all `t ∈ {1, …, T}` tends to `1` as
`N → ∞`. -/
theorem theorem_t1 {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {σ γ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hi_bound : ∀ k < T, (γ * offspringMean ν) * iDet (γ * offspringMean ν) σ γ ε k ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let α := γ * offspringMean ν
    Tendsto (fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1
      {ω : ABMSampleSpace (N + 1) T | ∀ t ∈ Set.Icc 1 T,
        |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - sDet α σ γ ε t| < δ ∧
        |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - eDet α σ γ ε t| < δ ∧
        |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iDet α σ γ ε t| < δ ∧
        |rFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - rDet α σ γ ε t| < δ})
      atTop (𝓝 1) := by
  intro α
  let μN := fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1
  let Ω_N : ∀ N, Set (ABMSampleSpace (N + 1) T) := fun N ↦
    {ω | ∀ t ∈ Set.Icc 1 T,
      |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - sDet α σ γ ε t| < δ ∧
      |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - eDet α σ γ ε t| < δ ∧
      |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iDet α σ γ ε t| < δ ∧
      |rFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - rDet α σ γ ε t| < δ}
  let bad_t : ∀ N, ℕ → Set (ABMSampleSpace (N + 1) T) := fun N t ↦
    {ω | δ ≤ |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - sDet α σ γ ε t|} ∪
    {ω | δ ≤ |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - eDet α σ γ ε t|} ∪
    {ω | δ ≤ |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iDet α σ γ ε t|} ∪
    {ω | δ ≤ |rFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - rDet α σ γ ε t|}
  have hcomp_sub : ∀ N, (Ω_N N)ᶜ ⊆ ⋃ t ∈ Finset.Icc 1 T, bad_t N t := by
    intro N ω hω
    simp only [Ω_N, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc] at hω
    push Not at hω
    obtain ⟨t, ⟨ht1, htT⟩, hnot⟩ := hω
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨t, ⟨ht1, htT⟩, ?_⟩
    simp only [bad_t, Set.mem_union, Set.mem_ofPred_eq]
    by_contra hall
    push Not at hall
    linarith [hnot hall.1.1.1 hall.1.1.2 hall.1.2, hall.2]
  have hbad_t_lim : ∀ t ∈ Finset.Icc 1 T, Tendsto (fun N ↦ μN N (bad_t N t)) atTop (𝓝 0) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨hs, he, hi, hr⟩ :=
      abm_tendstoInProbConst_compartments hν hσ0 hσ1 hγ0 hγ1 hε0 hε1 T hi_bound t ht.2
    have hsum : Tendsto (fun N ↦
        μN N {ω | δ ≤ |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - sDet α σ γ ε t|} +
        μN N {ω | δ ≤ |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - eDet α σ γ ε t|} +
        μN N {ω | δ ≤ |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iDet α σ γ ε t|} +
        μN N {ω | δ ≤ |rFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - rDet α σ γ ε t|})
        atTop (𝓝 0) := by
      simpa using (((hs δ hδ).add (he δ hδ)).add (hi δ hδ)).add (hr δ hδ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) (fun N ↦ ?_)
    have hu1 := measure_union_le
      ({ω | δ ≤ |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - sDet α σ γ ε t|} ∪
       {ω | δ ≤ |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - eDet α σ γ ε t|} ∪
       {ω | δ ≤ |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iDet α σ γ ε t|})
      {ω | δ ≤ |rFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - rDet α σ γ ε t|} (μ := μN N)
    have hu2 := measure_union_le
      ({ω | δ ≤ |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - sDet α σ γ ε t|} ∪
       {ω | δ ≤ |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - eDet α σ γ ε t|})
      {ω | δ ≤ |iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - iDet α σ γ ε t|} (μ := μN N)
    have hu3 := measure_union_le
      {ω | δ ≤ |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - sDet α σ γ ε t|}
      {ω | δ ≤ |eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t - eDet α σ γ ε t|} (μ := μN N)
    calc
      μN N (bad_t N t) ≤ _ + _ := hu1
      _ ≤ (_ + _) + _ := add_le_add hu2 le_rfl
      _ ≤ ((_ + _) + _) + _ := add_le_add (add_le_add hu3 le_rfl) le_rfl
  have hcompl_lim : Tendsto (fun N ↦ μN N (Ω_N N)ᶜ) atTop (𝓝 0) := by
    have hsum_gen : ∀ s : Finset ℕ,
        (∀ t ∈ s, Tendsto (fun N ↦ μN N (bad_t N t)) atTop (𝓝 0)) →
        Tendsto (fun N ↦ ∑ t ∈ s, μN N (bad_t N t)) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        simp_rw [Finset.sum_insert ha]
        simpa using (hs a (Finset.mem_insert_self a s)).add
          (ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsum_gen (Finset.Icc 1 T) hbad_t_lim)
      (fun _ ↦ bot_le) (fun N ↦ ?_)
    exact (measure_mono (hcomp_sub N)).trans (measure_biUnion_finset_le _ _)
  have hrew : ∀ N, μN N (Ω_N N) = ENNReal.ofReal (1 - (μN N (Ω_N N)ᶜ).toReal) := by
    intro N
    have hm : MeasurableSet (Ω_N N) := trivial
    have hne : μN N (Ω_N N)ᶜ ≠ ⊤ := measure_ne_top _ _
    have hsub : μN N (Ω_N N) = 1 - μN N (Ω_N N)ᶜ := by
      rw [prob_compl_eq_one_sub hm]
      exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    rw [hsub, ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hne]
  have hreal : Tendsto (fun N ↦ 1 - (μN N (Ω_N N)ᶜ).toReal) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N ↦ (μN N (Ω_N N)ᶜ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcompl_lim
    simpa using tendsto_const_nhds.sub h0
  have hfin := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_one] at hfin
  refine hfin.congr fun N ↦ ?_
  exact (hrew N).symm

/-- `Theorem t0` (`Section 3.1`, lines 328–330): assuming the offspring distribution `ν` has finite
variance, for any fixed horizon `T : ℕ` (with `α i_d(k) ≤ 1` for `k < T`), there exists a
discrete-time deterministic SEIR solution `(s_d, e_d, i_d, r_d)` (`\eqref{eq:seir2}`) such that
the normalized compartment fractions `(s(t), e(t), i(t), r(t))` of Agent-Based Model 1 converge
in probability to `(s_d(t), e_d(t), i_d(t), r_d(t))` for every `t ∈ {1, …, T}`. -/
theorem theorem_t0 {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {σ γ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hi_bound : ∀ k < T, (γ * offspringMean ν) * iDet (γ * offspringMean ν) σ γ ε k ≤ 1) :
    let α := γ * offspringMean ν
    let μN := fun N ↦ abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1
    ∃ s_d e_d i_d r_d : ℕ → ℝ,
      (s_d 0 = 1 - ε ∧ e_d 0 = 0 ∧ i_d 0 = ε ∧ r_d 0 = 0) ∧
      (∀ t : ℕ,
        s_d (t + 1) = s_d t - α * s_d t * i_d t ∧
        e_d (t + 1) = e_d t + α * s_d t * i_d t - σ * e_d t ∧
        i_d (t + 1) = i_d t + σ * e_d t - γ * i_d t ∧
        r_d (t + 1) = r_d t + γ * i_d t) ∧
      ∀ t ∈ Set.Icc 1 T,
        TendstoInProbConst μN (fun N ω ↦ sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t) (s_d t) ∧
        TendstoInProbConst μN (fun N ω ↦ eFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t) (e_d t) ∧
        TendstoInProbConst μN (fun N ω ↦ iFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t) (i_d t) ∧
        TendstoInProbConst μN (fun N ω ↦ rFrac (N + 1) γ ε ω.1 (extendSteps ω.2) t) (r_d t) := by
  intro α μN
  refine ⟨sDet α σ γ ε, eDet α σ γ ε, iDet α σ γ ε, rDet α σ γ ε,
    ⟨rfl, rfl, rfl, rfl⟩,
    fun t ↦ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro t ht
  exact abm_tendstoInProbConst_compartments hν hσ0 hσ1 hγ0 hγ1 hε0 hε1 T hi_bound t ht.2

/-! ### Source Erratum Counterexample for `t = 0` in `Theorem t1` -/

/-- Counterexample to the literal range `t = 1, …, N` (omitting `t = 0`) in `Theorem t1`
(`Appendix A.4`, line 754): with `ν = δ_4` (`R₀ = 4`), `σ = 0`, `γ = 3/4` (`α = 3`), and
`ε = 1/2`, the strict inequality `i_d(t) < 1 / α` holds for **all** `t ≥ 1`
(`i_d(t) = (1/2) (1/4)^t ≤ 1/8 < 1/3`), yet at `t = 0` we have `α i_d(0) = 3/2 > 1`, so
`s_d(1) = -1/4 < 0` and `s(1)` does not converge in probability to `s_d(1)`. -/
theorem theorem_t1_counterexample_t0 :
    let ν : PMF ℕ := PMF.pure 4
    let σ : ℝ := 0
    let γ : ℝ := 3 / 4
    let ε : ℝ := 1 / 2
    let α : ℝ := γ * offspringMean ν
    HasFiniteOffspringVariance ν ∧
    (∀ t : ℕ, 1 ≤ t → iDet α σ γ ε t < 1 / α) ∧
    sDet α σ γ ε 1 < 0 ∧
    ¬ TendstoInProbConst
      (fun N ↦ abmMeasure (N + 1) 1 ν σ γ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (fun N ω ↦ sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) 1)
      (sDet α σ γ ε 1) := by
  intro ν σ γ ε α
  have hmean : offspringMean ν = 4 := by
    rw [offspringMean_def, tsum_eq_single 4]
    · simp [ν]
    · intro n hn; simp [ν, hn]
  have hfin : HasFiniteOffspringVariance ν := by
    change Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ν n).toReal)
    refine summable_of_ne_finset_zero (s := {4}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [ν, hn]
  have hα : α = 3 := by dsimp only [α, γ]; rw [hmean]; norm_num
  have hi_formula : ∀ t : ℕ, iDet α σ γ ε t = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp [ε]
    | succ t ih =>
      rw [iDet_succ, ih]
      dsimp only [σ, γ]
      ring
  have hi_lt : ∀ t : ℕ, 1 ≤ t → iDet α σ γ ε t < 1 / α := by
    intro t ht
    rw [hi_formula, hα]
    have hpow : (1 / 4 : ℝ) ^ t ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    linarith
  have hs1 : sDet α σ γ ε 1 = -1 / 4 := by
    rw [sDet_succ, sDet_zero, iDet_zero, hα]
    dsimp only [ε]
    norm_num
  refine ⟨hfin, hi_lt, by linarith, fun hconv ↦ ?_⟩
  have h1_all : ∀ N : ℕ,
      abmMeasure (N + 1) 1 ν σ γ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        {ω | (1 / 8 : ℝ) ≤ |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) 1 - sDet α σ γ ε 1|} = 1 := by
    intro N
    have huniv :
        {ω : ABMSampleSpace (N + 1) 1 |
          (1 / 8 : ℝ) ≤ |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) 1 - sDet α σ γ ε 1|} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hs1]
      have hs0 : 0 ≤ sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) 1 := by
        rw [sFrac_def]; positivity
      have habs : |sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) 1 - (-1 / 4 : ℝ)| =
          sFrac (N + 1) γ ε ω.1 (extendSteps ω.2) 1 + 1 / 4 := by
        rw [abs_of_nonneg (by linarith)]; ring
      linarith
    rw [huniv, measure_univ]
  have hlim := hconv (1 / 8) (by norm_num)
  simp_rw [h1_all] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hlim)

end

end Papers.arxiv_2212_04545
