module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10578.ScaleInvariance

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2208_10578.DeltaMethod

/-!
# Asymptotic Moments of `τ`-GRA Estimators and Counterexample (`arXiv:2208.10578`)

This module formalizes Theorem 2 (`thm:asymp`, `main.tex:701-715`) of Seth Pettie and Dingyu Wang,
*Simpler and Better Cardinality Estimators for HyperLogLog and PCSA* (`arXiv:2208.10578`),
together with a public counterexample demonstrating the necessity of the negative-moment left-tail
hypothesis and a non-degenerate joint-hypothesis witness.

## Main results

- `thm_asymp`: Theorem 2 (`thm:asymp`, `main.tex:701-715`) under the sharp negative-moment
  left-tail condition `∃ α > 0, Integrable (fun ω ↦ (A 1 ω) ^ (-α)) (P 1)`.
- `thm_asymp_counterexample`: public counterexample under standard Lean axioms showing that a
  strictly positive, bounded, finite-variance `1`-scale-invariant `A` can have infinite extended
  expectation for `tGRAEstimatorStar m 1` at every `m ≥ 1`.
- `thm_asymp_nonvacuous_witness`: non-degenerate two-point witness inhabiting all hypotheses of
  `thm_tscale` and `thm_asymp`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_10578

/-! ### Theorem 2 (`thm:asymp`, `main.tex:701-715`) with sharp left-tail hypothesis -/

/-- Theorem 2 (`thm:asymp`, `main.tex:701-715`, repaired with the sharp negative-moment condition
`∃ α > 0, Integrable (fun ω ↦ (A 1 ω) ^ (-α)) (P 1)`):
for any `τ > 0`, `λ > 0`, and i.i.d. copies `X m lam` of a `τ`-scale-invariant positive
finite-variance variable `A`, the unnormalized and normalized `τ`-GRA estimators satisfy all
three asymptotic mean and normalized-relative-variance identities. -/
theorem thm_asymp
    {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} [∀ lam, IsProbabilityMeasure (P lam)]
    {Ω' : ℕ → Type*} [∀ m, MeasurableSpace (Ω' m)]
    {Q : ∀ m, ℝ → Measure (Ω' m)} [∀ m lam, IsProbabilityMeasure (Q m lam)]
    {A : ℝ → Ω → ℝ} {X : ∀ m, ℝ → Fin m → Ω' m → ℝ} {τ : ℝ}
    (hτ : 0 < τ)
    (hτ_inv : IsTauScaleInvariant τ P A)
    (hA_pos : ∀ᵐ ω ∂(P 1), 0 < A 1 ω)
    (hA_L2 : MemLp (A 1) 2 (P 1))
    (hA_neg : ∃ α : ℝ, 0 < α ∧ Integrable (fun ω ↦ (A 1 ω) ^ (-α)) (P 1))
    (hX_indep : ∀ m lam, 0 < lam → iIndepFun (X m lam) (Q m lam))
    (hX_id : ∀ m lam, 0 < lam → ∀ i : Fin m, IdentDistrib (X m lam i) (A lam) (Q m lam) (P lam))
    {lam : ℝ} (hlam : 0 < lam) :
    let μ := ∫ ω, A 1 ω ∂(P 1)
    let σsq := variance (A 1) (P 1)
    Tendsto (fun m : ℕ ↦ ∫ ω, tGRAEstimatorStar m τ (X m lam) ω ∂(Q m lam))
        atTop (𝓝 (lam * μ ^ (-τ⁻¹))) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
          variance (tGRAEstimatorStar m τ (X m lam)) (Q m lam))
        atTop (𝓝 (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq)) ∧
      Tendsto (fun m : ℕ ↦ ∫ ω, tGRAEstimator m τ μ (X m lam) ω ∂(Q m lam))
        atTop (𝓝 lam) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
          variance (tGRAEstimator m τ μ (X m lam)) (Q m lam))
        atTop (𝓝 (τ⁻¹ ^ 2 * μ ^ (-2 : ℝ) * σsq)) := by
  intro μ σsq
  -- Reduce to `lam = 1` via Theorem 1 (`thm_tscale`)
  have hμ_pos : 0 < μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hA_pos.mono fun _ h ↦ h.le)
      (hA_L2.integrable one_le_two)]
    have hsupp : Function.support (A 1) =ᵐ[P 1] Set.univ := by
      filter_upwards [hA_pos] with ω hω
      simp [Function.mem_support, hω.ne']
    rw [measure_congr hsupp, measure_univ]
    exact zero_lt_one
  have hscale : ∀ m : ℕ, 0 < m →
      IsScaleInvariant (Q m) (fun l ↦ tGRAEstimatorStar m τ (X m l)) := fun m _ ↦
    thm_tscale hτ hτ_inv (hA_pos.mono fun _ h ↦ h.le) (hX_indep m) (hX_id m)
  -- Apply `asymp_indep_array` at `lam = 1`
  obtain ⟨α, hα, hneg_int⟩ := hA_neg
  have hX1_pos : ∀ m (i : Fin m), ∀ᵐ ω ∂(Q m 1), 0 < X m 1 i ω := by
    intro m i
    have hid := hX_id m 1 one_pos i
    have hzero : P 1 {ω | ¬ 0 < A 1 ω} = 0 := by rwa [← ae_iff]
    have hms : MeasurableSet {x : ℝ | ¬ 0 < x} := by
      have : {x : ℝ | ¬ 0 < x} = Iic (0 : ℝ) := by ext x; simp [not_lt]
      rw [this]; exact measurableSet_Iic
    have hpre : Q m 1 {ω | ¬ 0 < X m 1 i ω} = 0 := by
      have h1 : Q m 1 ((X m 1 i) ⁻¹' {x : ℝ | ¬ 0 < x}) = P 1 ((A 1) ⁻¹' {x : ℝ | ¬ 0 < x}) :=
        hid.measure_mem_eq hms
      simpa [Set.preimage] using h1.trans hzero
    rwa [ae_iff]
  have hX1_L2 : ∀ m (i : Fin m), MemLp (X m 1 i) 2 (Q m 1) := fun m i ↦
    (hX_id m 1 one_pos i).memLp_iff.mpr hA_L2
  have hX1_mean : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m 1 i ω ∂(Q m 1))
      atTop (𝓝 μ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ i : Fin m, ∫ ω, X m 1 i ω ∂(Q m 1) = μ := fun i ↦
      (hX_id m 1 one_pos i).integral_eq
    simp [hterm, hmR]
  have hX1_var : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m 1 i) (Q m 1))
      atTop (𝓝 σsq) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ i : Fin m, variance (X m 1 i) (Q m 1) = σsq := fun i ↦
      (hX_id m 1 one_pos i).variance_eq
    simp [hterm, hmR]
  have hX1_neg : ∃ α' : ℝ, 0 < α' ∧ ∃ C_neg : ℝ, ∀ m (i : Fin m),
      Integrable (fun ω ↦ (X m 1 i ω) ^ (-α')) (Q m 1) ∧
        ∫ ω, (X m 1 i ω) ^ (-α') ∂(Q m 1) ≤ C_neg := by
    refine ⟨α, hα, ∫ ω, (A 1 ω) ^ (-α) ∂(P 1), fun m i ↦ ?_⟩
    have hid := (hX_id m 1 one_pos i).comp (measurable_id.pow_const (-α))
    exact ⟨hid.integrable_iff.mpr hneg_int, hid.integral_eq.le⟩
  have hX1_sq_bdd : ∃ C_sq : ℝ, 0 < C_sq ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (X m 1 i ω) ^ 2 ∂(Q m 1) ≤ C_sq := by
    refine ⟨max 1 (∫ ω, (A 1 ω) ^ 2 ∂(P 1)),
      lt_of_lt_of_le one_pos (le_max_left _ _), fun m hm ↦ ?_⟩
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hterm : ∀ i : Fin m, ∫ ω, (X m 1 i ω) ^ 2 ∂(Q m 1) = ∫ ω, (A 1 ω) ^ 2 ∂(P 1) := fun i ↦
      ((hX_id m 1 one_pos i).comp (measurable_id.pow_const 2)).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hmR]
    exact le_max_right _ _
  have hX1_UI : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω in {ω | M < |X m 1 i ω - ∫ ω', X m 1 i ω' ∂(Q m 1)|},
          (X m 1 i ω - ∫ ω', X m 1 i ω' ∂(Q m 1)) ^ 2 ∂(Q m 1) ≤ ε := by
    intro ε hε
    let W : Ω → ℝ := fun ω ↦ A 1 ω - μ
    have hW_sq : Integrable (fun ω ↦ (W ω) ^ 2) (P 1) := (hA_L2.sub (memLp_const μ)).integrable_sq
    -- By dominated convergence, `∫_{|W| > n} W^2 → 0` as `n : ℕ → ∞`
    have hdom_tend : Tendsto
        (fun n : ℕ ↦ ∫ ω, (if (n : ℝ) < |W ω| then (W ω) ^ 2 else 0) ∂(P 1))
        atTop (𝓝 0) := by
      have h0 := tendsto_integral_of_dominated_convergence (fun ω ↦ (W ω) ^ 2)
        (F := fun n : ℕ ↦ fun ω ↦ if (n : ℝ) < |W ω| then (W ω) ^ 2 else 0)
        (f := fun _ ↦ (0 : ℝ))
        (fun n ↦ by
          have hmW : AEStronglyMeasurable W (P 1) :=
            (hA_L2.sub (memLp_const μ)).aestronglyMeasurable
          have h1 : (fun ω ↦ if (n : ℝ) < |W ω| then (W ω) ^ 2 else 0) =
              (fun x : ℝ ↦ if (n : ℝ) < |x| then x ^ 2 else 0) ∘ W := rfl
          rw [h1]
          have hmf : Measurable fun x : ℝ ↦ if (n : ℝ) < |x| then x ^ 2 else 0 :=
            Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
              (measurable_id.pow_const 2) measurable_const
          exact hmf.comp_aemeasurable hmW.aemeasurable |>.aestronglyMeasurable)
        hW_sq
        (fun n ↦ Eventually.of_forall fun ω ↦ by
          split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg])
        (Eventually.of_forall fun ω ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt |W ω|
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hnot : ¬ (n : ℝ) < |W ω| := not_lt.mpr (le_trans hN.le (by exact_mod_cast hn))
          simp [hnot])
      simpa using h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdom_tend ε hε
    let M : ℝ := max (N : ℝ) 1
    refine ⟨M, lt_of_lt_of_le one_pos (le_max_right _ _), fun m hm ↦ ?_⟩
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hM_ge : (N : ℝ) ≤ M := le_max_left _ _
    have hterm : ∀ i : Fin m,
        ∫ ω in {ω | M < |X m 1 i ω - ∫ ω', X m 1 i ω' ∂(Q m 1)|},
          (X m 1 i ω - ∫ ω', X m 1 i ω' ∂(Q m 1)) ^ 2 ∂(Q m 1) ≤ ε := by
      intro i
      have hmi : ∫ ω', X m 1 i ω' ∂(Q m 1) = μ := (hX_id m 1 one_pos i).integral_eq
      rw [hmi]
      let Xm : Ω' m → ℝ := (hX_id m 1 one_pos i).aemeasurable_fst.mk (X m 1 i)
      have hXm_meas : Measurable Xm := (hX_id m 1 one_pos i).aemeasurable_fst.measurable_mk
      have hXm_eq : X m 1 i =ᵐ[Q m 1] Xm := (hX_id m 1 one_pos i).aemeasurable_fst.ae_eq_mk
      have hset_eq : ({ω | M < |X m 1 i ω - μ|} : Set (Ω' m)) =ᵐ[Q m 1]
          {ω | M < |Xm ω - μ|} := by
        rw [ae_eq_set]
        have hzero : Q m 1 {ω | X m 1 i ω ≠ Xm ω} = 0 := ae_iff.mp hXm_eq
        have h1 : {ω | M < |X m 1 i ω - μ|} \ {ω | M < |Xm ω - μ|} ⊆
            {ω | X m 1 i ω ≠ Xm ω} := fun ω hω heq ↦
          hω.2 (show M < |Xm ω - μ| by rw [← heq]; exact hω.1)
        have h2 : {ω | M < |Xm ω - μ|} \ {ω | M < |X m 1 i ω - μ|} ⊆
            {ω | X m 1 i ω ≠ Xm ω} := fun ω hω heq ↦
          hω.2 (show M < |X m 1 i ω - μ| by rw [heq]; exact hω.1)
        exact ⟨measure_mono_null h1 hzero, measure_mono_null h2 hzero⟩
      have hms : MeasurableSet {ω | M < |Xm ω - μ|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hXm_meas.sub measurable_const))
      let ψ : ℝ → ℝ := fun x ↦ if M < |x - μ| then (x - μ) ^ 2 else 0
      have hψ_m : Measurable ψ :=
        Measurable.ite (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_id.sub measurable_const)))
          ((measurable_id.sub measurable_const).pow_const 2) measurable_const
      have hcomp_eq : ∫ ω in {ω | M < |X m 1 i ω - μ|}, (X m 1 i ω - μ) ^ 2 ∂(Q m 1) =
          ∫ ω, ψ (A 1 ω) ∂(P 1) := by
        rw [setIntegral_congr_set hset_eq]
        have h1 : ∫ ω in {ω | M < |Xm ω - μ|}, (X m 1 i ω - μ) ^ 2 ∂(Q m 1) =
            ∫ ω in {ω | M < |Xm ω - μ|}, (Xm ω - μ) ^ 2 ∂(Q m 1) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hXm_eq] with ω heq; rw [heq]
        rw [h1, ← integral_indicator hms]
        have h2 : Set.indicator {ω | M < |Xm ω - μ|} (fun ω ↦ (Xm ω - μ) ^ 2) = ψ ∘ Xm := by
          ext ω; simp [ψ, Set.indicator]
        rw [h2, integral_congr_ae (f := ψ ∘ Xm) (g := ψ ∘ X m 1 i)
          (hXm_eq.symm.mono fun ω heq ↦ by simp [heq])]
        exact ((hX_id m 1 one_pos i).comp hψ_m).integral_eq
      rw [hcomp_eq]
      have hle_N : ∫ ω, ψ (A 1 ω) ∂(P 1) ≤
          ∫ ω, (if (N : ℝ) < |W ω| then (W ω) ^ 2 else 0) ∂(P 1) := by
        have hψ_int : Integrable (fun ω ↦ ψ (A 1 ω)) (P 1) :=
          hW_sq.mono' (hψ_m.comp_aemeasurable (hA_L2.aestronglyMeasurable.aemeasurable)
            |>.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
              simp only [ψ, W]; split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg])
        have hN_int : Integrable (fun ω ↦ if (N : ℝ) < |W ω| then (W ω) ^ 2 else 0) (P 1) :=
          hW_sq.mono' ((Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
            (measurable_id.pow_const 2) measurable_const).comp_aemeasurable
              ((hA_L2.sub (memLp_const μ)).aestronglyMeasurable.aemeasurable)
              |>.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
                split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg])
        refine integral_mono hψ_int hN_int fun ω ↦ ?_
        simp only [ψ, W]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (lt_of_le_of_lt hM_ge h1)
        · exact sq_nonneg _
        · exact le_rfl
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ by
        split_ifs <;> simp [sq_nonneg])] at hd
      exact hle_N.trans hd.le
    calc
      (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω in {ω | M < |X m 1 i ω - ∫ ω', X m 1 i ω' ∂(Q m 1)|},
            (X m 1 i ω - ∫ ω', X m 1 i ω' ∂(Q m 1)) ^ 2 ∂(Q m 1)
          ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
              (inv_nonneg.mpr (Nat.cast_nonneg m))
      _ = ε := by simp [hmR]
  have h1 := asymp_indep_array hτ hμ_pos (fun m i ↦ (hX_id m 1 one_pos i).aemeasurable_fst) hX1_pos
    (fun m ↦ hX_indep m 1 one_pos) hX1_L2 hX1_mean hX1_var hX1_neg hX1_sq_bdd hX1_UI
  -- Scale back to general `lam > 0`
  have hpart1 : Tendsto (fun m : ℕ ↦ ∫ ω, tGRAEstimatorStar m τ (X m lam) ω ∂(Q m lam))
      atTop (𝓝 (lam * μ ^ (-τ⁻¹))) := by
    refine (h1.1.const_mul lam).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact ((hscale m (by omega)).integral_eq hlam).symm
  have hpart2 : Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
      variance (tGRAEstimatorStar m τ (X m lam)) (Q m lam))
      atTop (𝓝 (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq)) := by
    refine h1.2.1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [(hscale m (by omega)).variance_eq hlam]
    have hlam_inv : lam ^ (-2 : ℝ) * lam ^ 2 = 1 := by
      rw [Real.rpow_neg hlam.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hlam.ne')
    calc
      (m : ℝ) * variance (tGRAEstimatorStar m τ (X m 1)) (Q m 1)
          = (m : ℝ) * (lam ^ (-2 : ℝ) * lam ^ 2) *
              variance (tGRAEstimatorStar m τ (X m 1)) (Q m 1) := by rw [hlam_inv, mul_one]
      _ = (m : ℝ) * lam ^ (-2 : ℝ) *
            (lam ^ 2 * variance (tGRAEstimatorStar m τ (X m 1)) (Q m 1)) := by ring
  have hpart3a : Tendsto (fun m : ℕ ↦ ∫ ω, tGRAEstimator m τ μ (X m lam) ω ∂(Q m lam))
      atTop (𝓝 lam) := by
    have hmul := hpart1.const_mul (μ ^ τ⁻¹)
    have hval : μ ^ τ⁻¹ * (lam * μ ^ (-τ⁻¹)) = lam := by
      rw [← mul_assoc, mul_comm (μ ^ τ⁻¹) lam, mul_assoc, ← Real.rpow_add hμ_pos,
        add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hval] at hmul
    refine hmul.congr fun m ↦ ?_
    rw [integral_tGRAEstimator]
  have hpart3b : Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
      variance (tGRAEstimator m τ μ (X m lam)) (Q m lam))
      atTop (𝓝 (τ⁻¹ ^ 2 * μ ^ (-2 : ℝ) * σsq)) := by
    have hmul := hpart2.const_mul ((μ ^ τ⁻¹) ^ 2)
    have hval : (μ ^ τ⁻¹) ^ 2 * (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq) =
        τ⁻¹ ^ 2 * μ ^ (-2 : ℝ) * σsq := by
      have hsq : (μ ^ τ⁻¹) ^ 2 = μ ^ (2 * τ⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμ_pos.le]; congr 1; ring
      rw [hsq]
      calc
        μ ^ (2 * τ⁻¹) * (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq)
            = τ⁻¹ ^ 2 * (μ ^ (2 * τ⁻¹) * μ ^ (-2 * τ⁻¹ - 2)) * σsq := by ring
        _ = τ⁻¹ ^ 2 * μ ^ (2 * τ⁻¹ + (-2 * τ⁻¹ - 2)) * σsq := by rw [Real.rpow_add hμ_pos]
        _ = τ⁻¹ ^ 2 * μ ^ (-2 : ℝ) * σsq := by
          have hexp : 2 * τ⁻¹ + (-2 * τ⁻¹ - 2) = -2 := by ring
          rw [hexp]
    rw [hval] at hmul
    refine hmul.congr fun m ↦ ?_
    change (μ ^ τ⁻¹) ^ 2 * _ = (m : ℝ) * lam ^ (-2 : ℝ) *
      variance (fun ω ↦ μ ^ τ⁻¹ * tGRAEstimatorStar m τ (X m lam) ω) (Q m lam)
    rw [variance_const_mul]
    ring
  exact ⟨hpart1, hpart2, hpart3a, hpart3b⟩

/-! ### Counterexample to literal Theorem 2 without left-tail control -/

/-- Counterexample probability measure on `ℕ` with weights `P{k} = 2^{-(k+1)}`. -/
noncomputable def counterexampleMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac k

/-- Exact singleton mass of `counterexampleMeasure`. -/
private lemma counterexampleMeasure_singleton (k : ℕ) :
    counterexampleMeasure {k} = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
  unfold counterexampleMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · simp [Measure.dirac_apply']
  · intro j hj
    simp [Measure.dirac_apply', Ne.symm hj]

/-- Counterexample `1`-scale-invariant remaining area `A_ce lam k = lam⁻¹ * 2^{-(k+1)²}`. -/
noncomputable def counterexampleA (lam : ℝ) (k : ℕ) : ℝ :=
  lam⁻¹ * (2 : ℝ) ^ (-(((k + 1) ^ 2 : ℕ) : ℝ))

/-- `counterexampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCounterexample :
    IsProbabilityMeasure counterexampleMeasure := by
  refine ⟨?_⟩
  unfold counterexampleMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac k) Set.univ =
      (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    simp [pow_succ']
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    have h1 : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
    rw [h1, ENNReal.add_sub_cancel_right (by simp)]
  rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

/-- Public counterexample to the literal statement of Theorem 2 (`thm:asymp`, `main.tex:701-715`)
without a negative-moment / left-tail hypothesis:
`counterexampleA` is strictly positive, bounded in `(0, 1]`, has finite variance (`MemLp 2`),
positive expectation, and is strictly `1`-scale-invariant; yet for EVERY `m ≥ 1`, the extended
expectation of `tGRAEstimatorStar m 1` on `m` i.i.d. copies is `⊤` (`∞`), so `tGRAEstimatorStar`
is not integrable for any `m ≥ 1`. -/
theorem thm_asymp_counterexample :
    IsTauScaleInvariant 1 (fun _ ↦ counterexampleMeasure) counterexampleA ∧
      (∀ k : ℕ, 0 < counterexampleA 1 k ∧ counterexampleA 1 k ≤ 1) ∧
      MemLp (counterexampleA 1) 2 counterexampleMeasure ∧
      0 < ∫ k, counterexampleA 1 k ∂counterexampleMeasure ∧
      ∀ m : ℕ, 0 < m →
        (∫⁻ ω : Fin m → ℕ,
          ENNReal.ofReal (tGRAEstimatorStar m 1 (fun i ω ↦ counterexampleA 1 (ω i)) ω)
            ∂(Measure.pi fun _ : Fin m ↦ counterexampleMeasure)) = ⊤ ∧
        ¬ Integrable (tGRAEstimatorStar m 1 (fun i ω ↦ counterexampleA 1 (ω i)))
            (Measure.pi fun _ : Fin m ↦ counterexampleMeasure) := by
  have hbdd : ∀ k : ℕ, 0 < counterexampleA 1 k ∧ counterexampleA 1 k ≤ 1 := by
    intro k
    simp only [counterexampleA, inv_one, one_mul]
    refine ⟨Real.rpow_pos_of_pos two_pos _, ?_⟩
    calc
      (2 : ℝ) ^ (-(((k + 1) ^ 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))
      _ = 1 := Real.rpow_zero 2
  have htau : IsTauScaleInvariant 1 (fun _ ↦ counterexampleMeasure) counterexampleA := by
    intro lam hlam
    have heq : counterexampleA lam = fun k ↦ lam ^ (-1 : ℝ) * counterexampleA 1 k := by
      ext k; simp [counterexampleA, Real.rpow_neg_one]
    rw [heq]
    exact IdentDistrib.refl (measurable_from_top.aemeasurable)
  have hL2 : MemLp (counterexampleA 1) 2 counterexampleMeasure :=
    MemLp.of_bound measurable_from_top.aestronglyMeasurable 1 (Eventually.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (hbdd k).1.le]; exact (hbdd k).2)
  have hpos_int : 0 < ∫ k, counterexampleA 1 k ∂counterexampleMeasure := by
    have h0 : counterexampleMeasure {0} ≠ 0 := by
      rw [counterexampleMeasure_singleton]; norm_num
    have hge : counterexampleA 1 0 * counterexampleMeasure.real {0} ≤
        ∫ k, counterexampleA 1 k ∂counterexampleMeasure := by
      calc
        counterexampleA 1 0 * counterexampleMeasure.real {0}
            = ∫ k in ({0} : Set ℕ), counterexampleA 1 k ∂counterexampleMeasure := by
              rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac,
                smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ k, counterexampleA 1 k ∂counterexampleMeasure :=
              setIntegral_le_integral (hL2.integrable one_le_two)
                (Eventually.of_forall fun k ↦ (hbdd k).1.le)
    have hm_pos : 0 < counterexampleMeasure.real {0} :=
      ENNReal.toReal_pos h0 (measure_ne_top _ _)
    exact lt_of_lt_of_le (mul_pos (hbdd 0).1 hm_pos) hge
  refine ⟨htau, hbdd, hL2, hpos_int, fun m hm ↦ ?_⟩
  let μm : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ counterexampleMeasure
  let f_m : (Fin m → ℕ) → ℝ := tGRAEstimatorStar m 1 (fun i ω ↦ counterexampleA 1 (ω i))
  have hlint_top : ∫⁻ ω, ENNReal.ofReal (f_m ω) ∂μm = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt c.toReal
    have hdiag_inj : Function.Injective (fun k : ℕ ↦ (fun _ : Fin m ↦ k)) := by
      intro k₁ k₂ h
      exact congrFun h ⟨0, hm⟩
    let S : Finset (Fin m → ℕ) := (Finset.Ico m (m + N)).image (fun k _ ↦ k)
    have hsum_le : ∑ ω ∈ S, ENNReal.ofReal (f_m ω) * μm {ω} ≤ ∫⁻ ω, ENNReal.ofReal (f_m ω) ∂μm := by
      have hdisj : (S : Set (Fin m → ℕ)).PairwiseDisjoint (fun ω ↦ ({ω} : Set (Fin m → ℕ))) := by
        intro ω₁ _ ω₂ _ hne
        exact Set.disjoint_singleton.mpr hne
      have hunion : ∫⁻ ω in ⋃ x ∈ S, ({x} : Set (Fin m → ℕ)), ENNReal.ofReal (f_m ω) ∂μm =
          ∑ x ∈ S, ∫⁻ ω in ({x} : Set (Fin m → ℕ)), ENNReal.ofReal (f_m ω) ∂μm :=
        lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _) _
      calc
        ∑ x ∈ S, ENNReal.ofReal (f_m x) * μm {x}
            = ∑ x ∈ S, ∫⁻ ω in ({x} : Set (Fin m → ℕ)), ENNReal.ofReal (f_m ω) ∂μm := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [lintegral_singleton]
        _ = ∫⁻ ω in ⋃ x ∈ S, ({x} : Set (Fin m → ℕ)), ENNReal.ofReal (f_m ω) ∂μm := hunion.symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (f_m ω) ∂μm := setLIntegral_le_lintegral _ _
    have hS_ge : (N : ℝ≥0∞) ≤ ∑ x ∈ S, ENNReal.ofReal (f_m x) * μm {x} := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hdiag_inj h)]
      have hterm_ge : ∀ k ∈ Finset.Ico m (m + N),
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f_m (fun _ ↦ k)) * μm {fun _ ↦ k} := by
        intro k hk
        have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
        have hf_val : f_m (fun _ ↦ k) = (2 : ℝ) ^ (((k + 1) ^ 2 : ℕ) : ℝ) := by
          have hconst : f_m (fun _ ↦ k) = (counterexampleA 1 k) ^ (-(1 : ℝ)⁻¹) :=
            tGRAEstimatorStar_const hm 1 (counterexampleA 1 k) fun _ ↦ rfl
          rw [hconst]
          simp only [inv_one, Real.rpow_neg_one, counterexampleA, one_mul,
            Real.rpow_neg zero_le_two, inv_inv]
        have hmeas_val : μm {fun _ ↦ k} = (2⁻¹ : ℝ≥0∞) ^ (m * (k + 1)) := by
          have hpi : ({fun _ : Fin m ↦ k} : Set (Fin m → ℕ)) =
              Set.univ.pi (fun _ : Fin m ↦ {k}) := by
            ext ω; simp [funext_iff]
          rw [hpi, Measure.pi_pi]
          simp only [counterexampleMeasure_singleton, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← pow_mul, mul_comm]
        rw [hf_val, hmeas_val]
        have hpow_nat : ENNReal.ofReal ((2 : ℝ) ^ (((k + 1) ^ 2 : ℕ) : ℝ)) =
            (2 : ℝ≥0∞) ^ ((k + 1) ^ 2) := by
          rw [Real.rpow_natCast, ENNReal.ofReal_pow zero_le_two]
          norm_num
        rw [hpow_nat]
        have hexp_le : m * (k + 1) ≤ (k + 1) ^ 2 := by nlinarith
        have h2ge : (2 : ℝ≥0∞) ^ (m * (k + 1)) ≤ (2 : ℝ≥0∞) ^ ((k + 1) ^ 2) :=
          pow_le_pow_right₀ (by norm_num) hexp_le
        calc
          (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (m * (k + 1)) * (2⁻¹ : ℝ≥0∞) ^ (m * (k + 1)) := by
            rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow]
          _ ≤ (2 : ℝ≥0∞) ^ ((k + 1) ^ 2) * (2⁻¹ : ℝ≥0∞) ^ (m * (k + 1)) := by
            gcongr
      calc
        (N : ℝ≥0∞) = ∑ _k ∈ Finset.Ico m (m + N), (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ k ∈ Finset.Ico m (m + N),
            ENNReal.ofReal (f_m (fun _ ↦ k)) * μm {fun _ ↦ k} := Finset.sum_le_sum hterm_ge
    have hc_le_N : c ≤ (N : ℝ≥0∞) := by
      have hlt : c.toReal < (N : ℝ) := hN
      rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast N]
      exact ENNReal.ofReal_le_ofReal hlt.le
    exact hc_le_N.trans (hS_ge.trans hsum_le)
  refine ⟨hlint_top, fun hint ↦ ?_⟩
  have hlt : ∫⁻ ω, ‖f_m ω‖ₑ ∂μm < ⊤ := hint.2
  have heq : ∫⁻ ω, ‖f_m ω‖ₑ ∂μm = ∫⁻ ω, ENNReal.ofReal (f_m ω) ∂μm := by
    refine lintegral_congr fun ω ↦ ?_
    have hf_nn : 0 ≤ f_m ω := tGRAEstimatorStar_nonneg fun i ↦ (hbdd (ω i)).1.le
    rw [Real.eNorm_eq_ofReal hf_nn]
  rw [heq, hlint_top] at hlt
  exact lt_irrefl ⊤ hlt

/-! ### Non-degenerate joint-hypothesis witness for Theorems 1 and 2 -/

/-- Non-degenerate joint-hypothesis witness inhabiting every hypothesis of `thm_tscale` and
`thm_asymp`: a balanced two-point distribution on `{1, 2}` (mean `3/2`, variance `1/4 > 0`,
strictly positive, bounded away from `0`, `τ`-scale-invariant for any `τ > 0`). -/
theorem thm_asymp_nonvacuous_witness (τ : ℝ) :
    let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let A : ℝ → Bool → ℝ := fun lam b ↦ lam ^ (-τ) * (if b then 2 else 1)
    IsProbabilityMeasure P ∧
      IsTauScaleInvariant τ (fun _ ↦ P) A ∧
      (∀ᵐ b ∂P, 0 < A 1 b) ∧
      MemLp (A 1) 2 P ∧
      (∃ α : ℝ, 0 < α ∧ Integrable (fun b ↦ (A 1 b) ^ (-α)) P) ∧
      0 < variance (A 1) P := by
  intro P A
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  have htau : IsTauScaleInvariant τ (fun _ ↦ P) A := by
    intro lam _
    have heq : A lam = fun b ↦ lam ^ (-τ) * A 1 b := by
      ext b; simp [A, Real.one_rpow]
    rw [heq]
    exact IdentDistrib.refl measurable_from_top.aemeasurable
  have hpos : ∀ b : Bool, 0 < A 1 b := fun b ↦ by
    cases b <;> simp [A, Real.one_rpow]
  have hbdd : ∀ b : Bool, |A 1 b| ≤ 2 := fun b ↦ by
    cases b <;> simp [A, Real.one_rpow]
  have hL2 : MemLp (A 1) 2 P :=
    MemLp.of_bound measurable_from_top.aestronglyMeasurable 2
      (Eventually.of_forall fun b ↦ by simpa [Real.norm_eq_abs] using hbdd b)
  have hneg : ∃ α : ℝ, 0 < α ∧ Integrable (fun b ↦ (A 1 b) ^ (-α)) P :=
    ⟨1, one_pos, Integrable.of_finite⟩
  have hvar_pos : 0 < variance (A 1) P := by
    have hint_eval : ∀ f : Bool → ℝ, ∫ b, f b ∂P = (2 : ℝ)⁻¹ * f true + (2 : ℝ)⁻¹ * f false := by
      intro f
      have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      simp only [P]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
      simp
    have hint : ∫ b, A 1 b ∂P = 3 / 2 := by
      rw [hint_eval]; simp [A, Real.one_rpow]; norm_num
    have hsq : ∫ b, (A 1 b) ^ 2 ∂P = 5 / 2 := by
      rw [hint_eval]; simp [A, Real.one_rpow]; norm_num
    rw [variance_eq_sub hL2]
    change (∫ b, (A 1 b) ^ 2 ∂P) - (∫ b, A 1 b ∂P) ^ 2 > 0
    rw [hsq, hint]
    norm_num
  exact ⟨hprob, htau, Eventually.of_forall hpos, hL2, hneg, hvar_pos⟩

end Papers.arxiv_2208_10578
