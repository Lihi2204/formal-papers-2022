module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Existence.WeakContinuity

/-!
# Section 3: Kinetic-Energy Continuity Along Steiner-Symmetric Weak-`L²(Π)` Sequences

Combines the Burton-type horizontal potential decay
(`besselPotentialHalfPlane_decay_of_antitone_pos`), Chebyshev vertical tail control via
`impulseHalfPlane`, and weak-`L²(Π)` local Green quadratic continuity
(`tendsto_local_green_quadratic_of_weak`) on truncated boxes `{|x₁| < R, 0 < x₂ < R}` to
establish convergence `PDE.besselKineticEnergy (ωSeq k) → PDE.besselKineticEnergy (uLim : E2 → ℝ)`
for Section 3 (`\label{sect2}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan,
*Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v2`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».tendsto_besselKineticEnergy_of_steiner_weak`: convergence of
  `PDE.besselKineticEnergy (ωSeq k)` to `PDE.besselKineticEnergy (uLim : E2 → ℝ)` for horizontally
  even, `(0, ∞)`-nonincreasing sequences bounded in `L¹(Π)`, `L²(Π)`, and `impulseHalfPlane`
  converging weakly in `L²(Π)`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 3 / `\label{sect2}`):
  - Proof of Lemma `3.6` (`\label{lm2.5}`, lines 709–737, uniform exterior tail bounds on
    `{|x₁| ≥ R} ∪ {x₂ ≥ R}` and `lim E(ω_j) = E(ω)`): `tendsto_besselKineticEnergy_of_steiner_weak`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private def truncBox (R : ℝ) : Set E2 :=
  {x : E2 | |x 0| < R ∧ 0 < x 1 ∧ x 1 < R}

private lemma measurableSet_truncBox (R : ℝ) : MeasurableSet (truncBox R) := by
  have h0 : Continuous (fun x : E2 ↦ |x 0|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun x : E2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))).measurableSet

private lemma truncBox_subset_upperHalfPlane (R : ℝ) : truncBox R ⊆ PDE.upperHalfPlane :=
  fun _ hx ↦ PDE.mem_upperHalfPlane_iff.mpr hx.2.1

private lemma truncBox_subset_ball {R : ℝ} (hR : 0 < R) :
    truncBox R ⊆ Metric.ball 0 (2 * R) := by
  intro x ⟨hx0, hx1_pos, hx1⟩
  rw [mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < (2 * R) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (x 0)]
    have h0_sq : |x 0| ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hR])
    have h1_sq : x 1 ^ 2 < R ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hx1_pos, abs_of_pos hR]; exact hx1)
    nlinarith [sq_pos_of_pos hR]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma two_mul_besselKineticEnergy_sub_truncBox_bounds {ω : E2 → ℝ}
    (hω_nn : ∀ x, 0 ≤ ω x)
    (hω_even : ∀ y₁ y₂, ω !₂[-y₁, y₂] = ω !₂[y₁, y₂])
    (hω_anti : ∀ y₂ a b, 0 < a → a ≤ b → ω !₂[b, y₂] ≤ ω !₂[a, y₂])
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : IntegrableOn (fun x ↦ x 1 * ω x) PDE.upperHalfPlane volume)
    {R : ℝ} (hR4 : 4 < R) :
    0 ≤ 2 * PDE.besselKineticEnergy ω -
        (∫ x in truncBox R, ∫ y in truncBox R, ω x * PDE.besselGreenHalfPlane x y * ω y) ∧
      2 * PDE.besselKineticEnergy ω -
        (∫ x in truncBox R, ∫ y in truncBox R, ω x * PDE.besselGreenHalfPlane x y * ω y) ≤
      2 * (max (eLpNorm PDE.besselFundamental2D 4 volume).toReal 1 *
          (R ^ (-(3 / 8 : ℝ)) *
              (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ (3 / 2 : ℝ) *
              (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) +
            Real.exp (-Real.sqrt R / 2) *
              (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ 2) +
        R⁻¹ * (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
          (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
          (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
          impulseHalfPlane ω) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let Q : Set E2 := truncBox R
  have hR_pos : 0 < R := by linarith
  have hmQ : MeasurableSet Q := measurableSet_truncBox R
  have hQ_sub : Q ⊆ PDE.upperHalfPlane := truncBox_subset_upperHalfPlane R
  have hrestrQ : μU.restrict Q = volume.restrict Q := by
    dsimp only [μU]; rw [Measure.restrict_restrict hmQ, inter_eq_left.mpr hQ_sub]
  let F : E2 × E2 → ℝ := fun p ↦ ω p.1 * PDE.besselGreenHalfPlane p.1 p.2 * ω p.2
  have hF_int : Integrable F (μU.prod μU) := integrable_besselGreenHalfPlane_prod hω1 hω2
  have h2E_eq : 2 * PDE.besselKineticEnergy ω = ∫ p, F p ∂(μU.prod μU) := by
    rw [besselKineticEnergy_eq_half_prod_integral hω1 hω2]
    ring
  have hQQ_eq : (∫ x in Q, ∫ y in Q, ω x * PDE.besselGreenHalfPlane x y * ω y) =
      ∫ p, (Q ×ˢ Q).indicator F p ∂(μU.prod μU) := by
    have hQQ_int : Integrable F ((volume.restrict Q).prod (volume.restrict Q)) := by
      have hi := hF_int.indicator (hmQ.prod hmQ)
      rwa [integrable_indicator_iff (hmQ.prod hmQ), IntegrableOn, ← Measure.prod_restrict,
        hrestrQ] at hi
    rw [integral_indicator (hmQ.prod hmQ), ← Measure.prod_restrict, hrestrQ,
      integral_prod _ hQQ_int]
  have hinner_nn_of_sub : ∀ S : Set (E2 × E2), MeasurableSet S →
      (∀ x ∈ PDE.upperHalfPlane, ∀ᵐ y ∂μU, (x, y) ∈ S → 0 ≤ F (x, y)) →
      0 ≤ ∫ p, S.indicator F p ∂(μU.prod μU) := fun S hSm hS_nn ↦ by
    rw [integral_prod _ (hF_int.indicator hSm)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
    refine integral_nonneg_of_ae ?_
    filter_upwards [hS_nn x hxU] with y hy
    by_cases hxy : (x, y) ∈ S
    · rw [indicator_of_mem hxy]; exact hy hxy
    · simp [hxy]
  have hF_slice_nn : ∀ x ∈ PDE.upperHalfPlane, ∀ᵐ y ∂μU, 0 ≤ F (x, y) := fun x hxU ↦ by
    filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le]
      with y hG
    exact mul_nonneg (mul_nonneg (hω_nn x) hG) (hω_nn y)
  have hsub_eq : 2 * PDE.besselKineticEnergy ω -
        (∫ x in Q, ∫ y in Q, ω x * PDE.besselGreenHalfPlane x y * ω y) =
      ∫ p, (Q ×ˢ Q)ᶜ.indicator F p ∂(μU.prod μU) := by
    rw [h2E_eq, hQQ_eq, ← integral_sub hF_int (hF_int.indicator (hmQ.prod hmQ))]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Q ×ˢ Q <;> simp [hp]
  have hlb : 0 ≤ 2 * PDE.besselKineticEnergy ω -
      (∫ x in Q, ∫ y in Q, ω x * PDE.besselGreenHalfPlane x y * ω y) := by
    rw [hsub_eq]
    exact hinner_nn_of_sub (Q ×ˢ Q)ᶜ (hmQ.prod hmQ).compl fun x hxU ↦
      (hF_slice_nn x hxU).mono fun _ hy _ ↦ hy
  have hrem_le : ∫ p, (Q ×ˢ Q)ᶜ.indicator F p ∂(μU.prod μU) ≤
      2 * ∫ x in PDE.upperHalfPlane \ Q, ω x * PDE.besselPotentialHalfPlane ω x := by
    let S₁ : Set (E2 × E2) := Qᶜ ×ˢ univ
    let S₂ : Set (E2 × E2) := univ ×ˢ Qᶜ
    have hS₁m : MeasurableSet S₁ := hmQ.compl.prod MeasurableSet.univ
    have hS₂m : MeasurableSet S₂ := MeasurableSet.univ.prod hmQ.compl
    have hle_sum : ∫ p, (Q ×ˢ Q)ᶜ.indicator F p ∂(μU.prod μU) ≤
        (∫ p, S₁.indicator F p ∂(μU.prod μU)) + ∫ p, S₂.indicator F p ∂(μU.prod μU) := by
      have hi1 := hF_int.indicator hS₁m
      have hi2 := hF_int.indicator hS₂m
      have hi0 := hF_int.indicator (hmQ.prod hmQ).compl
      have h12 : Integrable (fun p ↦ S₁.indicator F p + S₂.indicator F p) (μU.prod μU) :=
        hi1.add hi2
      have hdiff_int : Integrable (fun p ↦ S₁.indicator F p + S₂.indicator F p -
          (Q ×ˢ Q)ᶜ.indicator F p) (μU.prod μU) := h12.sub hi0
      have hnn_diff : 0 ≤ ∫ p, (S₁.indicator F p + S₂.indicator F p -
          (Q ×ˢ Q)ᶜ.indicator F p) ∂(μU.prod μU) := by
        rw [integral_prod _ hdiff_int]
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
        refine integral_nonneg_of_ae ?_
        filter_upwards [hF_slice_nn x hxU] with y hy
        by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q <;>
          simp [S₁, S₂, hxQ, hyQ, hy]
      rw [integral_sub h12 hi0, integral_add hi1 hi2] at hnn_diff
      linarith
    have hS₁_eq : ∫ p, S₁.indicator F p ∂(μU.prod μU) =
        ∫ x in PDE.upperHalfPlane \ Q, ω x * PDE.besselPotentialHalfPlane ω x := by
      rw [integral_prod _ (hF_int.indicator hS₁m)]
      have hpt : ∀ x : E2, (∫ y, S₁.indicator F (x, y) ∂μU) =
          Qᶜ.indicator (fun x ↦ ω x * PDE.besselPotentialHalfPlane ω x) x := fun x ↦ by
        by_cases hxQ : x ∈ Q
        · simp [S₁, hxQ]
        · have hxQc : x ∈ Qᶜ := hxQ
          simp only [S₁, mem_prod, hxQc, mem_univ, and_self, indicator_of_mem, F]
          rw [PDE.besselPotentialHalfPlane_def, ← integral_const_mul]
          exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun y _ ↦ by ring
      simp_rw [hpt]
      rw [integral_indicator hmQ.compl, Measure.restrict_restrict hmQ.compl, Set.sdiff_eq,
        inter_comm]
    have hS₂_eq : ∫ p, S₂.indicator F p ∂(μU.prod μU) =
        ∫ p, S₁.indicator F p ∂(μU.prod μU) := by
      have hswap := MeasureTheory.Measure.prod_swap (μ := μU) (ν := μU)
      have hmp_swap : MeasurePreserving Prod.swap (μU.prod μU) (μU.prod μU) :=
        ⟨measurable_swap, hswap⟩
      rw [← hmp_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
      change S₂.indicator F (y, x) = S₁.indicator F (x, y)
      by_cases hxQ : x ∈ Q
      · simp [S₁, S₂, hxQ]
      · have hxQc : x ∈ Qᶜ := hxQ
        have h1 : (y, x) ∈ S₂ := ⟨mem_univ y, hxQc⟩
        have h2 : (x, y) ∈ S₁ := ⟨hxQc, mem_univ y⟩
        rw [indicator_of_mem h1, indicator_of_mem h2]
        dsimp only [F]
        rw [PDE.besselGreenHalfPlane_symm]
        ring
    linarith
  have hω_nn_ae : ∀ᵐ x ∂μU, 0 ≤ ω x := Eventually.of_forall hω_nn
  have hint_pot := PDE.integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2
  have hpot_nn : ∀ x ∈ PDE.upperHalfPlane, 0 ≤ ω x * PDE.besselPotentialHalfPlane ω x :=
    fun x hxU ↦ mul_nonneg (hω_nn x)
      (PDE.besselPotentialHalfPlane_nonneg hω_nn_ae (PDE.mem_upperHalfPlane_iff.mp hxU).le)
  let A₁ : Set E2 := PDE.upperHalfPlane ∩ {x | R ≤ |x 0|}
  let A₂ : Set E2 := PDE.upperHalfPlane ∩ {x | R ≤ x 1}
  have hA₁_sub : A₁ ⊆ PDE.upperHalfPlane := inter_subset_left
  have hA₂_sub : A₂ ⊆ PDE.upperHalfPlane := inter_subset_left
  have hA₁m : MeasurableSet A₁ := PDE.measurableSet_upperHalfPlane.inter
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable))
  have hA₂m : MeasurableSet A₂ := PDE.measurableSet_upperHalfPlane.inter
    (measurableSet_le measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  have hdiff_sub : PDE.upperHalfPlane \ Q ⊆ A₁ ∪ A₂ := by
    intro x ⟨hxU, hxQ⟩
    have hx1_pos : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp hxU
    by_cases hx0 : |x 0| < R
    · right
      exact ⟨hxU, le_of_not_gt fun hx1_lt ↦ hxQ ⟨hx0, hx1_pos, hx1_lt⟩⟩
    · left
      exact ⟨hxU, not_lt.mp hx0⟩
  have hsplit_tail : ∫ x in PDE.upperHalfPlane \ Q, ω x * PDE.besselPotentialHalfPlane ω x ≤
      (∫ x in A₁, ω x * PDE.besselPotentialHalfPlane ω x) +
        ∫ x in A₂, ω x * PDE.besselPotentialHalfPlane ω x := by
    have hA_nn : ∀ᵐ x ∂volume.restrict (A₁ ∪ A₂),
        0 ≤ ω x * PDE.besselPotentialHalfPlane ω x := by
      filter_upwards [ae_restrict_mem (hA₁m.union hA₂m)] with x hx
      rcases hx with hx1 | hx2
      · exact hpot_nn x hx1.1
      · exact hpot_nn x hx2.1
    have hmono := setIntegral_mono_set
      (hint_pot.mono_set (union_subset hA₁_sub hA₂_sub)) hA_nn hdiff_sub.eventuallySubset
    have hunion_eq : (∫ x in A₁ ∪ A₂, ω x * PDE.besselPotentialHalfPlane ω x) =
        (∫ x in A₁, ω x * PDE.besselPotentialHalfPlane ω x) +
          ∫ x in A₂ \ A₁, ω x * PDE.besselPotentialHalfPlane ω x := by
      rw [← Set.union_sdiff_self]
      exact setIntegral_union disjoint_sdiff_self_right (hA₂m.diff hA₁m)
        (hint_pot.mono_set hA₁_sub) (hint_pot.mono_set (Set.sdiff_subset.trans hA₂_sub))
    have hdiff_le : (∫ x in A₂ \ A₁, ω x * PDE.besselPotentialHalfPlane ω x) ≤
        ∫ x in A₂, ω x * PDE.besselPotentialHalfPlane ω x :=
      setIntegral_mono_set (hint_pot.mono_set hA₂_sub)
        (by
          filter_upwards [ae_restrict_mem hA₂m] with x hx
          exact hpot_nn x hx.1)
        Set.sdiff_subset.eventuallySubset
    linarith
  set C_st : ℝ := max (eLpNorm PDE.besselFundamental2D 4 volume).toReal 1
  have hC_st_pos : 0 < C_st := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M_st : ℝ := C_st * (R ^ (-(3 / 8 : ℝ)) *
      (eLpNorm ω 1 μU).toReal ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) +
    Real.exp (-Real.sqrt R / 2) * (eLpNorm ω 1 μU).toReal)
  have hM_st_nn : 0 ≤ M_st := by dsimp only [M_st]; positivity
  have hω_int : IntegrableOn ω PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω1
  have hA₁_le : ∫ x in A₁, ω x * PDE.besselPotentialHalfPlane ω x ≤
      M_st * (eLpNorm ω 1 μU).toReal := by
    have hpt : ∀ x ∈ A₁, ω x * PDE.besselPotentialHalfPlane ω x ≤ M_st * ω x := by
      rintro x ⟨hxU, hxR⟩
      have hx4 : 4 < |x 0| := hR4.trans_le hxR
      have hdec := besselPotentialHalfPlane_decay_of_antitone_pos hω_nn hω_even hω_anti hω1 hω2
        hxU hx4
      have hrpow_le : |x 0| ^ (-(3 / 8 : ℝ)) ≤ R ^ (-(3 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR_pos hxR (by norm_num)
      have hexp_le : Real.exp (-Real.sqrt |x 0| / 2) ≤ Real.exp (-Real.sqrt R / 2) := by
        have hsqrt : Real.sqrt R ≤ Real.sqrt |x 0| := Real.sqrt_le_sqrt hxR
        exact Real.exp_le_exp.mpr (by linarith)
      have hpot_le : PDE.besselPotentialHalfPlane ω x ≤ M_st := by
        refine hdec.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_st_pos.le)
        · gcongr
        · gcongr
      exact (mul_le_mul_of_nonneg_left hpot_le (hω_nn x)).trans_eq (mul_comm _ _)
    calc ∫ x in A₁, ω x * PDE.besselPotentialHalfPlane ω x
        ≤ ∫ x in A₁, M_st * ω x :=
          setIntegral_mono_on (hint_pot.mono_set hA₁_sub)
            ((hω_int.mono_set hA₁_sub).const_mul M_st) hA₁m hpt
      _ ≤ ∫ x in PDE.upperHalfPlane, M_st * ω x :=
          setIntegral_mono_set (hω_int.const_mul M_st)
            (Eventually.of_forall fun x ↦ mul_nonneg hM_st_nn (hω_nn x))
            hA₁_sub.eventuallySubset
      _ = M_st * (eLpNorm ω 1 μU).toReal := by
          rw [integral_const_mul, eLpNorm_one_toReal_eq_integral hω1 hω_nn_ae]
  set M_pot : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
    (eLpNorm ω 1 μU).toReal ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ)
  have hM_pot_nn : 0 ≤ M_pot := by dsimp only [M_pot]; positivity
  have hA₂_le : ∫ x in A₂, ω x * PDE.besselPotentialHalfPlane ω x ≤
      R⁻¹ * M_pot * impulseHalfPlane ω := by
    have hpt : ∀ x ∈ A₂, ω x * PDE.besselPotentialHalfPlane ω x ≤ (R⁻¹ * M_pot) * (x 1 * ω x) := by
      rintro x ⟨hxU, hxR⟩
      have hx0 : 0 ≤ x 1 := (PDE.mem_upperHalfPlane_iff.mp hxU).le
      have hpot_le : PDE.besselPotentialHalfPlane ω x ≤ M_pot :=
        (le_abs_self _).trans (PDE.abs_besselPotentialHalfPlane_le hω1 hω2 hx0)
      have h1_le : 1 ≤ R⁻¹ * x 1 := by
        rw [inv_mul_eq_div, one_le_div hR_pos]
        exact hxR
      calc ω x * PDE.besselPotentialHalfPlane ω x
          ≤ ω x * M_pot := mul_le_mul_of_nonneg_left hpot_le (hω_nn x)
        _ = M_pot * ω x * 1 := by ring
        _ ≤ M_pot * ω x * (R⁻¹ * x 1) :=
            mul_le_mul_of_nonneg_left h1_le (mul_nonneg hM_pot_nn (hω_nn x))
        _ = (R⁻¹ * M_pot) * (x 1 * ω x) := by ring
    calc ∫ x in A₂, ω x * PDE.besselPotentialHalfPlane ω x
        ≤ ∫ x in A₂, (R⁻¹ * M_pot) * (x 1 * ω x) :=
          setIntegral_mono_on (hint_pot.mono_set hA₂_sub)
            ((himp.mono_set hA₂_sub).const_mul (R⁻¹ * M_pot)) hA₂m hpt
      _ ≤ ∫ x in PDE.upperHalfPlane, (R⁻¹ * M_pot) * (x 1 * ω x) :=
          setIntegral_mono_set (himp.const_mul (R⁻¹ * M_pot))
            (by
              filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
              exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hR_pos.le) hM_pot_nn)
                (mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le (hω_nn x)))
            hA₂_sub.eventuallySubset
      _ = R⁻¹ * M_pot * impulseHalfPlane ω := by
          rw [integral_const_mul, ← impulseHalfPlane_def]
  refine ⟨hlb, ?_⟩
  rw [hsub_eq]
  have hn1_nn : 0 ≤ (eLpNorm ω 1 μU).toReal := ENNReal.toReal_nonneg
  have hMst_expand : M_st * (eLpNorm ω 1 μU).toReal =
      C_st * (R ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μU).toReal ^ (3 / 2 : ℝ) *
          (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) +
        Real.exp (-Real.sqrt R / 2) * (eLpNorm ω 1 μU).toReal ^ 2) := by
    have hr32 : (eLpNorm ω 1 μU).toReal ^ (1 / 2 : ℝ) * (eLpNorm ω 1 μU).toReal =
        (eLpNorm ω 1 μU).toReal ^ (3 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hn1_nn with h0 | hpos
      · rw [← h0]; simp
      · conv_lhs => arg 2; rw [← Real.rpow_one (eLpNorm ω 1 μU).toReal]
        rw [← Real.rpow_add hpos]
        norm_num
    dsimp only [M_st]
    calc C_st * (R ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μU).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) +
          Real.exp (-Real.sqrt R / 2) * (eLpNorm ω 1 μU).toReal) * (eLpNorm ω 1 μU).toReal
        = C_st * (R ^ (-(3 / 8 : ℝ)) * ((eLpNorm ω 1 μU).toReal ^ (1 / 2 : ℝ) *
              (eLpNorm ω 1 μU).toReal) * (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) +
            Real.exp (-Real.sqrt R / 2) * (eLpNorm ω 1 μU).toReal ^ 2) := by ring
      _ = _ := by rw [hr32]
  have hMpot_expand : R⁻¹ * M_pot * impulseHalfPlane ω =
      R⁻¹ * (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
        (eLpNorm ω 1 μU).toReal ^ (1 / 2 : ℝ) *
        (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) * impulseHalfPlane ω := by
    dsimp only [M_pot]; ring
  linarith

/-- For a sequence `ωSeq` of nonnegative, horizontally even, `(0, ∞)`-nonincreasing vorticities in
`L¹(Π) ∩ L²(Π)` with uniformly bounded `L¹(Π)` mass `≤ ν`, `L²(Π)` norm `≤ M₂`, and
`impulseHalfPlane ≤ μ`, weak convergence in `L²(Π)` to `uLim` (with `uLim ∈ L¹(Π)`) implies
convergence of `PDE.besselKineticEnergy (ωSeq k)` to `PDE.besselKineticEnergy (uLim : E2 → ℝ)`. -/
theorem tendsto_besselKineticEnergy_of_steiner_weak
    {ωSeq : ℕ → E2 → ℝ}
    (h_nn : ∀ k, ∀ x, 0 ≤ ωSeq k x)
    (h_ev : ∀ k y₁ y₂, ωSeq k !₂[-y₁, y₂] = ωSeq k !₂[y₁, y₂])
    (h_anti : ∀ k y₂ a b, 0 < a → a ≤ b → ωSeq k !₂[b, y₂] ≤ ωSeq k !₂[a, y₂])
    (h1 : ∀ k, MemLp (ωSeq k) 1 (volume.restrict PDE.upperHalfPlane))
    (h2 : ∀ k, MemLp (ωSeq k) 2 (volume.restrict PDE.upperHalfPlane))
    (himp_int : ∀ k, IntegrableOn (fun x ↦ x 1 * ωSeq k x) PDE.upperHalfPlane volume)
    {μ ν M₂ : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hM₂ : 0 < M₂)
    (hmass_le : ∀ k, (∫ x in PDE.upperHalfPlane, ωSeq k x) ≤ ν)
    (himp_le : ∀ k, impulseHalfPlane (ωSeq k) ≤ μ)
    (hnorm2_le : ∀ k, (eLpNorm (ωSeq k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ M₂)
    {v : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hv_coe : ∀ k, (v k : E2 → ℝ) =ᵐ[volume.restrict PDE.upperHalfPlane] ωSeq k)
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (v k))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim)))
    (hLim1 : MemLp (uLim : E2 → ℝ) 1 (volume.restrict PDE.upperHalfPlane)) :
    Tendsto (fun k ↦ PDE.besselKineticEnergy (ωSeq k)) atTop
      (𝓝 (PDE.besselKineticEnergy (uLim : E2 → ℝ))) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let ωLim : E2 → ℝ := (uLim : E2 → ℝ)
  have hωLim2 : MemLp ωLim 2 μU := Lp.memLp uLim
  let F_lim : E2 × E2 → ℝ := fun p ↦ ωLim p.1 * PDE.besselGreenHalfPlane p.1 p.2 * ωLim p.2
  have hF_lim_int : Integrable F_lim (μU.prod μU) :=
    integrable_besselGreenHalfPlane_prod hLim1 hωLim2
  have hbox_lim : Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℝ) *
        ∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
          ωLim x * PDE.besselGreenHalfPlane x y * ωLim y)
      atTop (𝓝 (PDE.besselKineticEnergy ωLim)) := by
    have hdom : Tendsto
        (fun N : ℕ ↦ ∫ p, (truncBox (N : ℝ) ×ˢ truncBox (N : ℝ)).indicator F_lim p
          ∂(μU.prod μU))
        atTop (𝓝 (∫ p, F_lim p ∂(μU.prod μU))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖F_lim p‖)
        (Eventually.of_forall fun N ↦ hF_lim_int.aestronglyMeasurable.indicator
          ((measurableSet_truncBox (N : ℝ)).prod (measurableSet_truncBox (N : ℝ))))
        (Eventually.of_forall fun N ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self _ _)
        hF_lim_int.norm ?_
      have hU_mem : ∀ᵐ x ∂μU, x ∈ PDE.upperHalfPlane :=
        ae_restrict_mem PDE.measurableSet_upperHalfPlane
      have hprod_U : ∀ᵐ p ∂(μU.prod μU), p.1 ∈ PDE.upperHalfPlane ∧ p.2 ∈ PDE.upperHalfPlane :=
        (Measure.quasiMeasurePreserving_fst.ae hU_mem).and
          (Measure.quasiMeasurePreserving_snd.ae hU_mem)
      filter_upwards [hprod_U] with ⟨x, y⟩ ⟨hxU, hyU⟩
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (max |x 0| (x 1)) (max |y 0| (y 1)))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hlt : max (max |x 0| (x 1)) (max |y 0| (y 1)) < (N : ℝ) :=
        hN₀.trans_le (Nat.cast_le.mpr hN)
      have hxQ : x ∈ truncBox (N : ℝ) :=
        ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hlt,
          PDE.mem_upperHalfPlane_iff.mp hxU,
          ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hlt⟩
      have hyQ : y ∈ truncBox (N : ℝ) :=
        ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt,
          PDE.mem_upperHalfPlane_iff.mp hyU,
          ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt⟩
      exact (indicator_of_mem (Set.mk_mem_prod hxQ hyQ) F_lim).symm
    have hrep_N : ∀ N : ℕ,
        (∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
          ωLim x * PDE.besselGreenHalfPlane x y * ωLim y) =
          ∫ p, (truncBox (N : ℝ) ×ˢ truncBox (N : ℝ)).indicator F_lim p ∂(μU.prod μU) :=
      fun N ↦ by
        have hmQ := measurableSet_truncBox (N : ℝ)
        have hrestr : μU.restrict (truncBox (N : ℝ)) = volume.restrict (truncBox (N : ℝ)) := by
          dsimp only [μU]
          rw [Measure.restrict_restrict hmQ,
            inter_eq_left.mpr (truncBox_subset_upperHalfPlane (N : ℝ))]
        have hi := hF_lim_int.indicator (hmQ.prod hmQ)
        rw [integrable_indicator_iff (hmQ.prod hmQ), IntegrableOn] at hi
        change Integrable F_lim ((μU.prod μU).restrict (truncBox (N : ℝ) ×ˢ truncBox (N : ℝ))) at hi
        rw [← Measure.prod_restrict, hrestr] at hi
        rw [integral_indicator (hmQ.prod hmQ), ← Measure.prod_restrict, hrestr,
          integral_prod _ hi]
    have hhalf := hdom.const_mul (1 / 2 : ℝ)
    rw [← besselKineticEnergy_eq_half_prod_integral hLim1 hωLim2] at hhalf
    simpa only [hrep_N] using hhalf
  set C_st : ℝ := max (eLpNorm PDE.besselFundamental2D 4 volume).toReal 1
  have hC_st_pos : 0 < C_st := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C_tail : ℝ := C_st * (ν ^ (3 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) + ν ^ 2) +
    (eLpNorm PDE.besselFundamental2D 4 volume).toReal * ν ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) * μ
  have htail_zero : Tendsto
      (fun N : ℕ ↦ C_tail * ((N : ℝ) ^ (-(3 / 8 : ℝ)) +
        Real.exp (-Real.sqrt (N : ℝ) / 2) + (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 8 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun N : ℕ ↦ Real.exp (-Real.sqrt (N : ℝ) / 2)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(Real.sqrt r / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.atTop_div_const two_pos))
      exact (hexp.comp tendsto_natCast_atTop_atTop).congr fun N ↦ by simp [neg_div]
    have ht3 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using ((ht1.add ht2).add ht3).const_mul C_tail
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1_ev := (Metric.tendsto_nhds.mp hbox_lim) (ε / 3) (by positivity)
  have h2_ev := (Metric.tendsto_nhds.mp htail_zero) (ε / 3) (by positivity)
  obtain ⟨N, hN5, hbox_N, htail_N⟩ :=
    ((eventually_ge_atTop 5).and (h1_ev.and h2_ev)).exists
  have hN4 : (4 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 4 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  rw [Real.dist_eq] at hbox_N
  rw [Real.dist_eq, sub_zero] at htail_N
  have htail_k : ∀ k : ℕ,
      |PDE.besselKineticEnergy (ωSeq k) -
        (1 / 2 : ℝ) * ∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
          ωSeq k x * PDE.besselGreenHalfPlane x y * ωSeq k y| ≤
      C_tail * ((N : ℝ) ^ (-(3 / 8 : ℝ)) + Real.exp (-Real.sqrt (N : ℝ) / 2) + (N : ℝ)⁻¹) :=
    fun k ↦ by
      obtain ⟨hlb, hub⟩ := two_mul_besselKineticEnergy_sub_truncBox_bounds
        (h_nn k) (h_ev k) (h_anti k) (h1 k) (h2 k) (himp_int k) hN4
      have hn1_le : (eLpNorm (ωSeq k) 1 μU).toReal ≤ ν :=
        (eLpNorm_one_toReal_eq_integral (h1 k) (Eventually.of_forall (h_nn k))).trans_le
          (hmass_le k)
      have hn2_le : (eLpNorm (ωSeq k) 2 μU).toReal ≤ M₂ := hnorm2_le k
      have hn1_nn : 0 ≤ (eLpNorm (ωSeq k) 1 μU).toReal := ENNReal.toReal_nonneg
      have hn2_nn : 0 ≤ (eLpNorm (ωSeq k) 2 μU).toReal := ENNReal.toReal_nonneg
      have ht_rpow_nn : 0 ≤ (N : ℝ) ^ (-(3 / 8 : ℝ)) := Real.rpow_nonneg hN_pos.le _
      have ht_exp_nn : 0 ≤ Real.exp (-Real.sqrt (N : ℝ) / 2) := (Real.exp_pos _).le
      have hterm1 : C_st * ((N : ℝ) ^ (-(3 / 8 : ℝ)) *
            (eLpNorm (ωSeq k) 1 μU).toReal ^ (3 / 2 : ℝ) *
            (eLpNorm (ωSeq k) 2 μU).toReal ^ (1 / 2 : ℝ) +
          Real.exp (-Real.sqrt (N : ℝ) / 2) *
            (eLpNorm (ωSeq k) 1 μU).toReal ^ 2) ≤
          C_st * ((N : ℝ) ^ (-(3 / 8 : ℝ)) * ν ^ (3 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) +
            Real.exp (-Real.sqrt (N : ℝ) / 2) * ν ^ 2) := by
        have hCst_nn : 0 ≤ C_st := hC_st_pos.le
        gcongr
      have himp_nn : 0 ≤ impulseHalfPlane (ωSeq k) := by
        rw [impulseHalfPlane_def]
        exact integral_nonneg_of_ae
          ((ae_restrict_mem PDE.measurableSet_upperHalfPlane).mono fun x hxU ↦
            mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le (h_nn k x))
      have himp_le_k : impulseHalfPlane (ωSeq k) ≤ μ := himp_le k
      have hterm2 : (N : ℝ)⁻¹ * (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            (eLpNorm (ωSeq k) 1 μU).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm (ωSeq k) 2 μU).toReal ^ (1 / 2 : ℝ) *
            impulseHalfPlane (ωSeq k) ≤
          (N : ℝ)⁻¹ * ((eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            ν ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) * μ) := by
        rw [show (N : ℝ)⁻¹ * ((eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            ν ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) * μ) =
          (N : ℝ)⁻¹ * (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            ν ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) * μ by ring]
        gcongr
      have hcomb : C_st * ((N : ℝ) ^ (-(3 / 8 : ℝ)) * ν ^ (3 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) +
            Real.exp (-Real.sqrt (N : ℝ) / 2) * ν ^ 2) +
          (N : ℝ)⁻¹ * ((eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            ν ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) * μ) ≤
          C_tail * ((N : ℝ) ^ (-(3 / 8 : ℝ)) + Real.exp (-Real.sqrt (N : ℝ) / 2) + (N : ℝ)⁻¹) := by
        dsimp only [C_tail]
        have hA1 : 0 ≤ C_st * (ν ^ (3 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ)) := by positivity
        have hA2 : 0 ≤ C_st * ν ^ 2 := by positivity
        have hA3 : 0 ≤ (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            ν ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) * μ := by positivity
        have hinv_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
        nlinarith
      have hdiff_nn : 0 ≤ PDE.besselKineticEnergy (ωSeq k) -
          (1 / 2 : ℝ) * ∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
            ωSeq k x * PDE.besselGreenHalfPlane x y * ωSeq k y := by linarith
      rw [abs_of_nonneg hdiff_nn]
      linarith
  have hloc_tend := (tendsto_local_green_quadratic_of_weak (measurableSet_truncBox (N : ℝ))
    (truncBox_subset_upperHalfPlane (N : ℝ)) (truncBox_subset_ball hN_pos) hv_weak).const_mul
      (1 / 2 : ℝ)
  have hloc_congr : ∀ k : ℕ,
      (1 / 2 : ℝ) * (∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
        (v k : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (v k : E2 → ℝ) y) =
      (1 / 2 : ℝ) * ∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
        ωSeq k x * PDE.besselGreenHalfPlane x y * ωSeq k y := fun k ↦ by
    congr 1
    have hle_Q : volume.restrict (truncBox (N : ℝ)) ≤ μU := by
      dsimp only [μU]
      conv_lhs => rw [← inter_eq_left.mpr (truncBox_subset_upperHalfPlane (N : ℝ)),
        ← Measure.restrict_restrict (measurableSet_truncBox (N : ℝ))]
      exact Measure.restrict_le_self
    have hae_Q : (v k : E2 → ℝ) =ᵐ[volume.restrict (truncBox (N : ℝ))] ωSeq k :=
      (hv_coe k).filter_mono (ae_mono hle_Q)
    refine integral_congr_ae (hae_Q.mono fun x hx ↦ ?_)
    refine integral_congr_ae (hae_Q.mono fun y hy ↦ ?_)
    dsimp only; rw [hx, hy]
  have hloc_ev := (Metric.tendsto_nhds.mp hloc_tend) (ε / 3) (by positivity)
  filter_upwards [hloc_ev] with k hk
  rw [Real.dist_eq, hloc_congr k] at hk
  rw [Real.dist_eq]
  have htk := (htail_k k).trans_lt ((le_abs_self _).trans_lt htail_N)
  set E_k := PDE.besselKineticEnergy (ωSeq k)
  set Q_k := (1 / 2 : ℝ) * ∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
    ωSeq k x * PDE.besselGreenHalfPlane x y * ωSeq k y
  set Q_lim := (1 / 2 : ℝ) * ∫ x in truncBox (N : ℝ), ∫ y in truncBox (N : ℝ),
    ωLim x * PDE.besselGreenHalfPlane x y * ωLim y
  set E_lim := PDE.besselKineticEnergy ωLim
  have htri : |E_k - E_lim| ≤ |E_k - Q_k| + |Q_k - Q_lim| + |Q_lim - E_lim| := by
    calc |E_k - E_lim| = |(E_k - Q_k) + (Q_k - Q_lim) + (Q_lim - E_lim)| := by ring_nf
      _ ≤ |(E_k - Q_k) + (Q_k - Q_lim)| + |Q_lim - E_lim| := abs_add_le _ _
      _ ≤ |E_k - Q_k| + |Q_k - Q_lim| + |Q_lim - E_lim| := add_le_add_left (abs_add_le _ _) _
  linarith

end Papers.arxiv_2206_02174

end
