module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06968.SpsaEstimator

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Independence.CondExp

/-!
# Coordinatewise and Lyapunov Conditional Drift Inequalities for OGD-lb (Lemma 6)

Squared-distance potentials (`playerSqDist`, `weightedSqDist`), the pathwise single-step distance
expansion for `ogdLbStep`, conditional expectation vanishing for channel-weighted SPSA noise
cross-terms, the coordinatewise conditional drift inequalities (both indicator-retained and
indicator-dropped forms), the pre-monotone summed drift inequality, and Lemma 6 for strictly
monotone games under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_06968

open Filter MeasureTheory GameTheory Optimization
open ProbabilityTheory (Indep indep_of_indep_of_le_left)
open scoped Topology InnerProductSpace

/-! ### 1. Coordinatewise and Weighted Squared-Distance Potentials -/

section DistancePotentials
variable {N : ℕ} {d : Fin N → ℕ}
/-- Coordinatewise half-squared Euclidean distance `D_{i,k} = (1 / 2) * ‖a_i - a'_i‖ ^ 2`. -/
noncomputable def playerSqDist (a a' : ProfileSpace d) (i : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ‖a i - a' i‖ ^ 2
theorem playerSqDist_def (a a' : ProfileSpace d) :
    playerSqDist a a' = fun i ↦ (1 / 2 : ℝ) * ‖a i - a' i‖ ^ 2 := by rfl
@[simp, grind =] theorem playerSqDist_apply (a a' : ProfileSpace d) (i : Fin N) :
    playerSqDist a a' i = (1 / 2 : ℝ) * ‖a i - a' i‖ ^ 2 := by rfl
theorem playerSqDist_nonneg (a a' : ProfileSpace d) (i : Fin N) : 0 ≤ playerSqDist a a' i := by
  rw [playerSqDist_apply]; positivity
theorem sum_playerSqDist_eq (a a' : ProfileSpace d) :
    ∑ i : Fin N, playerSqDist a a' i = (1 / 2 : ℝ) * ‖a - a'‖ ^ 2 := by
  simp_rw [playerSqDist_apply, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
/-- Weighted Lyapunov potential `D_k = ∑_{i=1}^N p_i^{w - 1} D_{i,k}`. -/
noncomputable def weightedSqDist (p : Fin N → ℝ) (w : ℝ) (a a' : ProfileSpace d) : ℝ :=
  ∑ i : Fin N, (p i) ^ (w - 1) * playerSqDist a a' i
theorem weightedSqDist_def (p : Fin N → ℝ) (w : ℝ) : weightedSqDist (d := d) p w = fun a a' ↦
    ∑ i : Fin N, (p i) ^ (w - 1) * playerSqDist a a' i := by funext a a'; rfl
@[simp, grind =] theorem weightedSqDist_apply (p : Fin N → ℝ) (w : ℝ) (a a' : ProfileSpace d) :
    weightedSqDist p w a a' = ∑ i : Fin N, (p i) ^ (w - 1) * playerSqDist a a' i := by rfl
theorem weightedSqDist_nonneg {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (w : ℝ)
    (a a' : ProfileSpace d) : 0 ≤ weightedSqDist p w a a' :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hp i) _) (playerSqDist_nonneg a a' i)
theorem weightedSqDist_one (p : Fin N → ℝ) (a a' : ProfileSpace d) :
    weightedSqDist p 1 a a' = (1 / 2 : ℝ) * ‖a - a'‖ ^ 2 := by
  rw [weightedSqDist_apply]; simp only [sub_self, Real.rpow_zero, one_mul, sum_playerSqDist_eq]
end DistancePotentials

/-! ### 2. Pathwise Single-Step Distance Expansion -/

section PathwiseDrift
/-- Pathwise single-step coordinatewise distance expansion for `ogdLbStep`. -/
theorem playerSqDist_ogdLbStep_le {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) {a a' : ProfileSpace d}
    (ha : a ∈ piLpStrategySet A) (ha' : a' ∈ piLpStrategySet A) {δ : ℝ} (hδ0 : 0 < δ)
    (hδr : ∀ j, δ < r j) {γ_base : ℝ} (hγ_base : 0 ≤ γ_base) (w : ℝ) {p : Fin N → ℝ}
    {i : Fin N} (hp : 0 < p i) (γ : Fin N → ℝ) (lam : ∀ j, UnitSphere d j) (ind : Fin N → ℝ)
    (hind : ind i = 0 ∨ ind i = 1) (rho zeta : ∀ j, ActionSpace d j)
    (hdecomp : spsaGradEst c r u δ a lam i = partialGrad u i a + rho i + zeta i)
    (hzeta : ‖zeta i‖ ≤ L i * pivotLipFactor A r * δ) {C : Fin N → ℝ}
    (hC : |⟪partialGrad u i a, a i - a' i⟫_ℝ| ≤ C i) :
    playerSqDist (ogdLbStep A c r u γ δ a lam ind) a' i ≤
      playerSqDist a a' i + (|γ i - γ_base * (p i) ^ (-w)| * C i) * ind i +
        ((γ i - γ_base * (p i) ^ (-w)) * ⟪rho i, a i - a' i⟫_ℝ) * ind i +
        (|γ i - γ_base * (p i) ^ (-w)| *
          (actionDiam A i * L i * pivotLipFactor A r * δ)) * ind i +
        (γ_base / (p i) ^ w * ⟪partialGrad u i a, a i - a' i⟫_ℝ) * ind i +
        (γ_base / (p i) ^ w * ⟪rho i, a i - a' i⟫_ℝ) * ind i +
        (γ_base / (p i) ^ w * (actionDiam A i * L i * pivotLipFactor A r * δ)) * ind i +
        ((1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / δ ^ 2) * (γ i) ^ 2) * ind i := by
  rcases hind with hi | hi
  · simp [playerSqDist_apply, ogdLbStep_apply, hi]
  · simp only [hi, mul_one]; set ghat := spsaGradEst c r u δ a lam i
    have hnonexp : ‖ogdLbStep A c r u γ δ a lam ind i - a' i‖ ≤ ‖(a i - a' i) + γ i • ghat‖ := by
      rw [ogdLbStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        projActionSet_eq_hilbertProjection (hgame.nonempty i) (hgame.isComplete i) (hgame.convex i)]
      have hdist := (lipschitzWith_one_hilbertProjection (A i) (hgame.nonempty i)
        (hgame.isComplete i) (hgame.convex i)).dist_le_mul (a i + γ i • ghat) (a' i)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hilbertProjection_eq_self
        (hgame.nonempty i) (hgame.isComplete i) (hgame.convex i)
        ((mem_piLpStrategySet_iff.mp ha') i)] at hdist; exact hdist.trans_eq (by congr 1; abel)
    have hsq_le : playerSqDist (ogdLbStep A c r u γ δ a lam ind) a' i ≤ playerSqDist a a' i +
        γ i * ⟪ghat, a i - a' i⟫_ℝ + (1 / 2 : ℝ) * ‖ghat‖ ^ 2 * (γ i) ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm ghat (a i - a' i), norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hpow; simp only [playerSqDist_apply]; linarith
    have hquad_le : (1 / 2 : ℝ) * ‖ghat‖ ^ 2 * (γ i) ^ 2 ≤
        (1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / δ ^ 2) * (γ i) ^ 2 := by
      have := norm_spsaGradEst_sq_le hgame hδ0 hδr ha lam i; gcongr
    have hzeta_in : |⟪zeta i, a i - a' i⟫_ℝ| ≤ actionDiam A i * L i * pivotLipFactor A r * δ :=
      (abs_real_inner_le_norm _ _).trans <| (mul_le_mul hzeta (hgame.norm_sub_le_actionDiam
        ((mem_piLpStrategySet_iff.mp ha) i) ((mem_piLpStrategySet_iff.mp ha') i)) (norm_nonneg _)
        (by have := hgame.lipschitz_nonneg i; have := pivotLipFactor_nonneg A r; positivity)
        ).trans_eq (by ring)
    set gt := γ i - γ_base * (p i) ^ (-w); set gb := γ_base / (p i) ^ w
    have hlin : γ i * ⟪ghat, a i - a' i⟫_ℝ = gt * ⟪partialGrad u i a, a i - a' i⟫_ℝ +
        gt * ⟪rho i, a i - a' i⟫_ℝ + gt * ⟪zeta i, a i - a' i⟫_ℝ +
        gb * ⟪partialGrad u i a, a i - a' i⟫_ℝ + gb * ⟪rho i, a i - a' i⟫_ℝ +
        gb * ⟪zeta i, a i - a' i⟫_ℝ := by
      rw [show γ i = gt + gb by dsimp [gt, gb]; rw [Real.rpow_neg hp.le, ← div_eq_mul_inv]; ring,
        hdecomp, inner_add_left, inner_add_left]; ring
    have hmul_abs (x y M : ℝ) (h : |y| ≤ M) : x * y ≤ |x| * M :=
      (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have hb1 := hmul_abs gt _ _ hC; have hb2 := hmul_abs gt _ _ hzeta_in
    have hb3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hzeta_in)
      (div_nonneg hγ_base (Real.rpow_pos_of_pos hp w).le)
    dsimp only [gt, gb] at hlin hb1 hb2 hb3; linarith only [hsq_le, hquad_le, hlin, hb1, hb2, hb3]
end PathwiseDrift

/-! ### 3. Conditional Expectation Vanishing and Coordinatewise Drift -/

section MeasHelpers
private lemma measurable_pi_of_eval {Ω' ι : Type*} {β : ι → Type*} [∀ j, MeasurableSpace (β j)]
    (m : MeasurableSpace Ω') {f : Ω' → ∀ j, β j} (hg : ∀ j, Measurable[m] (fun ω ↦ f ω j)) :
    Measurable[m] f := by let _ : MeasurableSpace Ω' := m; exact Measurable.of_eval hg
private lemma measurable_spsaGradEst_comp {Ω : Type*} {N : ℕ} {d : Fin N → ℕ}
    {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) {m : MeasurableSpace Ω} {δ : ℝ} (hδ0 : 0 < δ)
    (hδr : ∀ j, δ < r j) {a : Ω → ProfileSpace d} (ha : Measurable[m] a)
    (ha_mem : ∀ ω, a ω ∈ piLpStrategySet A) {lam : ∀ j, Ω → UnitSphere d j}
    (hlam : ∀ j, Measurable[m] (lam j)) (i : Fin N) :
    Measurable[m] (fun ω ↦ spsaGradEst c r u δ (a ω) (fun j ↦ lam j ω) i) := by
  have ha_c := fun j ↦ (PiLp.continuous_apply 2 (ActionSpace d) j).measurable.comp ha
  have happ_c : ∀ j, Measurable[m] (fun ω ↦ appliedAction c r δ (a ω) (fun j' ↦ lam j' ω) j) :=
    fun j ↦ by
      simp only [appliedAction_apply, perturbDir_apply]
      exact (ha_c j).add (((measurable_subtype_coe.comp (hlam j)).sub
        (((ha_c j).sub measurable_const).const_smul (r j)⁻¹)).const_smul δ)
  have hu_m := (hgame.continuousOn i).domRestrict.measurable.comp ((measurable_pi_of_eval m
    happ_c).subtype_mk (h := fun ω j _ ↦ (mem_piLpStrategySet_iff.mp
      (hgame.appliedAction_mem_piLpStrategySet (ha_mem ω) hδ0 hδr _)) j))
  simp only [spsaGradEst_def]
  exact (hu_m.const_mul ((d i : ℝ) / δ)).smul (measurable_subtype_coe.comp (hlam i))
private lemma mul_rpow_sub_one {p w : ℝ} (hp : 0 < p) (c : ℝ) :
    (c / p ^ w) * p = c / p ^ (w - 1) := by
  rw [show p ^ w = p ^ (w - 1) * p from by rw [← Real.rpow_add_one hp.ne', sub_add_cancel]]
  field_simp [(Real.rpow_pos_of_pos hp _).ne', hp.ne']
private lemma sum_weighted_partialGrad_terms {N : ℕ} {d : Fin N → ℕ} {u : UtilityFn d}
    {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) {a a' : ProfileSpace d} (γ_k w : ℝ) :
    ∑ i : Fin N, (p i) ^ (w - 1) *
        ((γ_k / (p i) ^ (w - 1)) * ⟪partialGrad u i a, a i - a' i⟫_ℝ) =
      γ_k * ⟪pseudoGrad u a, a - a'⟫_ℝ := by
  have hcongr (i : Fin N) : (p i) ^ (w - 1) * ((γ_k / (p i) ^ (w - 1)) *
      ⟪partialGrad u i a, a i - a' i⟫_ℝ) = γ_k * ⟪partialGrad u i a, a i - a' i⟫_ℝ := by
    field_simp [(Real.rpow_pos_of_pos (hp i) _).ne']
  simp_rw [hcongr, ← Finset.mul_sum, inner_pseudoGrad_left, PiLp.sub_apply]
private lemma sum_weighted_bias_terms {N : ℕ} {d : Fin N → ℕ} (A : ActionSets d)
    (r L : Fin N → ℝ) {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (γ_k δ_k w : ℝ) :
    ∑ i : Fin N, (p i) ^ (w - 1) *
        ((γ_k / (p i) ^ (w - 1)) * (actionDiam A i * L i * pivotLipFactor A r * δ_k)) =
      ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * γ_k * δ_k :=
  Finset.sum_congr rfl fun i _ ↦ by field_simp [(Real.rpow_pos_of_pos (hp i) _).ne']
end MeasHelpers

section CoordinatewiseConditionalDrift
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
  {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L p : Fin N → ℝ} {u : UtilityFn d}
  {γ_seq : Fin N → ℕ → Ω → ℝ} {δ_seq : ℕ → ℝ} {a₁ : Ω → ProfileSpace d}
  {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}

private lemma integrable_I_seq (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) (i : Fin N)
    {k : ℕ} (hk : 1 ≤ k) : Integrable (I_seq i k) ℙ :=
  have := hnoise.isProbabilityMeasure
  Integrable.of_bound (hnoise.measurable_I i hk).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
    rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> simp [h])
private lemma integrable_mul_I (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) {φ : Ω → ℝ} (hφ : Integrable φ ℙ) :
    Integrable (fun ω ↦ φ ω * I_seq i k ω) ℙ :=
  hφ.norm.mono' (hφ.aestronglyMeasurable.mul (hnoise.measurable_I i hk).aestronglyMeasurable)
    (.of_forall fun ω ↦ by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; rcases
      hnoise.I_eq_zero_or_one i hk ω with h | h <;> simp [h])
private lemma stronglyMeasurable_I_stage (i : Fin N) (k : ℕ) :
    StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k ⊔
        MeasurableSpace.comap (fun ω j ↦ I_seq j k ω) inferInstance] (I_seq i k) :=
  (((measurable_pi_apply i).comp (comap_measurable (fun ω j ↦ I_seq j k ω))).mono
    (le_sup_right (a := ogdLbFiltration a₁ lam_seq I_seq k)) le_rfl).stronglyMeasurable
private lemma filtr_sup_I_le (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {k : ℕ}
    (hk : 1 ≤ k) : ogdLbFiltration a₁ lam_seq I_seq k ⊔
      MeasurableSpace.comap (fun ω j ↦ I_seq j k ω) inferInstance ≤ mΩ :=
  sup_le ((ogdLbFiltration a₁ lam_seq I_seq).le k)
    ((measurable_pi_iff.mpr fun j ↦ hnoise.measurable_I j hk).comap_le)
private lemma condExp_add7_smul (m : MeasurableSpace Ω) (c1 c4 c5 c6 : ℝ)
    {f0 f1 f2 f3 f4 f5 f6 : Ω → ℝ} (h0 : Integrable f0 ℙ) (h1 : Integrable f1 ℙ)
    (h2 : Integrable f2 ℙ) (h3 : Integrable f3 ℙ) (h4 : Integrable f4 ℙ)
    (h5 : Integrable f5 ℙ) (h6 : Integrable f6 ℙ) :
    ℙ[f0 + c1 • f1 + f2 + f3 + c4 • f4 + c5 • f5 + c6 • f6 | m] =ᵐ[ℙ] fun ω ↦
      ℙ[f0 | m] ω + c1 * ℙ[f1 | m] ω + ℙ[f2 | m] ω + ℙ[f3 | m] ω +
        c4 * ℙ[f4 | m] ω + c5 * ℙ[f5 | m] ω + c6 * ℙ[f6 | m] ω := by
  have h01 := h0.add (h1.smul c1); have h02 := h01.add h2; have h03 := h02.add h3
  have h04 := h03.add (h4.smul c4); have h05 := h04.add (h5.smul c5)
  filter_upwards [condExp_add h05 (h6.smul c6) m, condExp_add h04 (h5.smul c5) m,
    condExp_add h03 (h4.smul c4) m, condExp_add h02 h3 m, condExp_add h01 h2 m,
    condExp_add h0 (h1.smul c1) m, condExp_smul c1 f1 m, condExp_smul c4 f4 m,
    condExp_smul c5 f5 m, condExp_smul c6 f6 m] with ω a6 a5 a4 a3 a2 a1 s1 s4 s5 s6
  simp only [a6, Pi.add_apply, a5, a4, a3, a2, a1, s1, s4, s5, s6, Pi.smul_apply, smul_eq_mul]

/-- Conditional expectation of the stage-`k` channel indicator `I_i^k` given `ℱ_k` is `p i`. -/
theorem condExp_I_seq_ae_eq (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (i : Fin N) {k : ℕ} (hk : 1 ≤ k) :
    ℙ[I_seq i k | ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] fun _ ↦ p i := by
  have := hnoise.isProbabilityMeasure
  have hind : Indep (ogdLbFiltration a₁ lam_seq I_seq k)
      (MeasurableSpace.comap (I_seq i k) inferInstance) ℙ :=
    (indep_of_indep_of_le_left (hnoise.indep_stage_filtration hk) (((measurable_pi_apply i).comp
      (measurable_snd.comp (comap_measurable (fun ω ↦ (fun j ↦ lam_seq j k ω,
        fun j ↦ I_seq j k ω))))).comap_le)).symm
  refine (hind.condExp_eq_of_le_of_stronglyMeasurable_sup bot_le
    ((ogdLbFiltration a₁ lam_seq I_seq).le k) (hnoise.measurable_I i hk).comap_le
    (((comap_measurable (I_seq i k)).mono (le_sup_right (a := (⊥ : MeasurableSpace Ω)))
      le_rfl).stronglyMeasurable) (integrable_I_seq hnoise i hk)).trans (.of_forall fun ω ↦ ?_)
  rw [condExp_bot, hnoise.integral_I i hk]

section WithStageHypotheses
variable (hgame : IsConcaveLipschitzGame A c r L u)
  (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
  (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ} (hk : 1 ≤ k)
  (hδ0 : ∀ s, 1 ≤ s → s ≤ k → 0 < δ_seq s) (hδr : ∀ s, 1 ≤ s → s ≤ k → ∀ j, δ_seq s < r j)
include hgame hnoise hadapt hk hδ0 hδr

private lemma condExp_spsaNoise_filtr_sup_I_ae_eq_zero (i : Fin N) :
    ℙ[fun ω ↦ spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω |
        ogdLbFiltration a₁ lam_seq I_seq k ⊔
          MeasurableSpace.comap (fun ω j ↦ I_seq j k ω) inferInstance] =ᵐ[ℙ] 0 := by
  have := hnoise.isProbabilityMeasure
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k
  let X : Ω → ActionSpace d i := fun ω ↦ spsaGradEst c r u (δ_seq k) (traj ω) (lam_seq · k ω) i
  have hX_int := integrable_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i
  have hm_est : StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k ⊔
      MeasurableSpace.comap (fun ω j ↦ lam_seq j k ω) inferInstance] X :=
    (measurable_spsaGradEst_comp hgame (m := ogdLbFiltration a₁ lam_seq I_seq k ⊔
        MeasurableSpace.comap (fun ω j ↦ lam_seq j k ω) inferInstance) (hδ0 k hk le_rfl)
      (hδr k hk le_rfl) ((stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt
        (fun s hs h ↦ hδ0 s hs h.le) (fun s hs h ↦ hδr s hs h.le)).measurable.mono le_sup_left
        le_rfl) (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq
        k) (fun j ↦ ((measurable_pi_apply j).comp (comap_measurable
        (fun ω j' ↦ lam_seq j' k ω))).mono le_sup_right le_rfl) i).stronglyMeasurable
  rw [show (fun ω ↦ spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω) =
    X - ℙ[X | ogdLbFiltration a₁ lam_seq I_seq k] from
    funext (spsaNoise_apply A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k)]
  filter_upwards [condExp_sub hX_int integrable_condExp _,
    (hnoise.indep_lam_filtration_sup_I hk).symm.condExp_eq_of_le_of_stronglyMeasurable_sup
      (le_sup_left : ogdLbFiltration a₁ lam_seq I_seq k ≤ _) (filtr_sup_I_le hnoise hk)
      ((measurable_pi_iff.mpr fun j ↦ hnoise.measurable_lam j hk).comap_le) hm_est hX_int]
    with ω hsub heq
  change _ = (0 : ActionSpace d i)
  rw [hsub, Pi.sub_apply, heq, condExp_of_stronglyMeasurable (filtr_sup_I_le hnoise hk)
    (stronglyMeasurable_condExp.mono le_sup_left) integrable_condExp, sub_self]
omit hk in
private lemma stronglyMeasurable_traj_diff (i : Fin N) (a' : ProfileSpace d) :
    StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k]
      (fun ω ↦ ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i) :=
  ((PiLp.continuous_apply 2 (ActionSpace d) i).comp_stronglyMeasurable
    (stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt (fun s hs h ↦ hδ0 s hs h.le)
      (fun s hs h ↦ hδr s hs h.le))).sub stronglyMeasurable_const
omit hadapt hk hδ0 hδr in
private lemma norm_traj_diff_le (i : Fin N) (a' : ProfileSpace d) (ω : Ω) :
    ‖ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i‖ ≤
      actionDiam A i + ‖c i - a' i‖ := by
  have hsub := hgame.norm_sub_le_actionDiam ((mem_piLpStrategySet_iff.mp
    (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω)) i)
    (hgame.center_mem i)
  rw [show ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i =
    (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - c i) + (c i - a' i) by abel]
  exact (norm_add_le _ _).trans (by gcongr)
private lemma integrable_mul_inner_spsaNoise (i : Fin N) (a' : ProfileSpace d)
    {φ : Ω → ℝ} (hφ : Integrable φ ℙ) :
    Integrable (fun ω ↦ φ ω * ⟪spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω,
      ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ) ℙ := by
  have := hnoise.isProbabilityMeasure
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k
  let B : ℝ := 2 * (utilityBound A u i / δ_seq k) * (actionDiam A i + ‖c i - a' i‖)
  have hbd (ω) : ‖spsaGradEst c r u (δ_seq k) (traj ω) (lam_seq · k ω) i‖ ≤
      utilityBound A u i / δ_seq k := norm_spsaGradEst_le hgame (hδ0 k hk le_rfl)
    (hδr k hk le_rfl) (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq
      I_seq k ω) _ i
  have h1 : 0 ≤ utilityBound A u i / δ_seq k :=
    div_nonneg (utilityBound_nonneg A u i) (hδ0 k hk le_rfl).le
  refine (hφ.norm.const_mul B).mono' (hφ.aestronglyMeasurable.mul
    (continuous_inner.comp_aestronglyMeasurable ((integrable_spsaNoise A c r u γ_seq δ_seq a₁
      lam_seq I_seq ℙ hgame hnoise hadapt hk hδ0 hδr i).aestronglyMeasurable.prodMk
      ((stronglyMeasurable_traj_diff hgame hnoise hadapt hδ0 hδr i a').mono
        ((ogdLbFiltration a₁ lam_seq I_seq).le k)).aestronglyMeasurable))) ?_
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm
    (m := ogdLbFiltration a₁ lam_seq I_seq k) (.of_forall hbd)] with ω hce
  have hρ : ‖spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ≤
      2 * (utilityBound A u i / δ_seq k) := by
    rw [spsaNoise_apply]; exact (norm_sub_le _ _).trans (by linarith [hbd ω, hce])
  have hin : |⟪spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω, traj ω i - a' i⟫_ℝ| ≤ B :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hρ (norm_traj_diff_le hgame hnoise i a' ω)
      (norm_nonneg _) (by positivity))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; nlinarith [abs_nonneg (φ ω)]
private lemma condExp_mul_inner_spsaNoise_ae_eq_zero_aux (i : Fin N) (a' : ProfileSpace d)
    {φ : Ω → ℝ} (hφ_m : StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k ⊔
      MeasurableSpace.comap (fun ω j ↦ I_seq j k ω) inferInstance] φ)
    (hφ_int : Integrable φ ℙ) :
    ℙ[fun ω ↦ φ ω * ⟪spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω,
        ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ |
      ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] 0 := by
  have := hnoise.isProbabilityMeasure
  let ρ := spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k
  let v : Ω → ActionSpace d i := fun ω ↦
    ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i
  refine (condExp_condExp_of_le (μ := ℙ) (f := fun ω ↦ φ ω * ⟪ρ ω, v ω⟫_ℝ)
    (le_sup_left : ogdLbFiltration a₁ lam_seq I_seq k ≤ _) (filtr_sup_I_le hnoise hk)).symm.trans
    ((condExp_congr_ae ?_).trans (by rw [condExp_zero]))
  filter_upwards [condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ) (μ := ℙ)
    (m := ogdLbFiltration a₁ lam_seq I_seq k ⊔
      MeasurableSpace.comap (fun ω j ↦ I_seq j k ω) inferInstance)
    (hφ_m.smul ((stronglyMeasurable_traj_diff hgame hnoise hadapt hδ0 hδr i a').mono le_sup_left))
    ((integrable_mul_inner_spsaNoise hgame hnoise hadapt hk hδ0 hδr i a' hφ_int).congr
      (.of_forall fun ω ↦ (real_inner_smul_right (ρ ω) (v ω) (φ ω)).symm))
    (integrable_spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ hgame hnoise hadapt hk hδ0 hδr i),
    condExp_spsaNoise_filtr_sup_I_ae_eq_zero hgame hnoise hadapt hk hδ0 hδr i] with ω hb h0
  change ℙ[fun ω' ↦ φ ω' * ⟪ρ ω', v ω'⟫_ℝ | _] ω = 0
  rw [show (fun ω' ↦ φ ω' * ⟪ρ ω', v ω'⟫_ℝ) = fun ω' ↦ innerSL ℝ (ρ ω') ((φ • v) ω') from
    funext fun ω' ↦ (real_inner_smul_right (ρ ω') (v ω') (φ ω')).symm,
    hb, show ℙ[ρ | _] ω = 0 from h0, map_zero, zero_apply]

/-- Conditional expectation of the step-error weighted SPSA noise cross-term vanishes
given `ℱ_k`. -/
theorem condExp_stepError_mul_inner_spsaNoise_ae_eq_zero
    (γ_base : ℕ → ℝ) (w : ℝ) (i : Fin N) (a' : ProfileSpace d) :
    ℙ[fun ω ↦ (γ_seq i k ω - γ_base k * (p i) ^ (-w)) *
        ⟪spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω,
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ *
        I_seq i k ω | ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] 0 := by
  have := hnoise.isProbabilityMeasure
  have hle : ogdLbFiltration a₁ lam_seq I_seq k ⊔ MeasurableSpace.comap (I_seq i k) inferInstance ≤
      ogdLbFiltration a₁ lam_seq I_seq k ⊔
        MeasurableSpace.comap (fun ω j ↦ I_seq j k ω) inferInstance :=
    sup_le_sup_left ((measurable_pi_apply i).comp
      (comap_measurable (fun ω j ↦ I_seq j k ω))).comap_le _
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k
  let ρ := spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k
  rw [show (fun ω ↦ (γ_seq i k ω - γ_base k * (p i) ^ (-w)) * ⟪ρ ω, traj ω i - a' i⟫_ℝ *
      I_seq i k ω) = fun ω ↦ ((γ_seq i k ω - γ_base k * (p i) ^ (-w)) * I_seq i k ω) *
      ⟪ρ ω, traj ω i - a' i⟫_ℝ from funext fun ω ↦ by ring]
  exact condExp_mul_inner_spsaNoise_ae_eq_zero_aux hgame hnoise hadapt hk hδ0 hδr i a'
    (((((isChannelAdaptedStep_iff.mp hadapt) i k hk).1.mono hle).sub
      (stronglyMeasurable_const (b := γ_base k * (p i) ^ (-w)))).mul
      (stronglyMeasurable_I_stage i k))
    (integrable_mul_I hnoise hk i (((isChannelAdaptedStep_iff.mp hadapt) i k hk).2.2.sub
      (integrable_const (γ_base k * (p i) ^ (-w)))))

/-- Conditional expectation of the unweighted SPSA noise cross-term vanishes given `ℱ_k`. -/
theorem condExp_inner_spsaNoise_mul_I_ae_eq_zero (i : Fin N) (a' : ProfileSpace d) :
    ℙ[fun ω ↦ ⟪spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω,
        ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ *
        I_seq i k ω | ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] 0 := by
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k
  let ρ := spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k
  rw [show (fun ω ↦ ⟪ρ ω, traj ω i - a' i⟫_ℝ * I_seq i k ω) =
      fun ω ↦ I_seq i k ω * ⟪ρ ω, traj ω i - a' i⟫_ℝ from funext fun ω ↦ mul_comm _ _]
  exact condExp_mul_inner_spsaNoise_ae_eq_zero_aux hgame hnoise hadapt hk hδ0 hδr i a'
    (stronglyMeasurable_I_stage i k) (integrable_I_seq hnoise i hk)

omit hk in
private lemma stronglyMeasurable_partialGrad_traj (i : Fin N) :
    StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k] (fun ω ↦
      partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)) :=
  (((hgame.continuousOn_partialGrad i).comp_continuous continuous_subtype_val
    fun x ↦ x.2).measurable.comp ((stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt
      (fun s hs h ↦ hδ0 s hs h.le) (fun s hs h ↦ hδr s hs h.le)).measurable.subtype_mk
      (h := fun ω ↦ ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq
        I_seq k ω))).stronglyMeasurable
omit hk in
private lemma integrable_gamma_partialGrad (c₀ : ℝ) (i : Fin N) (a' : ProfileSpace d) :
    Integrable (fun ω ↦ c₀ * ⟪partialGrad u i
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
      ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ) ℙ := by
  have := hnoise.isProbabilityMeasure
  obtain ⟨M, hM⟩ := (isCompact_piLpStrategySet hgame.isCompact).exists_bound_of_continuousOn
    (hgame.continuousOn_partialGrad i)
  refine Integrable.of_bound ((((stronglyMeasurable_const (b := c₀)).mul
    ((stronglyMeasurable_partialGrad_traj hgame hnoise hadapt hδ0 hδr i).inner (𝕜 := ℝ)
      (stronglyMeasurable_traj_diff hgame hnoise hadapt hδ0 hδr i a'))).mono
    ((ogdLbFiltration a₁ lam_seq I_seq).le k)).aestronglyMeasurable)
    (|c₀| * (M * (actionDiam A i + ‖c i - a' i‖))) (.of_forall fun ω ↦ ?_)
  have hMω := hM _ (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq
    I_seq k ω)
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _
    _).trans (mul_le_mul hMω (norm_traj_diff_le hgame hnoise i a' ω) (norm_nonneg _)
    ((norm_nonneg _).trans hMω))) (abs_nonneg _)

/-- Conditional expectation of the channel-gated partial-gradient inner product equals the
`p_i`-scaled partial-gradient inner product. -/
theorem condExp_inner_partialGrad_mul_I_ae_eq (γ_base : ℕ → ℝ) (w : ℝ) (i : Fin N)
    (a' : ProfileSpace d) :
    ℙ[fun ω ↦ (γ_base k / (p i) ^ w *
        ⟪partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ) *
        I_seq i k ω | ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] fun ω ↦
      (γ_base k / (p i) ^ (w - 1)) *
        ⟪partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ := by
  have := hnoise.isProbabilityMeasure
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k
  let f : Ω → ℝ := fun ω ↦ γ_base k / (p i) ^ w * ⟪partialGrad u i (traj ω), traj ω i - a' i⟫_ℝ
  have hf_m : StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k] f :=
    stronglyMeasurable_const.mul ((stronglyMeasurable_partialGrad_traj hgame hnoise hadapt hδ0
      hδr i).inner (𝕜 := ℝ) (stronglyMeasurable_traj_diff hgame hnoise hadapt hδ0 hδr i a'))
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ogdLbFiltration a₁ lam_seq I_seq k)
    hf_m (integrable_mul_I hnoise hk i (integrable_gamma_partialGrad hgame hnoise hadapt hδ0 hδr
      (γ_base k / (p i) ^ w) i a')) (integrable_I_seq hnoise i hk),
    condExp_I_seq_ae_eq hnoise i hk] with ω hp hi
  change (ℙ[f * I_seq i k | ogdLbFiltration a₁ lam_seq I_seq k]) ω = _
  rw [hp, Pi.mul_apply, hi]; dsimp only [f]
  rw [mul_right_comm, mul_rpow_sub_one (hnoise.p_pos i) (γ_base k)]

omit hk hδ0 hδr in
private lemma integrable_playerSqDist_traj {m : ℕ}
    (hm0 : ∀ s, 1 ≤ s → s < m → 0 < δ_seq s) (hmr : ∀ s, 1 ≤ s → s < m → ∀ j, δ_seq s < r j)
    (i : Fin N) {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) :
    Integrable (fun ω ↦ playerSqDist
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq m ω) a' i) ℙ := by
  have := hnoise.isProbabilityMeasure
  refine Integrable.of_bound ((((PiLp.continuous_apply 2 (ActionSpace d) i).comp_stronglyMeasurable
    ((stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt hm0 hmr).mono
      ((ogdLbFiltration a₁ lam_seq I_seq).le m))).sub stronglyMeasurable_const).norm.pow 2
    |>.const_mul (1 / 2 : ℝ)).aestronglyMeasurable ((1 / 2 : ℝ) * (actionDiam A i) ^ 2)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (playerSqDist_nonneg _ _ _), playerSqDist_apply]
  have hsub := hgame.norm_sub_le_actionDiam ((mem_piLpStrategySet_iff.mp
    (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq m ω)) i)
    ((mem_piLpStrategySet_iff.mp ha') i)
  gcongr
omit hgame hδ0 hδr in
private lemma condExp_stepErr_mul_I_le (γ_base : ℕ → ℝ) (w : ℝ) (i : Fin N) :
    ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| * I_seq i k ω' |
      ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ]
    ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| |
      ogdLbFiltration a₁ lam_seq I_seq k] := by
  have := hnoise.isProbabilityMeasure
  have herr := (((isChannelAdaptedStep_iff.mp hadapt) i k hk).2.2.sub
    (integrable_const (γ_base k * (p i) ^ (-w)))).abs
  exact condExp_mono (integrable_mul_I hnoise hk i herr) herr (.of_forall fun ω ↦ by
    rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> simp [h, abs_nonneg])
omit hgame hδ0 hδr in
private lemma condExp_sq_mul_I_le (i : Fin N) :
    ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 * I_seq i k ω' | ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ]
    ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 | ogdLbFiltration a₁ lam_seq I_seq k] :=
  have := hnoise.isProbabilityMeasure; have hq := ((isChannelAdaptedStep_iff.mp hadapt) i k hk).2.1
  condExp_mono (integrable_mul_I hnoise hk i hq) hq (.of_forall fun ω ↦ by
    rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> simp [h, sq_nonneg])
omit hgame hadapt hk hδ0 hδr in
private lemma condExp_stepErr_eq_zero_of_exact (γ_base : ℕ → ℝ) (w : ℝ) (i : Fin N)
    (hγ : ∀ ω, γ_seq i k ω = γ_base k * (p i) ^ (-w)) :
    ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| |
      ogdLbFiltration a₁ lam_seq I_seq k] = 0 := by
  have := hnoise.isProbabilityMeasure
  rw [show (fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)|) = (0 : Ω → ℝ) from
    funext fun ω' ↦ by simp [hγ ω'], condExp_zero]
omit hgame hadapt hk hδ0 hδr in
private lemma condExp_sq_eq_const_of_exact (γ_base : ℕ → ℝ) (w : ℝ) (i : Fin N)
    (hγ : ∀ ω, γ_seq i k ω = γ_base k * (p i) ^ (-w)) :
    ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 | ogdLbFiltration a₁ lam_seq I_seq k] =
      fun _ ↦ (γ_base k / (p i) ^ w) ^ 2 := by
  have := hnoise.isProbabilityMeasure
  rw [show (fun ω' ↦ (γ_seq i k ω') ^ 2) = fun _ ↦ (γ_base k / (p i) ^ w) ^ 2 from
    funext fun ω' ↦ by rw [hγ ω', Real.rpow_neg (hnoise.p_pos i).le, ← div_eq_mul_inv],
    condExp_const ((ogdLbFiltration a₁ lam_seq I_seq).le k) _]

/-- Coordinatewise conditional drift inequality retaining the update indicator `I_seq i k`. -/
theorem condExp_playerSqDist_le_indicator
    (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    (i : Fin N) {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A)
    (C : Fin N → ℝ) (hC : ∀ a ∈ piLpStrategySet A, |⟪partialGrad u i a, a i - a' i⟫_ℝ| ≤ C i) :
    ℙ[fun ω ↦ playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' i |
        ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' i +
        (C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k) *
          ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| * I_seq i k ω' |
            ogdLbFiltration a₁ lam_seq I_seq k] ω +
        (γ_base k / (p i) ^ (w - 1)) *
          ⟪partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
            ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ +
        (γ_base k / (p i) ^ (w - 1)) * (actionDiam A i * L i * pivotLipFactor A r * δ_seq k) +
        (1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) *
          ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 * I_seq i k ω' |
            ogdLbFiltration a₁ lam_seq I_seq k] ω := by
  have := hnoise.isProbabilityMeasure
  let a_k := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k
  let ρ := spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k
  let d_k : Ω → ℝ := fun ω ↦ playerSqDist (a_k ω) a' i
  let err : Ω → ℝ := fun ω ↦ |γ_seq i k ω - γ_base k * (p i) ^ (-w)| * I_seq i k ω
  let n1 : Ω → ℝ := fun ω ↦
    (γ_seq i k ω - γ_base k * (p i) ^ (-w)) * ⟪ρ ω, a_k ω i - a' i⟫_ℝ * I_seq i k ω
  let n2 : Ω → ℝ := fun ω ↦ ⟪ρ ω, a_k ω i - a' i⟫_ℝ * I_seq i k ω
  let dr : Ω → ℝ := fun ω ↦
    (γ_base k / (p i) ^ w * ⟪partialGrad u i (a_k ω), a_k ω i - a' i⟫_ℝ) * I_seq i k ω
  let qterm : Ω → ℝ := fun ω ↦ (γ_seq i k ω) ^ 2 * I_seq i k ω
  let c_err := C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k
  let c_bias := γ_base k / (p i) ^ w * (actionDiam A i * L i * pivotLipFactor A r * δ_seq k)
  let c_var := (1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2)
  have hae_pw : ∀ᵐ ω ∂ℙ, playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
      (k + 1) ω) a' i ≤ (d_k + c_err • err + n1 + dr + (γ_base k / (p i) ^ w) • n2 +
        c_bias • I_seq i k + c_var • qterm) ω := by
    filter_upwards [norm_spsaBias_le hgame hnoise hadapt hk hδ0 hδr i] with ω hbias
    have ha_mem := ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq
      I_seq k ω
    have hp_pw := playerSqDist_ogdLbStep_le hgame ha_mem ha' (hδ0 k hk le_rfl) (hδr k hk le_rfl)
      hγ_base w (hnoise.p_pos i) (γ_seq · k ω) (lam_seq · k ω) (I_seq · k ω)
      (hnoise.I_eq_zero_or_one i hk ω) (spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ · k ω)
      (spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ · k ω)
      (spsaGradEst_eq_partialGrad_add_noise_add_bias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω)
      hbias (hC (a_k ω) ha_mem)
    rw [ogdLbTrajectory_succ_of_pos A c r u γ_seq δ_seq a₁ lam_seq I_seq hk]
    simp only [d_k, err, n1, n2, dr, qterm, c_err, c_bias, c_var, a_k, ρ, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; linarith
  have hi_curr : Integrable d_k ℙ := integrable_playerSqDist_traj hgame hnoise hadapt
    (fun s hs h ↦ hδ0 s hs h.le) (fun s hs h ↦ hδr s hs h.le) i ha'
  have hγ_sub : Integrable (fun ω ↦ γ_seq i k ω - γ_base k * (p i) ^ (-w)) ℙ :=
    ((isChannelAdaptedStep_iff.mp hadapt) i k hk).2.2.sub (integrable_const _)
  have hi_err : Integrable err ℙ := integrable_mul_I hnoise hk i hγ_sub.abs
  have hi_n1 : Integrable n1 ℙ := (integrable_mul_inner_spsaNoise hgame hnoise hadapt hk hδ0 hδr
    i a' (integrable_mul_I hnoise hk i hγ_sub)).congr
    (.of_forall fun ω ↦ by dsimp [n1, a_k, ρ]; ring)
  have hi_n2 : Integrable n2 ℙ := (integrable_mul_inner_spsaNoise hgame hnoise hadapt hk hδ0 hδr
    i a' (integrable_I_seq hnoise i hk)).congr (.of_forall fun ω ↦ by dsimp [n2, a_k, ρ]; ring)
  have hi_dr := integrable_mul_I hnoise hk i
    (integrable_gamma_partialGrad hgame hnoise hadapt hδ0 hδr (γ_base k / (p i) ^ w) i a')
  have hi_q := integrable_mul_I hnoise hk i ((isChannelAdaptedStep_iff.mp hadapt) i k hk).2.1
  have hd_eq := condExp_of_stronglyMeasurable ((ogdLbFiltration a₁ lam_seq I_seq).le k)
    (show StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k] d_k from
      (stronglyMeasurable_traj_diff hgame hnoise hadapt hδ0 hδr i a').norm.pow 2 |>.const_mul
        (1 / 2 : ℝ)) hi_curr
  filter_upwards [condExp_mono (m := ogdLbFiltration a₁ lam_seq I_seq k)
    (integrable_playerSqDist_traj hgame hnoise hadapt (fun s hs h ↦ hδ0 s hs (Nat.lt_succ_iff.mp h))
      (fun s hs h ↦ hδr s hs (Nat.lt_succ_iff.mp h)) i ha')
    ((((((hi_curr.add (hi_err.smul c_err)).add hi_n1).add hi_dr).add
      (hi_n2.smul _)).add ((integrable_I_seq hnoise i hk).smul _)).add (hi_q.smul _)) hae_pw,
    condExp_add7_smul (ogdLbFiltration a₁ lam_seq I_seq k) c_err (γ_base k / (p i) ^ w) c_bias
      c_var hi_curr hi_err hi_n1 hi_dr hi_n2 (integrable_I_seq hnoise i hk) hi_q,
    condExp_stepError_mul_inner_spsaNoise_ae_eq_zero hgame hnoise hadapt hk hδ0 hδr γ_base w i a',
    condExp_inner_spsaNoise_mul_I_ae_eq_zero hgame hnoise hadapt hk hδ0 hδr i a',
    condExp_inner_partialGrad_mul_I_ae_eq hgame hnoise hadapt hk hδ0 hδr γ_base w i a',
    condExp_I_seq_ae_eq hnoise i hk] with ω hmo hadd hn1 hn2 hdr hI
  refine hmo.trans_eq ?_
  rw [hadd, hd_eq, show ℙ[n1 | _] ω = 0 from hn1, show ℙ[n2 | _] ω = 0 from hn2,
    show ℙ[I_seq i k | _] ω = p i from hI, show ℙ[dr | _] ω = _ from hdr]
  dsimp only [c_bias]
  rw [mul_assoc, mul_comm _ (p i), ← mul_assoc, mul_rpow_sub_one (hnoise.p_pos i) (γ_base k)]; ring

/-- Coordinatewise conditional drift inequality without the update indicator. -/
theorem condExp_playerSqDist_le
    (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    (i : Fin N) {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A)
    (C : Fin N → ℝ) (hC : ∀ a ∈ piLpStrategySet A, |⟪partialGrad u i a, a i - a' i⟫_ℝ| ≤ C i) :
    ℙ[fun ω ↦ playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' i |
        ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' i +
        (1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) *
          ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 | ogdLbFiltration a₁ lam_seq I_seq k] ω +
        (γ_base k / (p i) ^ (w - 1)) *
          ⟪partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
            ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ +
        (γ_base k / (p i) ^ (w - 1)) * (actionDiam A i * L i * pivotLipFactor A r * δ_seq k) +
        (C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k) *
          ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| |
            ogdLbFiltration a₁ lam_seq I_seq k] ω := by
  obtain ⟨a₀, ha₀⟩ := nonempty_piLpStrategySet hgame.nonempty
  have hc_err : 0 ≤ C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k := by
    have := (abs_nonneg _).trans (hC a₀ ha₀); have := actionDiam_nonneg A i
    have := hgame.lipschitz_nonneg i; have := pivotLipFactor_nonneg A r
    have := (hδ0 k hk le_rfl).le; positivity
  filter_upwards [condExp_playerSqDist_le_indicator hgame hnoise hadapt hk hδ0 hδr γ_base
    hγ_base w i ha' C hC, condExp_stepErr_mul_I_le hnoise hadapt hk γ_base w i,
    condExp_sq_mul_I_le hnoise hadapt hk i] with ω hmain he hq
  linarith [mul_le_mul_of_nonneg_left he hc_err, mul_le_mul_of_nonneg_left hq (show 0 ≤
    (1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) by positivity)]

/-- Specialization of `condExp_playerSqDist_le` for deterministic exact inverse-probability step
size `γ_seq i k ω = γ_base k * (p i) ^ (-w)`, eliminating the step-error term. -/
theorem condExp_playerSqDist_le_of_exact_step
    (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ) (i : Fin N)
    (hγ_exact : ∀ ω, γ_seq i k ω = γ_base k * (p i) ^ (-w))
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) :
    ℙ[fun ω ↦ playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' i |
        ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' i +
        (1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) *
          (γ_base k / (p i) ^ w) ^ 2 +
        (γ_base k / (p i) ^ (w - 1)) *
          ⟪partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
            ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i - a' i⟫_ℝ +
        (γ_base k / (p i) ^ (w - 1)) * (actionDiam A i * L i * pivotLipFactor A r * δ_seq k) := by
  filter_upwards [condExp_playerSqDist_le hgame hnoise hadapt hk hδ0 hδr γ_base hγ_base w i ha'
    (gradInnerBound A u) fun a ha ↦ hgame.abs_inner_partialGrad_le_gradInnerBound ha
      ((mem_piLpStrategySet_iff.mp ha') i)] with ω hω
  rw [condExp_stepErr_eq_zero_of_exact hnoise γ_base w i hγ_exact, condExp_sq_eq_const_of_exact
    hnoise γ_base w i hγ_exact] at hω; simpa only [Pi.zero_apply, mul_zero, add_zero] using hω

/-! ### 4. Summed Conditional Drift and Lemma 6 -/

omit hk in
private lemma condExp_weightedSqDist_eq_sum (w : ℝ) {a' : ProfileSpace d}
    (ha' : a' ∈ piLpStrategySet A) :
    ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' |
      ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] fun ω ↦
      ∑ i : Fin N, (p i) ^ (w - 1) * ℙ[fun ω' ↦ playerSqDist
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω') a' i |
        ogdLbFiltration a₁ lam_seq I_seq k] ω := by
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1)
  rw [show (fun ω ↦ weightedSqDist p w (traj ω) a') =
    ∑ i : Fin N, fun ω ↦ (p i) ^ (w - 1) * playerSqDist (traj ω) a' i from
    funext fun ω ↦ by simp only [weightedSqDist_apply, Finset.sum_apply]]
  filter_upwards [condExp_finsetSum (s := (Finset.univ : Finset (Fin N))) (fun i _ ↦
    (integrable_playerSqDist_traj hgame hnoise hadapt (fun s hs h ↦ hδ0 s hs (Nat.lt_succ_iff.mp h))
      (fun s hs h ↦ hδr s hs (Nat.lt_succ_iff.mp h)) i ha').const_mul ((p i) ^ (w - 1)))
    (ogdLbFiltration a₁ lam_seq I_seq k), ae_all_iff.mpr fun i ↦ condExp_smul ((p i) ^ (w - 1))
    (fun ω' ↦ playerSqDist (traj ω') a' i) (ogdLbFiltration a₁ lam_seq I_seq k)] with ω hsu hsm
  change (ℙ[∑ i : Fin N, _ | ogdLbFiltration a₁ lam_seq I_seq k]) ω = _ at hsu
  rw [hsu, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ hsm i

/-- Indicator-retained pre-monotone summed conditional drift inequality. -/
theorem condExp_weightedSqDist_le_pre_monotone_indicator
    (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) (C : Fin N → ℝ)
    (hC : ∀ i, ∀ a ∈ piLpStrategySet A, |⟪partialGrad u i a, a i - a' i⟫_ℝ| ≤ C i) :
    ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' |
      ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      weightedSqDist p w (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' +
        ∑ i : Fin N, (C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k) *
          (p i) ^ (w - 1) * ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| *
            I_seq i k ω' | ogdLbFiltration a₁ lam_seq I_seq k] ω +
        γ_base k * ⟪pseudoGrad u (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - a'⟫_ℝ +
        ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * γ_base k * δ_seq k +
        ∑ i : Fin N, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq k) ^ 2)) *
          ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 * I_seq i k ω' |
            ogdLbFiltration a₁ lam_seq I_seq k] ω := by
  filter_upwards [condExp_weightedSqDist_eq_sum hgame hnoise hadapt hδ0 hδr w ha',
    ae_all_iff.mpr fun i ↦ condExp_playerSqDist_le_indicator hgame hnoise hadapt hk hδ0 hδr
      γ_base hγ_base w i ha' C (hC i)] with ω hsum hcoord_ω; rw [hsum]
  refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord_ω i)
    (Real.rpow_pos_of_pos (hnoise.p_pos i) _).le).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← weightedSqDist_apply,
    sum_weighted_partialGrad_terms hnoise.p_pos (γ_base k) w,
    sum_weighted_bias_terms A r L hnoise.p_pos (γ_base k) (δ_seq k) w]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl)
    rfl) ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pre-monotone summed conditional drift inequality (without monotonicity hypothesis on the game,
directly usable for both strictly and strongly monotone games). -/
theorem condExp_weightedSqDist_le_pre_monotone
    (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) (C : Fin N → ℝ)
    (hC : ∀ i, ∀ a ∈ piLpStrategySet A, |⟪partialGrad u i a, a i - a' i⟫_ℝ| ≤ C i) :
    ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' |
      ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      weightedSqDist p w (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' +
        ∑ i : Fin N, (C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k) *
          (p i) ^ (w - 1) * ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| |
            ogdLbFiltration a₁ lam_seq I_seq k] ω +
        γ_base k * ⟪pseudoGrad u (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - a'⟫_ℝ +
        ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * γ_base k * δ_seq k +
        ∑ i : Fin N, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq k) ^ 2)) *
          ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 | ogdLbFiltration a₁ lam_seq I_seq k] ω := by
  filter_upwards [condExp_weightedSqDist_le_pre_monotone_indicator hgame hnoise hadapt hk hδ0 hδr
    γ_base hγ_base w ha' C hC, ae_all_iff.mpr fun i ↦ condExp_stepErr_mul_I_le hnoise hadapt hk
      γ_base w i, ae_all_iff.mpr fun i ↦ condExp_sq_mul_I_le hnoise hadapt hk i] with ω hmain he hq
  refine hmain.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl) ?_)
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (he i) ?_
    obtain ⟨a₀, ha₀⟩ := nonempty_piLpStrategySet hgame.nonempty
    have := (abs_nonneg _).trans (hC i a₀ ha₀); have := actionDiam_nonneg A i
    have := hgame.lipschitz_nonneg i; have := pivotLipFactor_nonneg A r
    have := (hδ0 k hk le_rfl).le; have := (Real.rpow_pos_of_pos (hnoise.p_pos i) (w - 1)).le
    positivity
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hq i) ?_
    have := (Real.rpow_pos_of_pos (hnoise.p_pos i) (w - 1)).le; positivity

/-- Specialization of `condExp_weightedSqDist_le_pre_monotone` for exact inverse-probability step
size `γ_seq i k ω = γ_base k * (p i) ^ (-w)`. -/
theorem condExp_weightedSqDist_le_pre_monotone_of_exact_step
    (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    (hγ_exact : ∀ i ω, γ_seq i k ω = γ_base k * (p i) ^ (-w))
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) :
    ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' |
      ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      weightedSqDist p w (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' +
        γ_base k * ⟪pseudoGrad u (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - a'⟫_ℝ +
        ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * γ_base k * δ_seq k +
        ∑ i : Fin N, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq k) ^ 2)) *
          (γ_base k / (p i) ^ w) ^ 2 := by
  filter_upwards [condExp_weightedSqDist_le_pre_monotone hgame hnoise hadapt hk hδ0 hδr γ_base
    hγ_base w ha' (gradInnerBound A u) fun i a ha ↦ hgame.abs_inner_partialGrad_le_gradInnerBound
      ha ((mem_piLpStrategySet_iff.mp ha') i)] with ω hω
  simp_rw [fun i ↦ condExp_stepErr_eq_zero_of_exact hnoise γ_base w i (hγ_exact i),
    fun i ↦ condExp_sq_eq_const_of_exact hnoise γ_base w i (hγ_exact i), Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero] at hω; exact hω

/-- Indicator-retained Lyapunov conditional drift inequality (Lemma 6) for strictly monotone
games. -/
theorem condExp_weightedSqDist_le_of_strictlyMonotone_indicator
    (hmono : IsStrictlyMonotoneGame A u) (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) (C : Fin N → ℝ)
    (hC : ∀ i, ∀ a ∈ piLpStrategySet A, |⟪partialGrad u i a, a i - a' i⟫_ℝ| ≤ C i) :
    ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' |
      ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      weightedSqDist p w (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' +
        γ_base k * ⟪pseudoGrad u a',
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - a'⟫_ℝ +
        ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * γ_base k * δ_seq k +
        ∑ i : Fin N, (C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k) *
          (p i) ^ (w - 1) * ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| *
            I_seq i k ω' | ogdLbFiltration a₁ lam_seq I_seq k] ω +
        ∑ i : Fin N, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq k) ^ 2)) *
          ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 * I_seq i k ω' |
            ogdLbFiltration a₁ lam_seq I_seq k] ω := by
  filter_upwards [condExp_weightedSqDist_le_pre_monotone_indicator hgame hnoise hadapt hk hδ0 hδr
    γ_base hγ_base w ha' C hC] with ω hω
  have hsm := hmono.inner_pseudoGrad_sub_le_zero (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq
    δ_seq hnoise.a₁_mem lam_seq I_seq k ω) ha'
  rw [inner_sub_left, sub_nonpos] at hsm; linarith [mul_le_mul_of_nonneg_left hsm hγ_base]

/-- Lyapunov conditional drift inequality (Lemma 6) for strictly monotone games. -/
theorem condExp_weightedSqDist_le_of_strictlyMonotone
    (hmono : IsStrictlyMonotoneGame A u) (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) (C : Fin N → ℝ)
    (hC : ∀ i, ∀ a ∈ piLpStrategySet A, |⟪partialGrad u i a, a i - a' i⟫_ℝ| ≤ C i) :
    ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' |
      ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      weightedSqDist p w (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' +
        γ_base k * ⟪pseudoGrad u a',
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - a'⟫_ℝ +
        ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * γ_base k * δ_seq k +
        ∑ i : Fin N, (C i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k) *
          (p i) ^ (w - 1) * ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| |
            ogdLbFiltration a₁ lam_seq I_seq k] ω +
        ∑ i : Fin N, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq k) ^ 2)) *
          ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 | ogdLbFiltration a₁ lam_seq I_seq k] ω := by
  filter_upwards [condExp_weightedSqDist_le_pre_monotone hgame hnoise hadapt hk hδ0 hδr γ_base
    hγ_base w ha' C hC] with ω hω
  have hsm := hmono.inner_pseudoGrad_sub_le_zero (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq
    δ_seq hnoise.a₁_mem lam_seq I_seq k ω) ha'
  rw [inner_sub_left, sub_nonpos] at hsm; linarith [mul_le_mul_of_nonneg_left hsm hγ_base]

/-- Canonical specialization of Lemma 6 (`condExp_weightedSqDist_le_of_strictlyMonotone`) with
explicit gradient inner-product bound `C = gradInnerBound A u`. -/
theorem condExp_weightedSqDist_le_of_strictlyMonotone_gradInnerBound
    (hmono : IsStrictlyMonotoneGame A u) (γ_base : ℕ → ℝ) (hγ_base : 0 ≤ γ_base k) (w : ℝ)
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) :
    ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' |
      ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦
      weightedSqDist p w (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' +
        γ_base k * ⟪pseudoGrad u a',
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - a'⟫_ℝ +
        ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * γ_base k * δ_seq k +
        ∑ i : Fin N,
          (gradInnerBound A u i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k) *
          (p i) ^ (w - 1) * ℙ[fun ω' ↦ |γ_seq i k ω' - γ_base k * (p i) ^ (-w)| |
            ogdLbFiltration a₁ lam_seq I_seq k] ω +
        ∑ i : Fin N, ((p i) ^ (w - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq k) ^ 2)) *
          ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 | ogdLbFiltration a₁ lam_seq I_seq k] ω :=
  condExp_weightedSqDist_le_of_strictlyMonotone hgame hnoise hadapt hk hδ0 hδr hmono γ_base
    hγ_base w ha' (gradInnerBound A u) fun _ _ ha ↦
      hgame.abs_inner_partialGrad_le_gradInnerBound ha ((mem_piLpStrategySet_iff.mp ha') _)

end WithStageHypotheses
end CoordinatewiseConditionalDrift

end Papers.arxiv_2205_06968
