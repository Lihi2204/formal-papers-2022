module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atharva Navsalkar, Ashish R. Hota,
   "Data-Driven Risk-sensitive Model Predictive Control for Safe Navigation in Multi-Robot
   Systems", arXiv:2209.07793 (v1), https://arxiv.org/abs/2209.07793v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import Papers.arxiv_2209_07793.PolyhedralObstacle

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Sion

/-!
# Distributionally Robust CVaR Collision Avoidance Reformulations and MPC Safety

Formalizes Section II-B (`sections/constraints.tex`) and the finite-horizon Model Predictive
Control safety guarantee (`sections/system_description.tex`) of Navsalkar and
Hota (`arXiv:2209.07793v1`):

1. **CVaR and 1-Wasserstein distributionally robust collision avoidance**: equivalence between
   `ProbabilityTheory.rvExpectedShortfall P (1 - α) (collisionLoss dMin A b zᵢ zⱼ) ≤ 0` and
   shifted Rockafellar–Uryasev feasibility `ChanceConstrained.IsDRCVaRFeasible`, plus minimax
   threshold sufficiency and Kantorovich weak-duality sufficiency.
2. **Step 1 & Step 2 conic and support dual reformulations**: affine upper bound on
   `collisionLoss` via obstacle dual multipliers, weak duality for arbitrary polyhedral support
   `{w | C *ᵥ WithLp.ofLp w ≤ h}`, and strong duality attainment on nonempty polyhedral support.
3. **Finite-dimensional DR-CVaR soundness theorems and MPC horizon safety**: soundness of
   `IsPolyhedralDRCVaRConstraint` and `IsDRCVaRCollisionConstraint` for 1-Wasserstein
   distributionally robust CVaR collision avoidance, multi-agent horizon safety
   `mpc_horizon_dr_cvar_safe`, and a concrete 3D box obstacle witness
   `exists_isDRCVaRCollisionConstraint_witness`.

## Main declarations

- `Papers.arxiv_2209_07793.cvarShiftObj_le_zero_iff_integral_le_zero`,
  `Papers.arxiv_2209_07793.isDRCVaRFeasible_collisionLoss_iff_expectedShortfall_le_zero`,
  `Papers.arxiv_2209_07793.isDRCVaRFeasible_collisionLoss_of_wasserstein_sup_slack`:
  CVaR reformulation and 1-Wasserstein Kantorovich weak-duality sufficiency.
- `Papers.arxiv_2209_07793.collisionLoss_le_affine_of_obstacleDual`,
  `Papers.arxiv_2209_07793.inner_support_weak_duality`,
  `Papers.arxiv_2209_07793.inner_support_strong_duality`: Step 1 and Step 2 dual bounds.
- `Papers.arxiv_2209_07793.IsPolyhedralDRCVaRConstraint`,
  `Papers.arxiv_2209_07793.isDRCVaRFeasible_polyhedral_of_isPolyhedralDRCVaRConstraint`:
  polyhedral-support finite-dimensional DR-CVaR condition and soundness theorem.
- `Papers.arxiv_2209_07793.IsDRCVaRCollisionConstraint`,
  `Papers.arxiv_2209_07793.isDRCVaRFeasible_univ_of_isDRCVaRCollisionConstraint`,
  `Papers.arxiv_2209_07793.mpc_horizon_dr_cvar_safe`,
  `Papers.arxiv_2209_07793.exists_isDRCVaRCollisionConstraint_witness`:
  final finite-dimensional DR-CVaR constraint, soundness theorem,
  multi-agent MPC horizon safety, and concrete 3D witness.

## Source correspondence

Corresponds to `sections/constraints.tex` and Eq. (2) (`sections/system_description.tex:8-16`)
of `arXiv:2209.07793v1`:
- Eq. (9) (`sections/constraints.tex:10-13`) and Eq. (10) (`sections/constraints.tex:19-21`):
  `cvarShiftObj_le_zero_iff_integral_le_zero`,
  `isDRCVaRFeasible_collisionLoss_iff_expectedShortfall_le_zero`.
- Eq. (12b) (`sections/constraints.tex:33`):
  `isDRCVaRFeasible_collisionLoss_of_wasserstein_sup_slack`.
- Eq. (15)–Eq. (17) (`sections/constraints.tex:58-84`): `collisionLoss_le_affine_of_obstacleDual`.
- Eq. (19)–Eq. (23) (`sections/constraints.tex:89-110`):
  `inner_support_weak_duality`, `inner_support_strong_duality`,
  `IsPolyhedralDRCVaRConstraint`, `isDRCVaRFeasible_polyhedral_of_isPolyhedralDRCVaRConstraint`.
- Eqs. (26a)–(26d) (`sections/constraints.tex:132-139`): `IsDRCVaRCollisionConstraint`,
  `isDRCVaRFeasible_univ_of_isDRCVaRCollisionConstraint`,
  `isPolyhedralDRCVaRConstraint_of_isDRCVaRCollisionConstraint`.
- Eq. (2) (`sections/system_description.tex:8-16`; `sections/constraints.tex:140`):
  `mpc_horizon_dr_cvar_safe`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07793

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. CVaR equivalence and 1-Wasserstein Kantorovich weak-duality sufficiency -/

section WassersteinCVaRSoundness

/-- Scaling equivalence between `ChanceConstrained.cvarShiftObj P X α t ≤ 0` and
`∫ w, max (X w + t) 0 ∂P - t * α ≤ 0` for `0 < α`. -/
theorem cvarShiftObj_le_zero_iff_integral_le_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ChanceConstrained.cvarShiftObj P X α t ≤ 0 ↔
      (∫ w, max (X w + t) 0 ∂P) - t * α ≤ 0 := by
  rw [ChanceConstrained.cvarShiftObj_apply]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hα.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul, mul_zero] at hmul
    simpa [mul_comm α t] using hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hα.le)
    rw [mul_sub, mul_comm α⁻¹ (t * α), mul_assoc, mul_inv_cancel₀ hα.ne', mul_one,
      mul_zero] at hmul
    exact hmul

/-- Characterization of distributionally robust CVaR collision-avoidance feasibility over an
empirical 1-Wasserstein ball in terms of `ProbabilityTheory.rvExpectedShortfall`. -/
theorem isDRCVaRFeasible_collisionLoss_iff_expectedShortfall_le_zero {m N_s : ℕ}
    (hN : 0 < N_s) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (θ dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ChanceConstrained.IsDRCVaRFeasible
        (ChanceConstrained.empiricalWassersteinBall 1 Ω wHat θ)
        (collisionLoss dMin A b zᵢ zⱼ) α ↔
      ∀ P ∈ ChanceConstrained.empiricalWassersteinBall 1 Ω wHat θ,
        ProbabilityTheory.rvExpectedShortfall P (1 - α) (collisionLoss dMin A b zᵢ zⱼ) ≤ 0 := by
  let D := ChanceConstrained.empiricalWassersteinBall 1 Ω wHat θ
  have hprob : ∀ P ∈ D, IsProbabilityMeasure P := fun _ hP ↦ hP.1
  have hint : ∀ P ∈ D, Integrable (collisionLoss dMin A b zᵢ zⱼ) P := fun P hP ↦
    ChanceConstrained.integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP
      (lipschitzWith_collisionLoss dMin A b zᵢ zⱼ)
  rw [ChanceConstrained.isDRCVaRFeasible_iff]
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · have := hprob P hP
    exact ((ChanceConstrained.isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hα).mp
      (h P hP)).2
  · have := hprob P hP
    exact (ChanceConstrained.isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hα).mpr
      ⟨hint P hP, h P hP⟩

/-- Minimax threshold sufficiency: if a uniform threshold `t : ℝ`
satisfies `∫ w, max (collisionLoss dMin A b zᵢ zⱼ w + t) 0 ∂P - t * α ≤ 0` for all `P` in the
empirical 1-Wasserstein ball (`0 < N_s`, `0 < α`), then `ChanceConstrained.IsDRCVaRFeasible`
holds. -/
theorem isDRCVaRFeasible_collisionLoss_of_exists_uniform_threshold {m N_s : ℕ}
    (hN : 0 < N_s) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (θ dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : 0 < α)
    (hex : ∃ t : ℝ, ∀ P ∈ ChanceConstrained.empiricalWassersteinBall 1 Ω wHat θ,
      (∫ w, max (collisionLoss dMin A b zᵢ zⱼ w + t) 0 ∂P) - t * α ≤ 0) :
    ChanceConstrained.IsDRCVaRFeasible
      (ChanceConstrained.empiricalWassersteinBall 1 Ω wHat θ)
      (collisionLoss dMin A b zᵢ zⱼ) α := by
  obtain ⟨t, ht⟩ := hex
  intro P hP
  refine ⟨ChanceConstrained.integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP
    (lipschitzWith_collisionLoss dMin A b zᵢ zⱼ), t, ?_⟩
  exact (cvarShiftObj_le_zero_iff_integral_le_zero P _ hα t).mpr (ht P hP)

private noncomputable def empiricalMoreauEnvelope {N_s : ℕ} [NeZero N_s]
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (s : Fin N_s → ℝ) (lamTheta : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Finset.univ : Finset (Fin N_s)).inf' Finset.univ_nonempty
    fun n : Fin N_s ↦ s n + lamTheta * dist w (wHat n)

private lemma lipschitzWith_empiricalMoreauEnvelope {N_s : ℕ} [NeZero N_s]
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (s : Fin N_s → ℝ) {lamTheta : ℝ}
    (hlamTheta : 0 ≤ lamTheta) :
    LipschitzWith lamTheta.toNNReal (empiricalMoreauEnvelope wHat s lamTheta) := by
  refine LipschitzWith.of_le_add_mul lamTheta.toNNReal fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal lamTheta hlamTheta, ← sub_le_iff_le_add]
  dsimp only [empiricalMoreauEnvelope]
  refine Finset.le_inf' (s := (Finset.univ : Finset (Fin N_s))) Finset.univ_nonempty
    (fun k : Fin N_s ↦ s k + lamTheta * dist w₂ (wHat k)) fun n _ ↦ ?_
  have hle : (Finset.univ : Finset (Fin N_s)).inf' Finset.univ_nonempty
      (fun k : Fin N_s ↦ s k + lamTheta * dist w₁ (wHat k)) ≤ s n + lamTheta * dist w₁ (wHat n) :=
    Finset.inf'_le _ (Finset.mem_univ n)
  have htri : dist w₁ (wHat n) ≤ dist w₁ w₂ + dist w₂ (wHat n) := dist_triangle w₁ w₂ (wHat n)
  nlinarith

private lemma empiricalMoreauEnvelope_le_sample {N_s : ℕ} [NeZero N_s]
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (s : Fin N_s → ℝ) (lamTheta : ℝ) (n : Fin N_s) :
    empiricalMoreauEnvelope wHat s lamTheta (wHat n) ≤ s n := by
  dsimp only [empiricalMoreauEnvelope]
  exact (Finset.inf'_le _ (Finset.mem_univ n)).trans_eq (by simp)

/-- **1-Wasserstein Kantorovich weak-duality sufficiency**:
given `0 < N_s`, `0 ≤ θ`, `0 < α`, `0 ≤ lamTheta`, `0 ≤ s`, if
`lamTheta * θ - t * α + N_s⁻¹ * ∑ n, s n ≤ 0` and for every `n : Fin N_s` and `w ∈ Ω`,
`collisionLoss dMin A b zᵢ zⱼ w + t - lamTheta * dist w (wHat n) ≤ s n`, then
`ChanceConstrained.IsDRCVaRFeasible` holds over `empiricalWassersteinBall 1 Ω wHat θ`. -/
theorem isDRCVaRFeasible_collisionLoss_of_wasserstein_sup_slack {m N_s : ℕ}
    (hN : 0 < N_s) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) {θ : ℝ} (hθ : 0 ≤ θ) (dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : 0 < α)
    {lamTheta t : ℝ} (hlamTheta : 0 ≤ lamTheta) {s : Fin N_s → ℝ} (hs0 : ∀ n, 0 ≤ s n)
    (hbudget : lamTheta * θ - t * α + (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, s n ≤ 0)
    (hsup : ∀ n : Fin N_s, ∀ w ∈ Ω,
      collisionLoss dMin A b zᵢ zⱼ w + t - lamTheta * dist w (wHat n) ≤ s n) :
    ChanceConstrained.IsDRCVaRFeasible
      (ChanceConstrained.empiricalWassersteinBall 1 Ω wHat θ)
      (collisionLoss dMin A b zᵢ zⱼ) α := by
  have : NeZero N_s := ⟨hN.ne'⟩
  have hN_pos : (0 : ℝ) < N_s := Nat.cast_pos.mpr hN
  refine isDRCVaRFeasible_collisionLoss_of_exists_uniform_threshold hN Ω wHat θ dMin A b zᵢ zⱼ hα
    ⟨t, fun P hP ↦ ?_⟩
  have : IsProbabilityMeasure P := hP.1
  let Q : EuclideanSpace ℝ (Fin 3) → ℝ := collisionLoss dMin A b zᵢ zⱼ
  have hQ_lip := lipschitzWith_collisionLoss dMin A b zᵢ zⱼ
  let ℓ : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ max (Q w + t) 0
  have hℓ_lip : LipschitzWith 1 ℓ := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ℓ]
    have hq := hQ_lip.dist_le_mul w₁ w₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hq
    calc |max (Q w₁ + t) 0 - max (Q w₂ + t) 0|
        ≤ |(Q w₁ + t) - (Q w₂ + t)| := abs_max_sub_max_le_abs _ _ 0
      _ = |Q w₁ - Q w₂| := by ring_nf
      _ ≤ dist w₁ w₂ := hq
  have hℓ_int : Integrable ℓ P :=
    ChanceConstrained.integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hℓ_lip
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ := empiricalMoreauEnvelope wHat s lamTheta
  have hΦ_lip := lipschitzWith_empiricalMoreauEnvelope wHat s hlamTheta
  have hΦ_int : Integrable Φ P :=
    ChanceConstrained.integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hΦ_lip
  have hae : ∀ᵐ w ∂P, w ∈ Ω := mem_ae_iff.mpr hP.2.1
  have hℓ_le_Φ : ∀ w ∈ Ω, ℓ w ≤ Φ w := fun w hw ↦ by
    dsimp only [Φ, empiricalMoreauEnvelope]
    refine Finset.le_inf' Finset.univ_nonempty _ fun n _ ↦ ?_
    refine max_le ?_ ?_
    · linarith [hsup n w hw]
    · exact add_nonneg (hs0 n) (mul_nonneg hlamTheta dist_nonneg)
  have hint_mono : ∫ w, ℓ w ∂P ≤ ∫ w, Φ w ∂P :=
    integral_mono_ae hℓ_int hΦ_int (hae.mono hℓ_le_Φ)
  have hKR := ChanceConstrained.integral_sub_empirical_le_mul_of_lipschitzWith hN hθ hP hΦ_lip
  rw [Real.coe_toNNReal lamTheta hlamTheta] at hKR
  have hemp :
      ∫ w, Φ w ∂(TauCeti.Probability.empiricalFiniteMeasure wHat :
        Measure (EuclideanSpace ℝ (Fin 3))) =
        (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, Φ (wHat n) := by
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure hΦ_lip.continuous.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
  have hsum_le : (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, Φ (wHat n) ≤ (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, s n :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ empiricalMoreauEnvelope_le_sample wHat s lamTheta n)
      (inv_nonneg.mpr hN_pos.le)
  linarith

end WassersteinCVaRSoundness

/-! ### 2. Step 1 & Step 2 conic and support dual reformulations -/

section StepOneAndTwoDuality

/-- **Step 1 affine upper bound on `collisionLoss`**: when `polyhedralObstacle A b` is nonempty,
every dual feasible
`lam` (`IsObstacleDualFeasible A lam`) yields the affine upper bound
`collisionLoss dMin A b zᵢ zⱼ w ≤
  (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w + (dMin - (A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam)`
for all `w : EuclideanSpace ℝ (Fin 3)`. -/
theorem collisionLoss_le_affine_of_obstacleDual {m : ℕ}
    {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    (hne : (polyhedralObstacle A b).Nonempty) (dMin : ℝ)
    (zᵢ zⱼ w : EuclideanSpace ℝ (Fin 3)) {lam : Fin m → ℝ}
    (hlam : IsObstacleDualFeasible A lam) :
    collisionLoss dMin A b zᵢ zⱼ w ≤
      (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w +
        (dMin - (A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam) := by
  have hweak := obstacleDualObj_le_infDist (zᵢ := zᵢ - zⱼ - w) hne hlam
  rw [collisionLoss_apply, infDist_shiftedObstacle_eq]
  have hAw : (A *ᵥ WithLp.ofLp w) ⬝ᵥ lam = (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm (Aᵀ *ᵥ lam)]
  have hobj_expand :
      obstacleDualObj A b (zᵢ - zⱼ - w) lam =
        (A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam -
          (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w := by
    rw [obstacleDualObj_apply, WithLp.ofLp_sub, WithLp.ofLp_sub, sub_sub, Matrix.mulVec_sub,
      Matrix.mulVec_add, sub_dotProduct, sub_dotProduct, add_dotProduct, Matrix.mulVec_sub,
      sub_dotProduct, sub_dotProduct, hAw]
    ring
  rw [hobj_expand] at hweak
  linarith

/-- **Step 2 weak duality over a polyhedral error support**: for any `w ∈ polyhedralObstacle C
h` (`C *ᵥ WithLp.ofLp w ≤ h`) and any
multipliers `0 ≤ eta` with `‖WithLp.toLp 2 (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta)‖ ≤ lamTheta`,
`(Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w - lamTheta * dist w wHat_n ≤
  (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ WithLp.ofLp wHat_n + eta ⬝ᵥ h`. -/
theorem inner_support_weak_duality {m q : ℕ}
    (A : Matrix (Fin m) (Fin 3) ℝ) (C : Matrix (Fin q) (Fin 3) ℝ) (h : Fin q → ℝ)
    (lam : Fin m → ℝ) (eta : Fin q → ℝ) (lamTheta : ℝ)
    (w wHat_n : EuclideanSpace ℝ (Fin 3))
    (hw : w ∈ polyhedralObstacle C h) (heta0 : 0 ≤ eta)
    (hdual_norm : ‖WithLp.toLp 2 (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta)‖ ≤ lamTheta) :
    (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w - lamTheta * dist w wHat_n ≤
      (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ WithLp.ofLp wHat_n + eta ⬝ᵥ h := by
  rw [mem_polyhedralObstacle_iff] at hw
  have hcs := ChanceConstrained.abs_dotProduct_le_piLp_norm_mul (2 : ℝ≥0∞) (2 : ℝ≥0∞)
    (WithLp.ofLp (w - wHat_n)) (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta)
  have hnorm_diff : ‖WithLp.toLp (2 : ℝ≥0∞) (WithLp.ofLp (w - wHat_n))‖ = dist w wHat_n := by
    simp [dist_eq_norm]
  rw [hnorm_diff] at hcs
  have hdiff_bound :
      (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ (WithLp.ofLp w - WithLp.ofLp wHat_n) ≤
        lamTheta * dist w wHat_n := by
    calc (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ (WithLp.ofLp w - WithLp.ofLp wHat_n)
        = (WithLp.ofLp (w - wHat_n)) ⬝ᵥ (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) := by
          rw [WithLp.ofLp_sub, dotProduct_comm]
      _ ≤ |(WithLp.ofLp (w - wHat_n)) ⬝ᵥ (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta)| := le_abs_self _
      _ ≤ dist w wHat_n * ‖WithLp.toLp 2 (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta)‖ := hcs
      _ ≤ dist w wHat_n * lamTheta := mul_le_mul_of_nonneg_left hdual_norm dist_nonneg
      _ = lamTheta * dist w wHat_n := mul_comm _ _
  have hCw_le : (Cᵀ *ᵥ eta) ⬝ᵥ WithLp.ofLp w ≤ eta ⬝ᵥ h := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm eta]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hw j) (heta0 j)
  have hdecomp :
      (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w =
        (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ (WithLp.ofLp w - WithLp.ofLp wHat_n) +
          (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ WithLp.ofLp wHat_n +
          (Cᵀ *ᵥ eta) ⬝ᵥ WithLp.ofLp w := by
    simp only [sub_dotProduct, dotProduct_sub]
    ring
  linarith

/-- **Step 2 strong duality over a nonempty polyhedral error support**: when
`polyhedralObstacle C h` is nonempty and `0 ≤ lamTheta`,
`(∀ w ∈ polyhedralObstacle C h,
  (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w - lamTheta * dist w wHat_n ≤ γ)`
is equivalent to the existence of `eta ≥ 0` with
`‖WithLp.toLp 2 (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta)‖ ≤ lamTheta` and
`(Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ WithLp.ofLp wHat_n + eta ⬝ᵥ h ≤ γ`. -/
theorem inner_support_strong_duality {m q : ℕ}
    (A : Matrix (Fin m) (Fin 3) ℝ) (C : Matrix (Fin q) (Fin 3) ℝ) (h : Fin q → ℝ)
    (hne : (polyhedralObstacle C h).Nonempty)
    (lam : Fin m → ℝ) {lamTheta : ℝ} (hlamTheta : 0 ≤ lamTheta)
    (wHat_n : EuclideanSpace ℝ (Fin 3)) (γ : ℝ) :
    (∀ w ∈ polyhedralObstacle C h,
      (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp w - lamTheta * dist w wHat_n ≤ γ) ↔
      ∃ eta : Fin q → ℝ,
        0 ≤ eta ∧
          ‖WithLp.toLp 2 (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta)‖ ≤ lamTheta ∧
          (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta) ⬝ᵥ WithLp.ofLp wHat_n + eta ⬝ᵥ h ≤ γ := by
  constructor
  · intro hforall
    let S : Set (EuclideanSpace ℝ (Fin 3)) := polyhedralObstacle C h
    let Z : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 lamTheta
    have hZ_ne : Z.Nonempty := ⟨0, Metric.mem_closedBall_self hlamTheta⟩
    have hZ_conv : Convex ℝ Z := convex_closedBall 0 lamTheta
    have hZ_comp : IsCompact Z := isCompact_closedBall 0 lamTheta
    let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun z ζ ↦
      (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp ζ -
        (WithLp.ofLp z) ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp wHat_n)
    let K : S → Set (EuclideanSpace ℝ (Fin 3)) := fun ζ ↦ {z | φ z ζ.1 ≤ γ}
    have hK_closed : ∀ ζ : S, IsClosed (K ζ) := fun ζ ↦ by
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z ζ.1) := by
        have hof : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :=
          PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)
        simp only [φ, dotProduct]
        fun_prop
      exact isClosed_le hcont continuous_const
    have hZ_inter_ne : (Z ∩ ⋂ ζ : S, K ζ).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_empty
      obtain ⟨F, hF_empty⟩ := hZ_comp.elim_finite_subfamily_closed K hK_closed h_empty
      have hF_ne : F.Nonempty := by
        by_contra hF0
        rw [Finset.not_nonempty_iff_eq_empty] at hF0
        obtain ⟨z₀, hz₀⟩ := hZ_ne
        exact Set.disjoint_left.mp hF_empty hz₀ (by simp [hF0])
      let F' : Finset (EuclideanSpace ℝ (Fin 3)) := F.image Subtype.val
      have hF'_ne : F'.Nonempty := hF_ne.image _
      have hF'_sub : (F' : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S := by
        intro x hx
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, F'] at hx
        obtain ⟨ζ, _, rfl⟩ := hx
        exact ζ.2
      let S_F : Set (EuclideanSpace ℝ (Fin 3)) :=
        convexHull ℝ (F' : Set (EuclideanSpace ℝ (Fin 3)))
      have hSF_ne : S_F.Nonempty := (Finset.coe_nonempty.mpr hF'_ne).convexHull
      have hSF_conv : Convex ℝ S_F := convex_convexHull ℝ _
      have hSF_comp : IsCompact S_F := F'.finite_toSet.isCompact_convexHull ℝ
      have hSF_sub : S_F ⊆ S := convexHull_min hF'_sub (convex_polyhedralObstacle C h)
      have hof : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :=
        PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)
      have hfy : ∀ ζ ∈ S_F, LowerSemicontinuousOn (fun z ↦ φ z ζ) Z := fun ζ _ ↦ by
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ z ζ) := by
          simp only [φ, dotProduct]
          fun_prop
        exact hcont.lowerSemicontinuous.lowerSemicontinuousOn _
      have hfy' : ∀ ζ ∈ S_F, QuasiconvexOn ℝ Z (fun z ↦ φ z ζ) := fun ζ _ ↦ by
        refine ConvexOn.quasiconvexOn ⟨hZ_conv, fun z₁ _ z₂ _ α₁ α₂ _ _ hα₁₂ ↦ le_of_eq ?_⟩
        dsimp only [φ]
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
          smul_dotProduct, smul_eq_mul, smul_eq_mul]
        calc (Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp ζ -
              (α₁ * (WithLp.ofLp z₁ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp wHat_n)) +
                α₂ * (WithLp.ofLp z₂ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp wHat_n)))
            = (α₁ + α₂) * ((Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp ζ) -
              (α₁ * (WithLp.ofLp z₁ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp wHat_n)) +
                α₂ * (WithLp.ofLp z₂ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp wHat_n))) := by
                rw [hα₁₂, one_mul]
          _ = α₁ * ((Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp ζ -
                  WithLp.ofLp z₁ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp wHat_n)) +
                α₂ * ((Aᵀ *ᵥ lam) ⬝ᵥ WithLp.ofLp ζ -
                  WithLp.ofLp z₂ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp wHat_n)) := by ring
      have hfx : ∀ z ∈ Z, UpperSemicontinuousOn (fun ζ ↦ φ z ζ) S_F := fun z _ ↦ by
        have hcont : Continuous (fun ζ : EuclideanSpace ℝ (Fin 3) ↦ φ z ζ) := by
          simp only [φ, dotProduct]
          fun_prop
        exact hcont.upperSemicontinuous.upperSemicontinuousOn _
      have hfx' : ∀ z ∈ Z, QuasiconcaveOn ℝ S_F (fun ζ ↦ φ z ζ) := fun z _ ↦ by
        refine ConcaveOn.quasiconcaveOn
          ⟨hSF_conv, fun ζ₁ _ ζ₂ _ α₁ α₂ _ _ hα₁₂ ↦ (?_ : φ z _ = _).symm.le⟩
        simp only [φ, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        have hsub : α₁ • WithLp.ofLp ζ₁ + α₂ • WithLp.ofLp ζ₂ - WithLp.ofLp wHat_n =
            α₁ • (WithLp.ofLp ζ₁ - WithLp.ofLp wHat_n) +
              α₂ • (WithLp.ofLp ζ₂ - WithLp.ofLp wHat_n) := by
          ext j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc α₁ * ζ₁ j + α₂ * ζ₂ j - wHat_n j
              = α₁ * ζ₁ j + α₂ * ζ₂ j - (α₁ + α₂) * wHat_n j := by rw [hα₁₂, one_mul]
            _ = α₁ * (ζ₁ j - wHat_n j) + α₂ * (ζ₂ j - wHat_n j) := by ring
        rw [hsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      obtain ⟨zStar, hzStarZ, ζStar, hζStarSF, hsaddle⟩ :=
        Sion.exists_isSaddlePointOn' hZ_ne hZ_comp hfy hfy' hSF_conv hSF_comp hfx hfx' hZ_conv
          hSF_ne
      let dVec : EuclideanSpace ℝ (Fin 3) := ζStar - wHat_n
      let zmax : EuclideanSpace ℝ (Fin 3) :=
        if ζStar = wHat_n then 0 else (lamTheta / ‖dVec‖) • dVec
      have hzmaxZ : zmax ∈ Z := by
        by_cases h0 : ζStar = wHat_n
        · simp [zmax, h0, Z, Metric.mem_closedBall_self hlamTheta]
        · have hd_ne : ‖dVec‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h0)
          have hd_pos : 0 < ‖dVec‖ := lt_of_le_of_ne (norm_nonneg dVec) hd_ne.symm
          simp only [zmax, h0, ↓reduceIte, Z, Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg hlamTheta hd_pos.le)]
          rw [div_mul_cancel₀ _ hd_ne]
      have hzmax_dot :
          (WithLp.ofLp zmax) ⬝ᵥ (WithLp.ofLp ζStar - WithLp.ofLp wHat_n) =
            lamTheta * dist ζStar wHat_n := by
        have hdot_inner : ∀ u v : EuclideanSpace ℝ (Fin 3),
            WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = inner ℝ u v := fun u v ↦ by
          rw [PiLp.inner_apply]
          unfold dotProduct
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_comm]
        by_cases h0 : ζStar = wHat_n
        · simp [zmax, h0, dist_self]
        · have hd_ne : ‖dVec‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h0)
          have hsub_lp : WithLp.ofLp ζStar - WithLp.ofLp wHat_n = WithLp.ofLp dVec := by
            simp [dVec, WithLp.ofLp_sub]
          rw [hsub_lp, hdot_inner]
          simp only [zmax, h0, ↓reduceIte, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, dist_eq_norm]
          change (lamTheta / ‖dVec‖) * ‖dVec‖ ^ 2 = lamTheta * ‖dVec‖
          field_simp [hd_ne]
      have hval_le_γ : φ zStar ζStar ≤ γ := by
        have h1 : φ zmax ζStar ≤ γ := by
          dsimp only [φ]
          rw [hzmax_dot]
          exact hforall ζStar (hSF_sub hζStarSF)
        exact (hsaddle zmax hzmaxZ ζStar hζStarSF).trans h1
      have hzStar_in : zStar ∈ ⋂ ζ ∈ F, K ζ := by
        refine Set.mem_iInter₂.mpr fun ζ hζ ↦ ?_
        have hζ_mem : ζ.1 ∈ (F' : Set (EuclideanSpace ℝ (Fin 3))) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hζ)
        have hζ_SF : ζ.1 ∈ S_F := by
          dsimp only [S_F]
          exact subset_convexHull ℝ _ hζ_mem
        exact (hsaddle zStar hzStarZ ζ.1 hζ_SF).trans hval_le_γ
      exact Set.disjoint_left.mp hF_empty hzStarZ hzStar_in
    obtain ⟨zStar, hzStarZ, hzStar_K⟩ := hZ_inter_ne
    have h_poly_ne : (Matrix.matrixPolyhedron C h).Nonempty :=
      polyhedralObstacle_nonempty_iff.mp hne
    have h_poly_le : ∀ w ∈ Matrix.matrixPolyhedron C h,
        (Aᵀ *ᵥ lam - WithLp.ofLp zStar) ⬝ᵥ w ≤
          γ - (WithLp.ofLp zStar) ⬝ᵥ WithLp.ofLp wHat_n := by
      intro w hw
      have hwS : WithLp.toLp (2 : ℝ≥0∞) w ∈ S := hw
      have hK := Set.mem_iInter.mp hzStar_K ⟨WithLp.toLp 2 w, hwS⟩
      change (Aᵀ *ᵥ lam) ⬝ᵥ w - (WithLp.ofLp zStar) ⬝ᵥ (w - WithLp.ofLp wHat_n) ≤ γ at hK
      simp only [sub_dotProduct, dotProduct_sub] at hK ⊢
      linarith
    obtain ⟨eta, heta0, hCeta, hetah⟩ :=
      (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff h_poly_ne _ _).mp h_poly_le
    have hz_eq : Aᵀ *ᵥ lam - Cᵀ *ᵥ eta = WithLp.ofLp zStar := by
      rw [hCeta]
      ext j
      simp
    refine ⟨eta, heta0, ?_, ?_⟩
    · rw [hz_eq]
      rw [Metric.mem_closedBall, dist_zero_right] at hzStarZ
      simpa using hzStarZ
    · rw [hz_eq]
      linarith
  · rintro ⟨eta, heta0, hnorm, hobj⟩ w hw
    exact (inner_support_weak_duality A C h lam eta lamTheta w wHat_n hw heta0 hnorm).trans hobj

end StepOneAndTwoDuality

/-! ### 3. Finite-dimensional DR-CVaR constraints, soundness theorems, and MPC safety -/

section FiniteDimensionalDRCVaR

/-- Finite-dimensional second-order cone reformulation of the distributionally robust CVaR
collision-avoidance constraint under polyhedral error support `polyhedralObstacle C h`
(Eq. (12a) at `sections/constraints.tex:32` and Eqs. (24a)–(24c) at
`sections/constraints.tex:114-119`). -/
def IsPolyhedralDRCVaRConstraint {m q N_s : ℕ} (dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin q) (Fin 3) ℝ) (h : Fin q → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (θ α : ℝ) : Prop :=
  ∃ (lam : Fin m → ℝ) (lamTheta t : ℝ) (s : Fin N_s → ℝ) (eta : Fin N_s → Fin q → ℝ),
    IsObstacleDualFeasible A lam ∧
    0 ≤ lamTheta ∧
    (∀ n : Fin N_s, 0 ≤ s n) ∧
    (∀ n : Fin N_s, 0 ≤ eta n) ∧
    (∀ n : Fin N_s, ‖WithLp.toLp 2 (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta n)‖ ≤ lamTheta) ∧
    (∀ n : Fin N_s,
      dMin + t -
        ((A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam -
          ((Aᵀ *ᵥ lam - Cᵀ *ᵥ eta n) ⬝ᵥ WithLp.ofLp (wHat n) + eta n ⬝ᵥ h)) ≤ s n) ∧
    lamTheta * θ - t * α + (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, s n ≤ 0

/-- Definitional unfolding of `IsPolyhedralDRCVaRConstraint`. -/
theorem isPolyhedralDRCVaRConstraint_def {m q N_s : ℕ} (dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin q) (Fin 3) ℝ) (h : Fin q → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (θ α : ℝ) :
    IsPolyhedralDRCVaRConstraint dMin A b C h zᵢ zⱼ wHat θ α ↔
      ∃ (lam : Fin m → ℝ) (lamTheta t : ℝ) (s : Fin N_s → ℝ) (eta : Fin N_s → Fin q → ℝ),
        IsObstacleDualFeasible A lam ∧
        0 ≤ lamTheta ∧
        (∀ n : Fin N_s, 0 ≤ s n) ∧
        (∀ n : Fin N_s, 0 ≤ eta n) ∧
        (∀ n : Fin N_s, ‖WithLp.toLp 2 (Aᵀ *ᵥ lam - Cᵀ *ᵥ eta n)‖ ≤ lamTheta) ∧
        (∀ n : Fin N_s,
          dMin + t -
            ((A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam -
              ((Aᵀ *ᵥ lam - Cᵀ *ᵥ eta n) ⬝ᵥ WithLp.ofLp (wHat n) + eta n ⬝ᵥ h)) ≤ s n) ∧
        lamTheta * θ - t * α + (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, s n ≤ 0 :=
  Iff.rfl

/-- **Soundness of the polyhedral-support finite-dimensional DR-CVaR reformulation**:
when `polyhedralObstacle A b` is nonempty, `0 < N_s`, `0 ≤ θ`, and `0 < α`, feasibility of
`IsPolyhedralDRCVaRConstraint` implies `ChanceConstrained.IsDRCVaRFeasible` over the empirical
1-Wasserstein ball supported on `polyhedralObstacle C h`. -/
theorem isDRCVaRFeasible_polyhedral_of_isPolyhedralDRCVaRConstraint {m q N_s : ℕ}
    (hN : 0 < N_s) {θ : ℝ} (hθ : 0 ≤ θ) (dMin : ℝ)
    {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    (hne : (polyhedralObstacle A b).Nonempty)
    (C : Matrix (Fin q) (Fin 3) ℝ) (h : Fin q → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : 0 < α)
    (hcons : IsPolyhedralDRCVaRConstraint dMin A b C h zᵢ zⱼ wHat θ α) :
    ChanceConstrained.IsDRCVaRFeasible
      (ChanceConstrained.empiricalWassersteinBall 1 (polyhedralObstacle C h) wHat θ)
      (collisionLoss dMin A b zᵢ zⱼ) α := by
  obtain ⟨lam, lamTheta, t, s, eta, hlam_feas, hlamTheta, hs0, heta0, heta_norm,
    hsample_ineq, hbudget⟩ := hcons
  refine isDRCVaRFeasible_collisionLoss_of_wasserstein_sup_slack hN (polyhedralObstacle C h)
    wHat hθ dMin A b zᵢ zⱼ hα hlamTheta hs0 hbudget fun n w hw ↦ ?_
  have hloss_le := collisionLoss_le_affine_of_obstacleDual hne dMin zᵢ zⱼ w hlam_feas
  have hsupp_le := inner_support_weak_duality A C h lam (eta n) lamTheta w (wHat n) hw
    (heta0 n) (heta_norm n)
  linarith [hsample_ineq n]

/-- **Final finite-dimensional DR-CVaR collision-avoidance constraint** (Eqs. (26a)–(26d),
`sections/constraints.tex:132-139`) for unconstrained prediction-error support `Ω = Set.univ`:
- `0 ≤ lam` and `‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ min 1 lamTheta`;
- `0 ≤ lamTheta` and `∀ n, 0 ≤ s n`;
- `∀ n, dMin + t - s n ≤ (A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam -
    lam ⬝ᵥ (A *ᵥ WithLp.ofLp (wHat n))`;
- `lamTheta * θ - t * α + N_s⁻¹ * ∑ n, s n ≤ 0`. -/
def IsDRCVaRCollisionConstraint {m N_s : ℕ} (dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (θ α : ℝ) : Prop :=
  ∃ (lam : Fin m → ℝ) (lamTheta t : ℝ) (s : Fin N_s → ℝ),
    0 ≤ lam ∧
    ‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ min 1 lamTheta ∧
    0 ≤ lamTheta ∧
    (∀ n : Fin N_s, 0 ≤ s n) ∧
    (∀ n : Fin N_s,
      dMin + t - s n ≤
        (A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam -
          lam ⬝ᵥ (A *ᵥ WithLp.ofLp (wHat n))) ∧
    lamTheta * θ - t * α + (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, s n ≤ 0

/-- Definitional unfolding of `IsDRCVaRCollisionConstraint`. -/
theorem isDRCVaRCollisionConstraint_def {m N_s : ℕ} (dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (θ α : ℝ) :
    IsDRCVaRCollisionConstraint dMin A b zᵢ zⱼ wHat θ α ↔
      ∃ (lam : Fin m → ℝ) (lamTheta t : ℝ) (s : Fin N_s → ℝ),
        0 ≤ lam ∧
        ‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ min 1 lamTheta ∧
        0 ≤ lamTheta ∧
        (∀ n : Fin N_s, 0 ≤ s n) ∧
        (∀ n : Fin N_s,
          dMin + t - s n ≤
            (A *ᵥ (WithLp.ofLp zᵢ - WithLp.ofLp zⱼ) - b) ⬝ᵥ lam -
              lam ⬝ᵥ (A *ᵥ WithLp.ofLp (wHat n))) ∧
        lamTheta * θ - t * α + (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, s n ≤ 0 :=
  Iff.rfl

/-- Specialization bridge (Eqs. (25a)–(25b), `sections/constraints.tex:122-129`):
`IsDRCVaRCollisionConstraint` implies `IsPolyhedralDRCVaRConstraint` with zero support
multipliers `eta = 0` for any polyhedral support `(C, h)`. -/
theorem isPolyhedralDRCVaRConstraint_of_isDRCVaRCollisionConstraint {m q N_s : ℕ} (dMin : ℝ)
    (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin q) (Fin 3) ℝ) (h : Fin q → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) (θ α : ℝ)
    (hcons : IsDRCVaRCollisionConstraint dMin A b zᵢ zⱼ wHat θ α) :
    IsPolyhedralDRCVaRConstraint dMin A b C h zᵢ zⱼ wHat θ α := by
  obtain ⟨lam, lamTheta, t, s, hlam0, hnorm_min, hlamTheta, hs0, hline, hbudget⟩ := hcons
  have hzero : Cᵀ *ᵥ (0 : Fin q → ℝ) = 0 := Matrix.mulVec_zero Cᵀ
  refine ⟨lam, lamTheta, t, s, fun _ ↦ 0,
    isObstacleDualFeasible_iff.mpr ⟨hlam0, hnorm_min.trans (min_le_left _ _)⟩, hlamTheta, hs0,
    fun _ ↦ le_rfl, ?_, ?_, hbudget⟩
  · intro n
    rw [hzero, sub_zero]
    exact hnorm_min.trans (min_le_right _ _)
  · intro n
    rw [hzero, sub_zero, zero_dotProduct, add_zero, dotProduct_comm (Aᵀ *ᵥ lam),
      Matrix.mulVec_transpose, dotProduct_comm (WithLp.ofLp (wHat n)), ← Matrix.dotProduct_mulVec]
    linarith [hline n]

/-- **Main Soundness Theorem (Eqs. (26a)–(26d) → Eq. (8))**:
whenever `polyhedralObstacle A b` is nonempty, `0 < N_s`, `0 ≤ θ`, and `0 < α`, feasibility of
the finite-dimensional constraint system `IsDRCVaRCollisionConstraint`
guarantees `ChanceConstrained.IsDRCVaRFeasible` for `collisionLoss dMin A b zᵢ zⱼ` over the entire
empirical 1-Wasserstein ball `ChanceConstrained.empiricalWassersteinBall 1 Set.univ wHat θ`. -/
theorem isDRCVaRFeasible_univ_of_isDRCVaRCollisionConstraint {m N_s : ℕ}
    (hN : 0 < N_s) {θ : ℝ} (hθ : 0 ≤ θ) (dMin : ℝ)
    {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    (hne : (polyhedralObstacle A b).Nonempty)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_s → EuclideanSpace ℝ (Fin 3)) {α : ℝ} (hα : 0 < α)
    (hcons : IsDRCVaRCollisionConstraint dMin A b zᵢ zⱼ wHat θ α) :
    ChanceConstrained.IsDRCVaRFeasible
      (ChanceConstrained.empiricalWassersteinBall 1 Set.univ wHat θ)
      (collisionLoss dMin A b zᵢ zⱼ) α := by
  have huniv_eq : (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) =
      polyhedralObstacle (0 : Matrix (Fin 0) (Fin 3) ℝ) 0 := by
    ext p
    simp
  rw [huniv_eq]
  exact isDRCVaRFeasible_polyhedral_of_isPolyhedralDRCVaRConstraint hN hθ dMin hne
    (0 : Matrix (Fin 0) (Fin 3) ℝ) 0 zᵢ zⱼ wHat hα
    (isPolyhedralDRCVaRConstraint_of_isDRCVaRCollisionConstraint dMin A b
      (0 : Matrix (Fin 0) (Fin 3) ℝ) 0 zᵢ zⱼ wHat θ α hcons)

/-- **Multi-agent MPC horizon safety theorem** (Eq. (2) at `sections/system_description.tex:8-16`;
`sections/constraints.tex:140`):
if for ego agent `i`, every neighbor `j ≠ i`, and every prediction step `l : Fin T`, the planned
positions `z i l` and `z j l` satisfy `IsDRCVaRCollisionConstraint`, then for every `j ≠ i`,
`l : Fin T`, and every error distribution `P` in the empirical 1-Wasserstein ball around
`wHat j l`, the worst-case `(1 - α)`-CVaR collision-avoidance constraint
`ProbabilityTheory.rvExpectedShortfall P (1 - α)
  (collisionLoss dMin (A j) (b j) (z i l) (z j l)) ≤ 0` holds. -/
theorem mpc_horizon_dr_cvar_safe {N_agents T N_s : ℕ} (hN : 0 < N_s)
    {θ : ℝ} (hθ : 0 ≤ θ) (dMin : ℝ)
    (m : Fin N_agents → ℕ)
    (A : ∀ j : Fin N_agents, Matrix (Fin (m j)) (Fin 3) ℝ)
    (b : ∀ j : Fin N_agents, Fin (m j) → ℝ)
    (hne : ∀ j : Fin N_agents, (polyhedralObstacle (A j) (b j)).Nonempty)
    (z : Fin N_agents → Fin T → EuclideanSpace ℝ (Fin 3))
    (wHat : Fin N_agents → Fin T → Fin N_s → EuclideanSpace ℝ (Fin 3))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (i : Fin N_agents)
    (hplan : ∀ j : Fin N_agents, j ≠ i → ∀ l : Fin T,
      IsDRCVaRCollisionConstraint dMin (A j) (b j) (z i l) (z j l) (wHat j l) θ α) :
    ∀ j : Fin N_agents, j ≠ i → ∀ l : Fin T,
      ∀ P ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ (wHat j l) θ,
        ProbabilityTheory.rvExpectedShortfall P (1 - α)
          (collisionLoss dMin (A j) (b j) (z i l) (z j l)) ≤ 0 := by
  intro j hij l P hP
  have hfeas := isDRCVaRFeasible_univ_of_isDRCVaRCollisionConstraint hN hθ dMin (hne j)
    (z i l) (z j l) (wHat j l) hα.1 (hplan j hij l)
  exact (isDRCVaRFeasible_collisionLoss_iff_expectedShortfall_le_zero hN Set.univ
    (wHat j l) θ dMin (A j) (b j) (z i l) (z j l) hα).mp hfeas P hP

/-! ### 4. Concrete 3D non-vacuity witness -/

/-- Unit-cube half-space normal matrix `unitCubeMatrix : Matrix (Fin 6) (Fin 3) ℝ` defining
`[-1, 1]^3` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def unitCubeMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then 1 else 0)
    else if r = 1 then (if c = 0 then -1 else 0)
    else if r = 2 then (if c = 1 then 1 else 0)
    else if r = 3 then (if c = 1 then -1 else 0)
    else if r = 4 then (if c = 2 then 1 else 0)
    else (if c = 2 then -1 else 0)

/-- **Intended-domain 3D non-vacuity witness**: for the unit cube obstacle `[-1, 1]^3` at
`zⱼ = 0`, agent position `zᵢ = ![4, 0, 0]`, safety margin `dMin = 1`, `N_s = 2` nonzero
prediction-error samples `wHat = ![ ![1 / 2, 0, 0], ![-1 / 2, 0, 0] ]`, Wasserstein radius
`θ = 1 / 20`, and CVaR risk level `α = 1 / 10`, `IsDRCVaRCollisionConstraint` is jointly
satisfied (witnessed by `lam = ![1, 0, 0, 0, 0, 0]`, `lamTheta = 1`, `t = 1`, `s = 0`),
implying `ChanceConstrained.IsDRCVaRFeasible` over the empirical 1-Wasserstein ball. -/
theorem exists_isDRCVaRCollisionConstraint_witness :
    let b : Fin 6 → ℝ := fun _ ↦ 1
    let zᵢ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 0, 0]
    let zⱼ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let wHat : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1 / 2, 0, 0], WithLp.toLp 2 ![-1 / 2, 0, 0]]
    (polyhedralObstacle unitCubeMatrix b).Nonempty ∧
      IsDRCVaRCollisionConstraint 1 unitCubeMatrix b zᵢ zⱼ wHat (1 / 20) (1 / 10) ∧
      ChanceConstrained.IsDRCVaRFeasible
        (ChanceConstrained.empiricalWassersteinBall 1 Set.univ wHat (1 / 20))
        (collisionLoss 1 unitCubeMatrix b zᵢ zⱼ) (1 / 10) := by
  intro b zᵢ zⱼ wHat
  have hne : (polyhedralObstacle unitCubeMatrix b).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 0, 0], ?_⟩
    rw [mem_polyhedralObstacle_iff]
    intro r
    fin_cases r <;> simp [unitCubeMatrix, Matrix.mulVec, dotProduct, b]
  have hcons : IsDRCVaRCollisionConstraint 1 unitCubeMatrix b zᵢ zⱼ wHat (1 / 20) (1 / 10) := by
    let lam : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    refine ⟨lam, 1, 1, fun _ ↦ 0, ?_, ?_, zero_le_one, fun _ ↦ le_rfl, ?_, ?_⟩
    · intro r
      fin_cases r <;> norm_num [lam]
    · have hAlam : unitCubeMatrixᵀ *ᵥ lam = ![1, 0, 0] := by
        ext c
        fin_cases c <;>
          simp [unitCubeMatrix, Matrix.of_apply, lam, Matrix.mulVec, dotProduct,
            Fin.sum_univ_six]
      rw [hAlam]
      have hnorm : ‖WithLp.toLp (2 : ℝ≥0∞) (![1, 0, 0] : Fin 3 → ℝ)‖ = 1 := by
        rw [PiLp.norm_eq_sum (by norm_num)]
        simp [Fin.sum_univ_three]
      rw [hnorm]
      norm_num
    · intro n
      fin_cases n <;>
        norm_num [unitCubeMatrix, Matrix.of_apply, Matrix.vecHead, b, zᵢ, zⱼ, wHat, lam,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six]
    · simp only [Fin.sum_univ_two]
      norm_num
  exact ⟨hne, hcons,
    isDRCVaRFeasible_univ_of_isDRCVaRCollisionConstraint (by norm_num) (by norm_num) 1 hne
      zᵢ zⱼ wHat (by norm_num) hcons⟩

end FiniteDimensionalDRCVaR

end Papers.arxiv_2209_07793
