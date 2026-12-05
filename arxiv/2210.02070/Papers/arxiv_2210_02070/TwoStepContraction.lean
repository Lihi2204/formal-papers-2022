module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß,
   "Non-Convergence and Limit Cycles in the Adam optimizer", arXiv:2210.02070 (v1),
   https://arxiv.org/abs/2210.02070v1, DOI: https://doi.org/10.1007/978-3-030-30484-3_20. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02070.Defs
public import Papers.arxiv_2210_02070.ExplicitCycle
public import Papers.arxiv_2210_02070.ImplicitPersistence
public import Papers.arxiv_2210_02070.NonautonomousConvergence
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-Step Non-Autonomous Contraction Near Persistent 2-Limit-Cycles

Establishes reflection symmetry between the two points `x̃₁, x̃₂` of the `ε = 0` 2-limit-cycle
and proves that for `ε > 0` sufficiently small, the two-step non-autonomous bias-corrected Adam
map `S(k, x) = T(2k + 1, T(2k, x; p); p)` eventually maps an adapted closed ball around the
persistent 2-cycle point into itself as a uniform contraction with exponentially decaying
increments.

## Main declarations

- **Reflection symmetry**: `reflectMW`, `reflectMW_mulVec`, `reflectMW_involutive`,
  `quadAutonomousMap_reflectMW`, `quadNonautonomousMap_reflectMW`.
- **Two-step non-autonomous iteration**: `quadNonautonomousTwoStep`,
  `quadOrbitFrom_even_eq_twoStepOrbit`, `exists_twoStep_uniform_contraction`.

## Source correspondence

Anchored to `ICANN_2019.tex` (`arXiv:2210.02070v1`, Section 3,
Step 4, lines 482–531).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_02070

open Optimization Filter Topology

/-! ### Reflection symmetry between `x̃₁` and `x̃₂` -/

/-- Reflection matrix `diag(-1, 1, -1)` negating first moment `m` and weight `w`
while fixing `v`. -/
def reflectMW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1, -1]

theorem reflectMW_mulVec (x : Fin 3 → ℝ) :
    reflectMW.mulVec x = ![-x 0, x 1, -x 2] := by
  ext i
  fin_cases i <;>
    simp [reflectMW, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

theorem reflectMW_involutive (x : Fin 3 → ℝ) :
    reflectMW.mulVec (reflectMW.mulVec x) = x := by
  ext i
  fin_cases i <;> simp [reflectMW_mulVec]

theorem reflectMW_explicitCyclePt₂ (α β₁ c : ℝ) :
    reflectMW.mulVec (explicitCyclePt₂ α β₁ c) = explicitCyclePt₁ α β₁ c := by
  ext i
  fin_cases i <;> simp [reflectMW_mulVec]

theorem reflectMW_explicitCyclePt₁ (α β₁ c : ℝ) :
    reflectMW.mulVec (explicitCyclePt₁ α β₁ c) = explicitCyclePt₂ α β₁ c := by
  ext i
  fin_cases i <;> simp [reflectMW_mulVec]

theorem quadAutonomousMap_reflectMW (cfg : AdamParams) (c : ℝ) (x : Fin 3 → ℝ) :
    quadAutonomousMap cfg c (reflectMW.mulVec x) =
      reflectMW.mulVec (quadAutonomousMap cfg c x) := by
  ext i
  fin_cases i
  · simp [reflectMW_mulVec]; ring
  · simp [reflectMW_mulVec]
  · simp [reflectMW_mulVec]; ring

theorem quadNonautonomousMap_reflectMW (cfg : AdamParams) (c : ℝ) (t : ℕ) (x : Fin 3 → ℝ) :
    quadNonautonomousMap cfg c t (reflectMW.mulVec x) =
      reflectMW.mulVec (quadNonautonomousMap cfg c t x) := by
  ext i
  fin_cases i
  · simp [reflectMW_mulVec]; ring
  · simp [reflectMW_mulVec]
  · simp [reflectMW_mulVec]; ring

theorem reflectMW_det_isUnit : IsUnit reflectMW.det := by
  have hdet : reflectMW.det = 1 := by
    simp [reflectMW, Matrix.det_diagonal, Fin.prod_univ_three]
  rw [hdet]
  exact isUnit_one

theorem reflectMW_inv : reflectMW⁻¹ = reflectMW := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectMW, Matrix.mul_apply, Matrix.diagonal_apply]

/-! ### Two-step non-autonomous contraction -/

/-- Two-step non-autonomous scalar quadratic Adam map `S(k, x) = T(2k + 1, T(2k, x; p); p)`. -/
noncomputable def quadNonautonomousTwoStep (cfg : AdamParams) (c : ℝ) (k : ℕ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  quadNonautonomousMap cfg c (2 * k + 1) (quadNonautonomousMap cfg c (2 * k) x)

/-- Even-indexed iterates of `quadOrbitFrom` from `t₀ = 2 * k₀` coincide with `nonautonomousOrbit`
of `quadNonautonomousTwoStep`. -/
theorem quadOrbitFrom_even_eq_twoStepOrbit (cfg : AdamParams) (c : ℝ) (k₀ : ℕ) (x₀ : Fin 3 → ℝ)
    (j : ℕ) :
    quadOrbitFrom cfg c (2 * k₀) x₀ (2 * j) =
      nonautonomousOrbit (fun m x ↦ quadNonautonomousTwoStep cfg c (k₀ + m) x) x₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hidx1 : 2 * k₀ + 2 * j = 2 * (k₀ + j) := by ring
    have hidx2 : 2 * k₀ + (2 * j + 1) = 2 * (k₀ + j) + 1 := by ring
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, quadOrbitFrom_succ, quadOrbitFrom_succ,
      ih, nonautonomousOrbit_succ, quadNonautonomousTwoStep, hidx1, hidx2]

private lemma tendsto_biasCorrectionFactor_atTop {cfg : AdamParams}
    (hcfg : HasStrictAdamDecay cfg) :
    Tendsto (biasCorrectionFactor cfg) atTop (𝓝 1) := by
  rcases hcfg with ⟨_, hb1₀, hb1₁, hb2₀, hb2₁⟩
  have hb1 : Tendsto (fun t : ℕ ↦ cfg.beta1 ^ (t + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb1₀.le hb1₁).comp (tendsto_add_atTop_nat 1)
  have hb2 : Tendsto (fun t : ℕ ↦ cfg.beta2 ^ (t + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb2₀.le hb2₁).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun t : ℕ ↦ Real.sqrt (1 - cfg.beta2 ^ (t + 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ 1 - cfg.beta2 ^ (t + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hb2
    rw [sub_zero] at h1
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hden : Tendsto (fun t : ℕ ↦ 1 - cfg.beta1 ^ (t + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ 1 - cfg.beta1 ^ (t + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hb1
    rwa [sub_zero] at h1
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

private noncomputable def scaledStepMap (cfg : AdamParams) (c s : ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let m' := cfg.beta1 * x 0 + (1 - cfg.beta1) * (c * x 2)
  let v' := cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2
  ![m', v', x 2 - cfg.lr * s * (m' / Real.sqrt (v' + cfg.eps))]

private lemma scaledStepMap_one (cfg : AdamParams) (c : ℝ) :
    scaledStepMap cfg c 1 = quadAutonomousMap cfg c := by
  ext x i
  fin_cases i <;> simp [scaledStepMap]

private lemma scaledStepMap_biasCorrectionFactor (cfg : AdamParams) (c : ℝ) (t : ℕ) :
    scaledStepMap cfg c (biasCorrectionFactor cfg t) = quadNonautonomousMap cfg c t := by
  ext x i
  fin_cases i <;> simp [scaledStepMap]

private noncomputable def scaledTwoStepMap (cfg : AdamParams) (c : ℝ)
    (q : (ℝ × ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  scaledStepMap cfg c q.1.2 (scaledStepMap cfg c q.1.1 q.2)

private lemma contDiffAt_scaledStepMap_prod {cfg : AdamParams} {c : ℝ}
    {p : ℝ × (Fin 3 → ℝ)}
    (hden : 0 < cfg.beta2 * p.2 1 + (1 - cfg.beta2) * (c * p.2 2) ^ 2 + cfg.eps) :
    ContDiffAt ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ scaledStepMap cfg c q.1 q.2) p := by
  have h0 : ContDiffAt ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 0) p :=
    (contDiffAt_pi.mp contDiffAt_snd) 0
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 1) p :=
    (contDiffAt_pi.mp contDiffAt_snd) 1
  have h2 : ContDiffAt ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 2) p :=
    (contDiffAt_pi.mp contDiffAt_snd) 2
  have hs : ContDiffAt ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ q.1) p := contDiffAt_fst
  have hm : ContDiffAt ℝ 2
      (fun q : ℝ × (Fin 3 → ℝ) ↦ cfg.beta1 * q.2 0 + (1 - cfg.beta1) * (c * q.2 2)) p :=
    (contDiffAt_const.mul h0).add (contDiffAt_const.mul (contDiffAt_const.mul h2))
  have hv : ContDiffAt ℝ 2
      (fun q : ℝ × (Fin 3 → ℝ) ↦
        cfg.beta2 * q.2 1 + (1 - cfg.beta2) * (c * q.2 2) ^ 2 + cfg.eps) p :=
    ((contDiffAt_const.mul h1).add
      (contDiffAt_const.mul ((contDiffAt_const.mul h2).pow 2))).add contDiffAt_const
  have hsqrt : ContDiffAt ℝ 2
      (fun q : ℝ × (Fin 3 → ℝ) ↦
        Real.sqrt (cfg.beta2 * q.2 1 + (1 - cfg.beta2) * (c * q.2 2) ^ 2 + cfg.eps)) p :=
    hv.sqrt hden.ne'
  have hquot : ContDiffAt ℝ 2
      (fun q : ℝ × (Fin 3 → ℝ) ↦
        (cfg.beta1 * q.2 0 + (1 - cfg.beta1) * (c * q.2 2)) /
          Real.sqrt (cfg.beta2 * q.2 1 + (1 - cfg.beta2) * (c * q.2 2) ^ 2 + cfg.eps)) p :=
    hm.div hsqrt (Real.sqrt_pos.mpr hden).ne'
  have hw : ContDiffAt ℝ 2
      (fun q : ℝ × (Fin 3 → ℝ) ↦
        q.2 2 - cfg.lr * q.1 *
          ((cfg.beta1 * q.2 0 + (1 - cfg.beta1) * (c * q.2 2)) /
            Real.sqrt (cfg.beta2 * q.2 1 + (1 - cfg.beta2) * (c * q.2 2) ^ 2 + cfg.eps))) p :=
    h2.sub ((contDiffAt_const.mul hs).mul hquot)
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact hm
  · exact ((contDiffAt_const.mul h1).add
      (contDiffAt_const.mul ((contDiffAt_const.mul h2).pow 2)))
  · exact hw

private lemma contDiffAt_scaledTwoStepMap {cfg : AdamParams} {c : ℝ}
    {s : ℝ × ℝ} {x : Fin 3 → ℝ}
    (hd1 : 0 < cfg.beta2 * x 1 + (1 - cfg.beta2) * (c * x 2) ^ 2 + cfg.eps)
    (hd2 : 0 < cfg.beta2 * (scaledStepMap cfg c s.1 x 1) +
      (1 - cfg.beta2) * (c * (scaledStepMap cfg c s.1 x 2)) ^ 2 + cfg.eps) :
    ContDiffAt ℝ 2 (scaledTwoStepMap cfg c) (s, x) := by
  have hinner : ContDiffAt ℝ 2
      (fun q : (ℝ × ℝ) × (Fin 3 → ℝ) ↦ (q.1.2, scaledStepMap cfg c q.1.1 q.2)) (s, x) := by
    refine ContDiffAt.prodMk (contDiffAt_snd.comp _ contDiffAt_fst) ?_
    exact (contDiffAt_scaledStepMap_prod hd1).comp _
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (contDiffAt_scaledStepMap_prod hd2).comp (s, x) hinner

private noncomputable def conjTwoStepDeriv (cfg : AdamParams) (c : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ × ℝ) (u : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let ePinv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P⁻¹).toContinuousLinearMap
  let eP : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  ePinv.comp ((fderiv ℝ (scaledTwoStepMap cfg c) (s, P.mulVec u)).comp
    ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin 3 → ℝ)).comp eP))

private lemma hasFDerivAt_conjTwoStep {cfg : AdamParams} {c : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ × ℝ} {u : Fin 3 → ℝ}
    (hd1 : 0 < cfg.beta2 * (P.mulVec u) 1 + (1 - cfg.beta2) * (c * (P.mulVec u) 2) ^ 2 + cfg.eps)
    (hd2 : 0 < cfg.beta2 * (scaledStepMap cfg c s.1 (P.mulVec u) 1) +
      (1 - cfg.beta2) * (c * (scaledStepMap cfg c s.1 (P.mulVec u) 2)) ^ 2 + cfg.eps) :
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ P⁻¹.mulVec (scaledTwoStepMap cfg c (s, P.mulVec v)))
      (conjTwoStepDeriv cfg c P s u) u := by
  let ePinv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P⁻¹).toContinuousLinearMap
  let eP : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  have hsm := contDiffAt_scaledTwoStepMap hd1 hd2
  have hdG : HasFDerivAt (scaledTwoStepMap cfg c)
      (fderiv ℝ (scaledTwoStepMap cfg c) (s, P.mulVec u)) (s, P.mulVec u) :=
    (hsm.differentiableAt (by decide)).hasFDerivAt
  have harg : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (s, P.mulVec v))
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin 3 → ℝ)).comp eP) u :=
    (hasFDerivAt_const s u).prodMk eP.hasFDerivAt
  have hstep2 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ scaledTwoStepMap cfg c (s, P.mulVec v))
      ((fderiv ℝ (scaledTwoStepMap cfg c) (s, P.mulVec u)).comp
        ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin 3 → ℝ)).comp eP)) u :=
    HasFDerivAt.comp (g := scaledTwoStepMap cfg c) (f := fun v : Fin 3 → ℝ ↦ (s, P.mulVec v))
      u hdG harg
  exact ePinv.hasFDerivAt.comp u hstep2

private lemma continuousAt_conjTwoStepDeriv {cfg : AdamParams} {c : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ}
    (hd1 : 0 < cfg.beta2 * (P.mulVec u) 1 + (1 - cfg.beta2) * (c * (P.mulVec u) 2) ^ 2 + cfg.eps)
    (hd2 : 0 < cfg.beta2 * (quadAutonomousMap cfg c (P.mulVec u) 1) +
      (1 - cfg.beta2) * (c * (quadAutonomousMap cfg c (P.mulVec u) 2)) ^ 2 + cfg.eps) :
    ContinuousAt (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) ↦ conjTwoStepDeriv cfg c P p.1 p.2)
      ((1, 1), u) := by
  have hd2' : 0 < cfg.beta2 * (scaledStepMap cfg c 1 (P.mulVec u) 1) +
      (1 - cfg.beta2) * (c * (scaledStepMap cfg c 1 (P.mulVec u) 2)) ^ 2 + cfg.eps := by
    rwa [scaledStepMap_one]
  have hsm := contDiffAt_scaledTwoStepMap (s := (1, 1)) hd1 hd2'
  have hfd : ContinuousAt (fderiv ℝ (scaledTwoStepMap cfg c)) ((1, 1), P.mulVec u) :=
    hsm.continuousAt_fderiv (by decide)
  let ePinv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P⁻¹).toContinuousLinearMap
  let eP : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  let rightMap : (Fin 3 → ℝ) →L[ℝ] (ℝ × ℝ) × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin 3 → ℝ)).comp eP
  have hpost : Continuous (fun A : ((ℝ × ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin 3 → ℝ) ↦
      ePinv.comp (A.comp rightMap)) :=
    ((ContinuousLinearMap.compL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) ePinv).comp
      ((ContinuousLinearMap.compL ℝ (Fin 3 → ℝ) ((ℝ × ℝ) × (Fin 3 → ℝ)) (Fin 3 → ℝ)).flip
        rightMap)).continuous
  have harg : ContinuousAt (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) ↦ (p.1, P.mulVec p.2)) ((1, 1), u) :=
    continuousAt_fst.prodMk (eP.continuous.continuousAt.comp continuousAt_snd)
  exact hpost.continuousAt.comp
    (ContinuousAt.comp (g := fderiv ℝ (scaledTwoStepMap cfg c)) hfd harg)

private lemma exists_unif_deriv_radius {cfgε : AdamParams} {c : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {uCenter : Fin 3 → ℝ} {δ η gap : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hgap : 0 < gap)
    (hrad : ∀ u ∈ Metric.closedBall uCenter δ,
      η ≤ cfgε.beta2 * (P.mulVec u) 1 + (1 - cfgε.beta2) * (c * (P.mulVec u) 2) ^ 2 + cfgε.eps ∧
      η ≤ cfgε.beta2 * (quadAutonomousMap cfgε c (P.mulVec u) 1) +
        (1 - cfgε.beta2) * (c * (quadAutonomousMap cfgε c (P.mulVec u) 2)) ^ 2 + cfgε.eps) :
    ∃ δ_s > 0, ∀ s ∈ Metric.ball ((1 : ℝ), (1 : ℝ)) δ_s, ∀ v ∈ Metric.closedBall uCenter δ,
      ‖conjTwoStepDeriv cfgε c P s v - conjTwoStepDeriv cfgε c P (1, 1) v‖ ≤ gap := by
  classical
  let X := Metric.closedBall uCenter δ
  have h_tube : ∀ u ∈ X, ∃ r_u > 0,
      ∀ s ∈ Metric.ball ((1 : ℝ), (1 : ℝ)) r_u,
      ∀ v ∈ X ∩ Metric.ball u r_u,
      ‖conjTwoStepDeriv cfgε c P s v - conjTwoStepDeriv cfgε c P (1, 1) v‖ ≤ gap := by
    intro u hu
    obtain ⟨hd1, hd2⟩ := hrad u hu
    have hc := continuousAt_conjTwoStepDeriv (P := P)
      (lt_of_lt_of_le hη hd1) (lt_of_lt_of_le hη hd2)
    have hev : ∀ᶠ p : (ℝ × ℝ) × (Fin 3 → ℝ) in 𝓝 ((1, 1), u),
        ‖conjTwoStepDeriv cfgε c P p.1 p.2 - conjTwoStepDeriv cfgε c P (1, 1) u‖ < gap / 2 := by
      have hsub := hc.sub (continuousAt_const (y := conjTwoStepDeriv cfgε c P (1, 1) u))
      have h0 : ‖conjTwoStepDeriv cfgε c P (1, 1) u - conjTwoStepDeriv cfgε c P (1, 1) u‖ <
          gap / 2 := by
        rw [sub_self, norm_zero]; exact half_pos hgap
      exact (continuous_norm.continuousAt.comp hsub).eventually (gt_mem_nhds h0)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    rcases hev with ⟨p₁, hp₁, p₂, hp₂, hp⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.nhds_basis_ball.eventually_iff.mp hp₁
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.nhds_basis_ball.eventually_iff.mp hp₂
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s hs v hv ↦ ?_⟩
    have hsv := hp (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hs))
      (hball₂ (Metric.ball_subset_ball (min_le_right _ _) hv.2))
    have h1v := hp (hball₁ (Metric.mem_ball_self hr₁))
      (hball₂ (Metric.ball_subset_ball (min_le_right _ _) hv.2))
    have htri : ‖conjTwoStepDeriv cfgε c P s v - conjTwoStepDeriv cfgε c P (1, 1) v‖ ≤
        ‖conjTwoStepDeriv cfgε c P s v - conjTwoStepDeriv cfgε c P (1, 1) u‖ +
          ‖conjTwoStepDeriv cfgε c P (1, 1) v - conjTwoStepDeriv cfgε c P (1, 1) u‖ := by
      have hsub := norm_sub_le
        (conjTwoStepDeriv cfgε c P s v - conjTwoStepDeriv cfgε c P (1, 1) u)
        (conjTwoStepDeriv cfgε c P (1, 1) v - conjTwoStepDeriv cfgε c P (1, 1) u)
      simpa [sub_sub_sub_cancel_right] using hsub
    exact htri.trans ((add_le_add hsv.le h1v.le).trans_eq (add_halves _))
  choose r_u hr_u_pos hr_u_bound using h_tube
  let r_tot : (Fin 3 → ℝ) → ℝ := fun u ↦ if hu : u ∈ X then r_u u hu else 1
  have hr_tot_pos : ∀ u : Fin 3 → ℝ, 0 < r_tot u := fun u ↦ by
    dsimp [r_tot]; split_ifs with hu
    · exact hr_u_pos u hu
    · exact zero_lt_one
  obtain ⟨t_fin, ht_sub, ht_cov⟩ := (isCompact_closedBall uCenter δ).elim_nhds_subcover
    (fun u ↦ Metric.ball u (r_tot u)) (fun u _ ↦ Metric.ball_mem_nhds u (hr_tot_pos u))
  have ht_ne : t_fin.Nonempty := by
    by_contra hne
    have hempty : t_fin = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hmem := ht_cov (Metric.mem_closedBall_self hδ.le)
    simp [hempty] at hmem
  refine ⟨t_fin.inf' ht_ne r_tot, (Finset.lt_inf'_iff ht_ne).mpr fun u _ ↦ hr_tot_pos u, ?_⟩
  intro s hs v hv
  have hv_cov := ht_cov hv
  rw [Set.mem_iUnion₂] at hv_cov
  rcases hv_cov with ⟨u, hu_t, hv_ball⟩
  have huX : u ∈ X := ht_sub u hu_t
  have hr_eq : r_tot u = r_u u huX := by simp [r_tot, huX]
  have hδ_le : t_fin.inf' ht_ne r_tot ≤ r_u u huX := (Finset.inf'_le r_tot hu_t).trans_eq hr_eq
  rw [hr_eq] at hv_ball
  exact hr_u_bound u huX s (Metric.ball_subset_ball hδ_le hs) v ⟨hv, hv_ball⟩

private lemma norm_conjTwoStepDeriv_le_of_lip {cfgε : AdamParams} {c : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {uCenter : Fin 3 → ℝ} {δ L₀ η : ℝ}
    (hδ : 0 < δ) (hL₀₀ : 0 ≤ L₀) (hη : 0 < η)
    (hlip : ∀ u ∈ Metric.closedBall uCenter δ, ∀ v ∈ Metric.closedBall uCenter δ,
      ‖P⁻¹.mulVec (quadAutonomousMap cfgε c (quadAutonomousMap cfgε c (P.mulVec u))) -
        P⁻¹.mulVec (quadAutonomousMap cfgε c (quadAutonomousMap cfgε c (P.mulVec v)))‖ ≤
        L₀ * ‖u - v‖)
    (hrad : ∀ u ∈ Metric.closedBall uCenter δ,
      η ≤ cfgε.beta2 * (P.mulVec u) 1 + (1 - cfgε.beta2) * (c * (P.mulVec u) 2) ^ 2 + cfgε.eps ∧
      η ≤ cfgε.beta2 * (quadAutonomousMap cfgε c (P.mulVec u) 1) +
        (1 - cfgε.beta2) * (c * (quadAutonomousMap cfgε c (P.mulVec u) 2)) ^ 2 + cfgε.eps) :
    ∀ u ∈ Metric.closedBall uCenter δ, ‖conjTwoStepDeriv cfgε c P (1, 1) u‖ ≤ L₀ := by
  let X := Metric.closedBall uCenter δ
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x ↦ quadAutonomousMap cfgε c (quadAutonomousMap cfgε c x)
  have hball_bound : ∀ w ∈ Metric.ball uCenter δ, ‖conjTwoStepDeriv cfgε c P (1, 1) w‖ ≤ L₀ := by
    intro w hw
    have hw_in : w ∈ X := Metric.ball_subset_closedBall hw
    obtain ⟨hd1, hd2⟩ := hrad w hw_in
    have hd2' : 0 < cfgε.beta2 * (scaledStepMap cfgε c 1 (P.mulVec w) 1) +
        (1 - cfgε.beta2) * (c * (scaledStepMap cfgε c 1 (P.mulVec w) 2)) ^ 2 + cfgε.eps := by
      rw [scaledStepMap_one]
      exact lt_of_lt_of_le hη hd2
    have hfd2_w : HasFDerivAt (fun v : Fin 3 → ℝ ↦ P⁻¹.mulVec (Φ (P.mulVec v)))
        (conjTwoStepDeriv cfgε c P (1, 1) w) w := by
      have hfun : (fun v : Fin 3 → ℝ ↦ P⁻¹.mulVec (Φ (P.mulVec v))) =
          fun v ↦ P⁻¹.mulVec (scaledTwoStepMap cfgε c ((1, 1), P.mulVec v)) := by
        ext v i; dsimp [Φ, scaledTwoStepMap]; rw [scaledStepMap_one]
      rw [hfun]
      exact hasFDerivAt_conjTwoStep (lt_of_lt_of_le hη hd1) hd2'
    refine ContinuousLinearMap.opNorm_le_bound _ hL₀₀ fun h ↦ ?_
    by_cases hh : h = 0
    · simp [hh]
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hgap : 0 < δ - ‖w - uCenter‖ := sub_pos.mpr hw
      let r_step : ℝ := (δ - ‖w - uCenter‖) / (2 * ‖h‖)
      have hr_step_pos : 0 < r_step := div_pos hgap (by positivity)
      refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      have hbound_o := hfd2_w.isLittleO.bound (div_pos hε' hh_pos)
      have harg_cont : Continuous (fun t : ℝ ↦ w + t • h) := by fun_prop
      have harg : Tendsto (fun t : ℝ ↦ w + t • h) (𝓝 0) (𝓝 w) := by
        simpa using harg_cont.tendsto 0
      have hev_o : ∀ᶠ t : ℝ in 𝓝 0,
          ‖P⁻¹.mulVec (Φ (P.mulVec (w + t • h))) - P⁻¹.mulVec (Φ (P.mulVec w)) -
            conjTwoStepDeriv cfgε c P (1, 1) w (t • h)‖ ≤ (ε' / ‖h‖) * ‖t • h‖ :=
        (harg.eventually hbound_o).mono fun t ht ↦ by rwa [add_sub_cancel_left] at ht
      obtain ⟨t, ht_o, ht_gt⟩ :=
        ((hev_o.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hr_step_pos)).exists
      have ht_pos : 0 < t := ht_gt.1
      have hwt_mem : w + t • h ∈ X := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc
          ‖(w + t • h) - uCenter‖ = ‖(w - uCenter) + t • h‖ := by abel_nf
          _ ≤ ‖w - uCenter‖ + ‖t • h‖ := norm_add_le _ _
          _ = ‖w - uCenter‖ + t * ‖h‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          _ ≤ ‖w - uCenter‖ + r_step * ‖h‖ := by gcongr; exact ht_gt.2.le
          _ = ‖w - uCenter‖ + (δ - ‖w - uCenter‖) / 2 := by
            dsimp [r_step]; field_simp [hh_pos.ne']
          _ ≤ δ := by linarith
      have hlip_t := hlip (w + t • h) hwt_mem w hw_in
      rw [add_sub_cancel_left] at hlip_t
      have hth_norm : ‖t • h‖ = t * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have htri : ‖conjTwoStepDeriv cfgε c P (1, 1) w (t • h)‖ ≤
          ‖P⁻¹.mulVec (Φ (P.mulVec (w + t • h))) - P⁻¹.mulVec (Φ (P.mulVec w))‖ +
            ‖P⁻¹.mulVec (Φ (P.mulVec (w + t • h))) - P⁻¹.mulVec (Φ (P.mulVec w)) -
              conjTwoStepDeriv cfgε c P (1, 1) w (t • h)‖ := by
        simpa [sub_sub_cancel] using norm_sub_le
          (P⁻¹.mulVec (Φ (P.mulVec (w + t • h))) - P⁻¹.mulVec (Φ (P.mulVec w)))
          (P⁻¹.mulVec (Φ (P.mulVec (w + t • h))) - P⁻¹.mulVec (Φ (P.mulVec w)) -
            conjTwoStepDeriv cfgε c P (1, 1) w (t • h))
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at htri
      rw [map_smul] at ht_o
      have hmul : t * ‖conjTwoStepDeriv cfgε c P (1, 1) w h‖ ≤
          t * (L₀ * ‖h‖ + ε') := by
        calc
          t * ‖conjTwoStepDeriv cfgε c P (1, 1) w h‖
            ≤ ‖P⁻¹.mulVec (Φ (P.mulVec (w + t • h))) - P⁻¹.mulVec (Φ (P.mulVec w))‖ +
                ‖P⁻¹.mulVec (Φ (P.mulVec (w + t • h))) - P⁻¹.mulVec (Φ (P.mulVec w)) -
                  t • conjTwoStepDeriv cfgε c P (1, 1) w h‖ := htri
          _ ≤ L₀ * ‖t • h‖ + (ε' / ‖h‖) * ‖t • h‖ := add_le_add hlip_t ht_o
          _ = t * (L₀ * ‖h‖ + ε') := by rw [hth_norm]; field_simp [hh_pos.ne']
      exact le_of_mul_le_mul_left hmul ht_pos
  intro u hu
  obtain ⟨hd1, hd2⟩ := hrad u hu
  let seq : ℕ → Fin 3 → ℝ := fun n ↦
    (1 - (1 / ((n : ℝ) + 2))) • u + (1 / ((n : ℝ) + 2)) • uCenter
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.ball uCenter δ := by
    intro n
    rw [Metric.mem_ball, dist_eq_norm]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one hn_pos]; linarith
    have hu_norm : ‖u - uCenter‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hu
    have hsub : seq n - uCenter = (1 - 1 / ((n : ℝ) + 2)) • (u - uCenter) := by dsimp [seq]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos h1]
    calc
      (1 - 1 / ((n : ℝ) + 2)) * ‖u - uCenter‖
        ≤ (1 - 1 / ((n : ℝ) + 2)) * δ := mul_le_mul_of_nonneg_left hu_norm h1.le
      _ < 1 * δ := mul_lt_mul_of_pos_right
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]) hδ
      _ = δ := one_mul δ
  have hseq_tendsto : Tendsto seq atTop (𝓝 u) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      push_cast; ring
    have h1_sub : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) • u) atTop
        (𝓝 ((1 - 0 : ℝ) • u)) :=
      (tendsto_const_nhds.sub hinv).smul tendsto_const_nhds
    have h2_smul : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 2)) • uCenter) atTop
        (𝓝 ((0 : ℝ) • uCenter)) :=
      hinv.smul tendsto_const_nhds
    simpa [seq] using h1_sub.add h2_smul
  have hcont_u := (continuousAt_conjTwoStepDeriv (P := P)
    (lt_of_lt_of_le hη hd1) (lt_of_lt_of_le hη hd2)).comp
    (continuousAt_const.prodMk continuousAt_id)
  exact le_of_tendsto' ((continuous_norm.tendsto _).comp (hcont_u.tendsto.comp hseq_tendsto))
    (fun n ↦ hball_bound (seq n) (hseq_mem n))

/-- Eventually (for `k ≥ k₀`), the conjugated two-step non-autonomous map
`S_conj(j, u) = P⁻¹ (T(2(k₀+j)+1, T(2(k₀+j), P u)))` maps `Metric.closedBall uCenter δ` into
itself, is uniformly `((L₀ + 1) / 2)`-Lipschitz, and has exponentially decaying increments. -/
theorem exists_twoStep_uniform_contraction {cfgε : AdamParams} {c : ℝ}
    (hcfg : HasStrictAdamDecay cfgε) (heps : 0 < cfgε.eps)
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : IsUnit P.det)
    {xCenter : Fin 3 → ℝ} {δ L₀ η : ℝ}
    (hδ : 0 < δ) (hL₀₀ : 0 ≤ L₀) (hL₀₁ : L₀ < 1) (hη : 0 < η)
    (hfix : quadAutonomousMap cfgε c (quadAutonomousMap cfgε c xCenter) = xCenter)
    (hlip : ∀ x, ‖P⁻¹.mulVec (x - xCenter)‖ ≤ δ →
      ∀ y, ‖P⁻¹.mulVec (y - xCenter)‖ ≤ δ →
      ‖P⁻¹.mulVec (quadAutonomousMap cfgε c (quadAutonomousMap cfgε c x) -
        quadAutonomousMap cfgε c (quadAutonomousMap cfgε c y))‖ ≤
        L₀ * ‖P⁻¹.mulVec (x - y)‖)
    (hrad : ∀ x, ‖P⁻¹.mulVec (x - xCenter)‖ ≤ δ →
      η ≤ cfgε.beta2 * x 1 + (1 - cfgε.beta2) * (c * x 2) ^ 2 + cfgε.eps ∧
      η ≤ cfgε.beta2 * (quadAutonomousMap cfgε c x 1) +
        (1 - cfgε.beta2) * (c * (quadAutonomousMap cfgε c x 2)) ^ 2 + cfgε.eps) :
    let uCenter := P⁻¹.mulVec xCenter
    let X : Set (Fin 3 → ℝ) := Metric.closedBall uCenter δ
    ∃ k₀ : ℕ,
      let S_conj : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun j u ↦
        P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u))
      (∀ j u, u ∈ X → S_conj j u ∈ X) ∧
      (∀ j u v, u ∈ X → v ∈ X → ‖S_conj j u - S_conj j v‖ ≤ ((L₀ + 1) / 2) * ‖u - v‖) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ j u, u ∈ X →
          ‖S_conj (j + 1) u - S_conj j u‖ ≤ C * ((max cfgε.beta1 cfgε.beta2) ^ 2) ^ j := by
  intro uCenter X
  have hP_mul_inv : ∀ z : Fin 3 → ℝ, P.mulVec (P⁻¹.mulVec z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
  have hPinv_mul : ∀ z : Fin 3 → ℝ, P⁻¹.mulVec (P.mulVec z) = z := fun z ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
  have hu_mem_B : ∀ u ∈ X, ‖P⁻¹.mulVec (P.mulVec u - xCenter)‖ ≤ δ := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have heq : P⁻¹.mulVec (P.mulVec u - xCenter) = u - uCenter := by
      rw [Matrix.mulVec_sub, hPinv_mul]
    rwa [heq]
  obtain ⟨R₀, hR₀⟩ := ((isCompact_closedBall uCenter δ).image_of_continuousOn
    (Matrix.mulVecLin P).continuous_of_finiteDimensional.continuousOn).isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hR_bound : ∀ u ∈ X, ‖P.mulVec u‖ ≤ R := fun u hu ↦
    (hR₀ _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C₂, hC₂, hdist2⟩ :=
    quadNonautonomousMap_iter2_sub_autonomous_bound hcfg heps.le c R η (le_max_right _ _) hη
  let ePinv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin P⁻¹).toContinuousLinearMap
  let β : ℝ := max cfgε.beta1 cfgε.beta2
  have hβ_nonneg : 0 ≤ β := le_trans hcfg.2.1.le (le_max_left _ _)
  have hβ_lt : β < 1 := max_lt hcfg.2.2.1 hcfg.2.2.2.2
  have hβ2_nonneg : 0 ≤ β ^ 2 := sq_nonneg β
  have hβ2_lt : β ^ 2 < 1 := pow_lt_one₀ hβ_nonneg hβ_lt (by decide)
  let C_pert : ℝ := ‖ePinv‖ * C₂
  have hC_pert_nonneg : 0 ≤ C_pert := mul_nonneg (norm_nonneg _) hC₂
  have hS_conj_close : ∀ (k : ℕ) (u : Fin 3 → ℝ), u ∈ X →
      ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c k (P.mulVec u)) -
        P⁻¹.mulVec (quadAutonomousMap cfgε c (quadAutonomousMap cfgε c (P.mulVec u)))‖ ≤
        C_pert * (β ^ 2) ^ k := by
    intro k u hu
    obtain ⟨hd1, hd2⟩ := hrad (P.mulVec u) (hu_mem_B u hu)
    have hstep := hdist2 (2 * k) (P.mulVec u) (hR_bound u hu) hd1 hd2
    rw [← Matrix.mulVec_sub]
    calc
      ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c k (P.mulVec u) -
          quadAutonomousMap cfgε c (quadAutonomousMap cfgε c (P.mulVec u)))‖
        ≤ ‖ePinv‖ * ‖quadNonautonomousTwoStep cfgε c k (P.mulVec u) -
            quadAutonomousMap cfgε c (quadAutonomousMap cfgε c (P.mulVec u))‖ :=
          ePinv.le_opNorm _
      _ ≤ ‖ePinv‖ * (C₂ * β ^ (2 * k)) := mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
      _ = C_pert * (β ^ 2) ^ k := by dsimp [C_pert]; rw [pow_mul]; ring
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x ↦ quadAutonomousMap cfgε c (quadAutonomousMap cfgε c x)
  have hΦ_lip_u : ∀ u ∈ X, ∀ v ∈ X,
      ‖P⁻¹.mulVec (Φ (P.mulVec u)) - P⁻¹.mulVec (Φ (P.mulVec v))‖ ≤ L₀ * ‖u - v‖ := by
    intro u hu v hv
    have h1 := hlip (P.mulVec u) (hu_mem_B u hu) (P.mulVec v) (hu_mem_B v hv)
    rw [← Matrix.mulVec_sub, hPinv_mul] at h1
    rw [← Matrix.mulVec_sub]
    exact h1
  let L : ℝ := (L₀ + 1) / 2
  have hL_sub : 0 < L - L₀ := by dsimp [L]; linarith
  obtain ⟨δ_s, hδ_s_pos, h_unif_deriv⟩ :=
    exists_unif_deriv_radius hδ hη hL_sub (fun u hu ↦ hrad (P.mulVec u) (hu_mem_B u hu))
  have hDxΦ_bound := norm_conjTwoStepDeriv_le_of_lip hδ hL₀₀ hη hΦ_lip_u
    (fun u hu ↦ hrad (P.mulVec u) (hu_mem_B u hu))
  have h2mul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have htendsto_s : Tendsto (fun k : ℕ ↦
      (biasCorrectionFactor cfgε (2 * k), biasCorrectionFactor cfgε (2 * k + 1)))
      atTop (𝓝 ((1 : ℝ), (1 : ℝ))) := by
    have h1 := (tendsto_biasCorrectionFactor_atTop hcfg).comp h2mul
    have h2 := (tendsto_biasCorrectionFactor_atTop hcfg).comp
      ((tendsto_add_atTop_nat 1).comp h2mul)
    exact h1.prodMk_nhds h2
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    (htendsto_s.eventually (Metric.ball_mem_nhds _ hδ_s_pos))
  have hpow_tendsto : Tendsto (fun k : ℕ ↦ C_pert * (β ^ 2) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hβ2_nonneg hβ2_lt)
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp
    (hpow_tendsto.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hL₀₁) hδ)))
  let k₀ : ℕ := max k₁ k₂
  refine ⟨k₀, ?_, ?_, 2 * C_pert, by positivity, ?_⟩
  · intro j u hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hclose := hS_conj_close (k₀ + j) u hu
    have hφ_in : ‖P⁻¹.mulVec (Φ (P.mulVec u)) - uCenter‖ ≤ L₀ * δ := by
      have h1 := hΦ_lip_u u hu uCenter (Metric.mem_closedBall_self hδ.le)
      have hfix' : P⁻¹.mulVec (Φ (P.mulVec uCenter)) = uCenter := by
        dsimp [uCenter, Φ]; rw [hP_mul_inv, hfix]
      rw [hfix'] at h1
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      exact h1.trans (mul_le_mul_of_nonneg_left hu hL₀₀)
    have hpow_le : C_pert * (β ^ 2) ^ (k₀ + j) ≤ (1 - L₀) * δ := by
      have hle : C_pert * (β ^ 2) ^ (k₀ + j) ≤ C_pert * (β ^ 2) ^ k₀ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hβ2_nonneg hβ2_lt.le (Nat.le_add_right k₀ j)) hC_pert_nonneg
      exact hle.trans (hk₂ k₀ (le_max_right k₁ k₂)).le
    have htri : ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u)) - uCenter‖ ≤
        ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u)) -
          P⁻¹.mulVec (Φ (P.mulVec u))‖ +
        ‖P⁻¹.mulVec (Φ (P.mulVec u)) - uCenter‖ := by
      simpa using norm_add_le
        (P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u)) -
          P⁻¹.mulVec (Φ (P.mulVec u)))
        (P⁻¹.mulVec (Φ (P.mulVec u)) - uCenter)
    exact htri.trans
      ((add_le_add hclose hφ_in).trans ((add_le_add hpow_le le_rfl).trans_eq (by ring)))
  · intro j u v hu hv
    let k := k₀ + j
    let s : ℝ × ℝ := (biasCorrectionFactor cfgε (2 * k), biasCorrectionFactor cfgε (2 * k + 1))
    have hs_ball : s ∈ Metric.ball ((1 : ℝ), (1 : ℝ)) δ_s :=
      hk₁ k (le_trans (le_max_left k₁ k₂) (Nat.le_add_right k₀ j))
    have hderiv_bound : ∀ w ∈ X, ‖conjTwoStepDeriv cfgε c P s w‖ ≤ L := by
      intro w hw
      have htri : ‖conjTwoStepDeriv cfgε c P s w‖ ≤
          ‖conjTwoStepDeriv cfgε c P s w - conjTwoStepDeriv cfgε c P (1, 1) w‖ +
          ‖conjTwoStepDeriv cfgε c P (1, 1) w‖ := by
        simpa using norm_add_le
          (conjTwoStepDeriv cfgε c P s w - conjTwoStepDeriv cfgε c P (1, 1) w)
          (conjTwoStepDeriv cfgε c P (1, 1) w)
      exact htri.trans ((add_le_add (h_unif_deriv s hs_ball w hw) (hDxΦ_bound w hw)).trans_eq
        (sub_add_cancel L L₀))
    have hhas_deriv : ∀ w ∈ X,
        HasFDerivWithinAt (fun z ↦ P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c k (P.mulVec z)))
          (conjTwoStepDeriv cfgε c P s w) X w := by
      intro w hw
      obtain ⟨hd1, _⟩ := hrad (P.mulVec w) (hu_mem_B w hw)
      have hd2' : 0 < cfgε.beta2 * (scaledStepMap cfgε c s.1 (P.mulVec w) 1) +
          (1 - cfgε.beta2) * (c * (scaledStepMap cfgε c s.1 (P.mulVec w) 2)) ^ 2 + cfgε.eps := by
        have hv1 : scaledStepMap cfgε c s.1 (P.mulVec w) 1 =
            cfgε.beta2 * (P.mulVec w) 1 + (1 - cfgε.beta2) * (c * (P.mulVec w) 2) ^ 2 := rfl
        rw [hv1]
        have hsq : 0 ≤ (c * (scaledStepMap cfgε c s.1 (P.mulVec w) 2)) ^ 2 := sq_nonneg _
        nlinarith [hcfg.2.2.2.1, hcfg.2.2.2.2, hη, heps]
      have hfun_eq : (fun z ↦ P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c k (P.mulVec z))) =
          fun z ↦ P⁻¹.mulVec (scaledTwoStepMap cfgε c (s, P.mulVec z)) := by
        ext z; dsimp [scaledTwoStepMap, s, quadNonautonomousTwoStep]
        rw [scaledStepMap_biasCorrectionFactor, scaledStepMap_biasCorrectionFactor]
      rw [hfun_eq]
      exact (hasFDerivAt_conjTwoStep (lt_of_lt_of_le hη hd1) hd2').hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhas_deriv hderiv_bound
      (convex_closedBall uCenter δ) hv hu
  · intro j u hu
    have h1 := hS_conj_close (k₀ + j + 1) u hu
    have h2 := hS_conj_close (k₀ + j) u hu
    have hpow1 : (β ^ 2) ^ (k₀ + j + 1) ≤ (β ^ 2) ^ j :=
      pow_le_pow_of_le_one hβ2_nonneg hβ2_lt.le (by omega)
    have hpow2 : (β ^ 2) ^ (k₀ + j) ≤ (β ^ 2) ^ j :=
      pow_le_pow_of_le_one hβ2_nonneg hβ2_lt.le (by omega)
    have htri :
        ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + (j + 1)) (P.mulVec u)) -
          P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u))‖ ≤
        ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + (j + 1)) (P.mulVec u)) -
          P⁻¹.mulVec (Φ (P.mulVec u))‖ +
        ‖P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u)) -
          P⁻¹.mulVec (Φ (P.mulVec u))‖ := by
      have hsub := norm_sub_le
        (P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + (j + 1)) (P.mulVec u)) -
          P⁻¹.mulVec (Φ (P.mulVec u)))
        (P⁻¹.mulVec (quadNonautonomousTwoStep cfgε c (k₀ + j) (P.mulVec u)) -
          P⁻¹.mulVec (Φ (P.mulVec u)))
      simpa [sub_sub_sub_cancel_right] using hsub
    exact htri.trans
      ((add_le_add (by simpa [Nat.add_assoc] using h1) h2).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hpow1 hC_pert_nonneg)
          (mul_le_mul_of_nonneg_left hpow2 hC_pert_nonneg)).trans_eq (by ring)))

end Papers.arxiv_2210_02070
