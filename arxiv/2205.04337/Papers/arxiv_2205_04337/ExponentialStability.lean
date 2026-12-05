module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ResolventEstimate
public import Papers.arxiv_2205_04337.WellPosedness
public import PaperLib.Analysis.Semigroups.GearhartPruss
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

/-!
# Exponential Stability (Theorem 2 of `arXiv:2205.04337v1`)

Establishes uniform exponential decay of the energy `E(t)` (`Theorem 2` / `\label{Thm1}`,
`main.tex:364-371`) without any wave-speed equality assumption under standard Lean axioms, via
the Gearhart–Prüss–Huang theorem
(`ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag`):

- `isUniformlyExponentiallyStable_porousComplexSemigroup`: uniform exponential stability of
  `porousComplexSemigroup P` by combining `imag_mem_resolventSet_porousComplexGenerator`,
  compactness of `[-ω₀, ω₀]`, analyticity of the resolvent, and `exists_norm_resolvent_imag_le`.
- `energy_porousOrbit_le_exp`, `energy_weakSolution_le_exp`, `energy_strongVariational_le_exp`:
  **Theorem 2** (`∃ M > 0, ∃ ω > 0` independent of initial data such that
  `E(t) ≤ M E(0) e^{-ω t}` for all semigroup orbits, weak solutions on `[0, T]`, and strong
  variational solutions on `[0, ∞)`).

## Main declarations

- `Papers.«arxiv-2205.04337».isUniformlyExponentiallyStable_porousComplexSemigroup`: uniform
  exponential stability of the complexified porous semigroup.
- `Papers.«arxiv-2205.04337».energy_porousOrbit_le_exp`, `energy_weakSolution_le_exp`,
  `energy_strongVariational_le_exp`: **Theorem 2** across semigroup orbits, weak solutions, and
  strong variational solutions.

## Source correspondence

- `main.tex:366-371` (`\label{Thm1}`, Theorem 2) -> `energy_porousOrbit_le_exp`,
  `energy_weakSolution_le_exp`, `energy_strongVariational_le_exp`

## Formalization notes

- `main.tex:372` mislabels Theorem 2 (`\label{Thm1}`) as `Theorem 3` in the lead-in prose, and
  `main.tex:414-523` relies on Lemma 2's omitted boundary trace; the Gearhart–Prüss–Huang proof in
  this module establishes Theorem 2 unconditionally under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Uniform exponential stability of `porousComplexSemigroup P` via Gearhart–Prüss–Huang
without any wave-speed equality hypothesis. -/
theorem isUniformlyExponentiallyStable_porousComplexSemigroup (P : PorousCoefficients) :
    (porousComplexSemigroup P).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  obtain ⟨ω₀, K₀, -, _, hhi⟩ := exists_norm_resolvent_imag_le P
  have hmem := imag_mem_resolventSet_porousComplexGenerator P
  have hcont_res : Continuous (fun ω : ℝ ↦
      ‖(porousComplexGenerator P).resolvent ((ω : ℂ) * Complex.I)‖) := by
    have hcontOn := (LinearPMap.analyticOnNhd_resolvent (porousComplexGenerator P)).continuousOn
    exact (hcontOn.comp_continuous (Complex.continuous_ofReal.mul continuous_const) hmem).norm
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-ω₀) ω₀)
    hcont_res.continuousOn
  open TauCeti.Semigroups in
  refine (ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
      (porousComplexSemigroup P) (isComplexLinear_porousComplexSemigroup P)).mpr
      ⟨hmem, max K₀ K₁, fun ω ↦ ?_⟩
  by_cases hle : |ω| ≤ ω₀
  · have h1 := hK₁ ω (abs_le.mp hle)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right K₀ K₁)
  · exact (hhi ω (le_of_not_ge hle)).trans (le_max_left K₀ K₁)

/-- **Theorem 2 (`main.tex:366-371`) — semigroup-orbit form**: there exist constants `M > 0` and
`ω > 0` depending only on `P` (with no wave-speed relation) such that
`E(S(t) X₀) ≤ M E(X₀) exp (-ω t)` for all `X₀ : EnergySpace P` and `t ≥ 0`. -/
theorem energy_porousOrbit_le_exp (P : PorousCoefficients) :
    ∃ M > 0, ∃ ω > 0, ∀ (X₀ : EnergySpace P) {t : ℝ}, 0 ≤ t →
      energy P (energySpaceToPhase P (porousOrbit P X₀ t)) ≤
        M * energy P (energySpaceToPhase P X₀) * Real.exp (-ω * t) := by
  obtain ⟨γ, hγ, M, hb⟩ :=
    (TauCeti.Semigroups.StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff _).mp
      (isUniformlyExponentiallyStable_porousComplexSemigroup P)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  refine ⟨M ^ 2, sq_pos_of_pos hM, 2 * γ, mul_pos two_pos hγ, fun X₀ t ht ↦ ?_⟩
  let S_r := (porousSemigroup P).toStronglyContinuousSemigroup
  let S_c := (porousComplexSemigroup P).toStronglyContinuousSemigroup
  let x_c : ComplexEnergySpace P := WithLp.toLp 2 (TauCeti.Complexification.ofReal X₀)
  have heq : S_c.realOperator t x_c =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal (porousOrbit P X₀ t)) := by
    rw [show t = (t.toNNReal : ℝ) from (Real.coe_toNNReal t ht).symm,
      S_c.realOperator_coe, porousOrbit_def, S_r.realOperator_coe,
      (porousComplexSemigroup P).toStronglyContinuousSemigroup_apply,
      (porousSemigroup P).toStronglyContinuousSemigroup_apply, porousComplexSemigroup_apply]
    apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
    · rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
        WithLp.ofLp_toLp, TauCeti.Complexification.ofReal_re,
        WithLp.ofLp_toLp, TauCeti.Complexification.ofReal_re]
    · rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
        WithLp.ofLp_toLp, TauCeti.Complexification.ofReal_im, map_zero,
        WithLp.ofLp_toLp, TauCeti.Complexification.ofReal_im]
  have hnorm : ‖porousOrbit P X₀ t‖ ≤ M * Real.exp (-γ * t) * ‖X₀‖ := by
    calc ‖porousOrbit P X₀ t‖
        = ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal (porousOrbit P X₀ t))‖ :=
          (WithLp.complexification_norm_toLp_ofReal _).symm
      _ = ‖S_c.realOperator t x_c‖ := by rw [heq]
      _ ≤ ‖S_c.realOperator t‖ * ‖x_c‖ := (S_c.realOperator t).le_opNorm x_c
      _ ≤ (M * Real.exp (-γ * t)) * ‖X₀‖ := by
          rw [WithLp.complexification_norm_toLp_ofReal]
          exact mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg X₀)
  have hsq : ‖porousOrbit P X₀ t‖ ^ 2 ≤ M ^ 2 * ‖X₀‖ ^ 2 * Real.exp (-(2 * γ) * t) := by
    have h2 := mul_self_le_mul_self (norm_nonneg _) hnorm
    have hexp : Real.exp (-γ * t) * Real.exp (-γ * t) = Real.exp (-(2 * γ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖porousOrbit P X₀ t‖ ^ 2
        = ‖porousOrbit P X₀ t‖ * ‖porousOrbit P X₀ t‖ := sq _
      _ ≤ (M * Real.exp (-γ * t) * ‖X₀‖) * (M * Real.exp (-γ * t) * ‖X₀‖) := h2
      _ = M ^ 2 * ‖X₀‖ ^ 2 * (Real.exp (-γ * t) * Real.exp (-γ * t)) := by ring
      _ = M ^ 2 * ‖X₀‖ ^ 2 * Real.exp (-(2 * γ) * t) := by rw [hexp]
  rw [energy_energySpaceToPhase_eq_half_norm_sq, energy_energySpaceToPhase_eq_half_norm_sq]
  linarith [hsq]

/-- **Theorem 2 (`main.tex:366-371`) — weak-solution form**: uniform exponential energy decay
`E(V(t)) ≤ M E(V₀) exp (-ω t)` on `[0, T]` for every weak solution `V` with `M, ω > 0`
independent of `T`, `V₀`, and `V`. -/
theorem energy_weakSolution_le_exp (P : PorousCoefficients) :
    ∃ M > 0, ∃ ω > 0, ∀ {T : ℝ}, 0 < T → ∀ {V₀ : PhaseSpaceH P.l} {V : ℝ → PhaseSpaceH P.l},
      IsWeakSolution P T V₀ V → ∀ t ∈ Icc 0 T,
        energy P (V t) ≤ M * energy P V₀ * Real.exp (-ω * t) := by
  obtain ⟨M, hM, ω, hω, hdec⟩ := energy_porousOrbit_le_exp P
  refine ⟨M, hM, ω, hω, fun {T} hT {V₀ V} hV t ht ↦ ?_⟩
  obtain ⟨X₀, hX₀⟩ := isCompatibleInitialData_of_isWeakSolution P hT hV
  have hVt : V t = energySpaceToPhase P (porousOrbit P X₀ t) :=
    eqOn_porousOrbit_of_isWeakSolution P hT (hX₀ ▸ hV) ht
  rw [hVt, ← hX₀]
  exact hdec X₀ ht.1

private lemma isStrongVariationalSolution_sub (P : PorousCoefficients)
    {u₁ v₁ u₂ v₂ : ℝ → BeamH20 P.l} {z₁ φ₁ w₁ z₂ φ₂ w₂ : ℝ → BeamH10 P.l}
    {z_t₁ z_t₂ : ℝ → BeamL2 P.l} {φ_t₁ φ_t₂ : ℝ → BeamH10 P.l} {w_t₁ w_t₂ : ℝ → BeamL2 P.l}
    (h₁ : IsStrongVariationalSolution P u₁ v₁ z₁ φ₁ w₁ z_t₁ φ_t₁ w_t₁)
    (h₂ : IsStrongVariationalSolution P u₂ v₂ z₂ φ₂ w₂ z_t₂ φ_t₂ w_t₂) :
    IsStrongVariationalSolution P (fun t ↦ u₁ t - u₂ t) (fun t ↦ v₁ t - v₂ t)
      (fun t ↦ z₁ t - z₂ t) (fun t ↦ φ₁ t - φ₂ t) (fun t ↦ w₁ t - w₂ t)
      (fun t ↦ z_t₁ t - z_t₂ t) (fun t ↦ φ_t₁ t - φ_t₂ t) (fun t ↦ w_t₁ t - w_t₂ t) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht u_bar ↦ ?_, fun t ht ↦ ?_, fun t ht φ_bar ↦ ?_, fun t ht w_bar ↦ ?_⟩
  · simp only [map_sub]; exact (h₁.hasDeriv_u t ht).sub (h₂.hasDeriv_u t ht)
  · simp only [map_sub]; exact (h₁.hasDeriv_v t ht).sub (h₂.hasDeriv_v t ht)
  · simp only [map_sub]; exact (h₁.hasDeriv_z t ht).sub (h₂.hasDeriv_z t ht)
  · exact (h₁.hasDeriv_φ t ht).sub (h₂.hasDeriv_φ t ht)
  · simp only [map_sub]; exact (h₁.hasDeriv_w t ht).sub (h₂.hasDeriv_w t ht)
  · simp only [map_sub, inner_sub_left]
    linear_combination (h₁.eq1 t ht u_bar) - (h₂.eq1 t ht u_bar)
  · simp only [map_sub, smul_sub]; rw [h₁.eq1_dt t ht, h₂.eq1_dt t ht]; abel
  · simp only [map_sub, inner_sub_left]
    linear_combination (h₁.eq2 t ht φ_bar) - (h₂.eq2 t ht φ_bar)
  · simp only [map_sub, inner_sub_left]
    linear_combination (h₁.eq3 t ht w_bar) - (h₂.eq3 t ht w_bar)

private lemma antitone_of_hasDerivWithinAt_nonpos_Ici {f d : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (d t) (Ici 0) t) (hd : ∀ t ≥ 0, d t ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact le_rfl
  exact antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s hs ↦ (hf s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ ((hf s (interior_Icc.subset hs).1.le).hasDerivAt
      (Ici_mem_nhds (interior_Icc.subset hs).1)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hds := (hf s (interior_Icc.subset hs).1.le).hasDerivAt
        (Ici_mem_nhds (interior_Icc.subset hs).1)
      change deriv f s ≤ 0
      rw [hds.deriv]
      exact hd s (interior_Icc.subset hs).1.le)
    ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le

/-- **Theorem 2 (`main.tex:366-371`) — unconditional strong-solution form**: uniform exponential
energy decay for every `IsStrongVariationalSolution` on `[0, ∞)` with constants `M, ω > 0`
independent of initial data and without any boundary-trace sign or wave-speed assumptions. -/
theorem energy_strongVariational_le_exp (P : PorousCoefficients) :
    ∃ M > 0, ∃ ω > 0, ∀ {u v : ℝ → BeamH20 P.l} {z φ w : ℝ → BeamH10 P.l}
      {z_t : ℝ → BeamL2 P.l} {φ_t : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l},
      IsStrongVariationalSolution P u v z φ w z_t φ_t w_t → ∀ t ≥ 0,
        energy P (strongPhaseTrajectory P u v z φ w t) ≤
          M * energy P (strongPhaseTrajectory P u v z φ w 0) * Real.exp (-ω * t) := by
  obtain ⟨M, hM, ω, hω, hdec⟩ := energy_porousOrbit_le_exp P
  refine ⟨M, hM, ω, hω, fun {u v z φ w z_t φ_t w_t} hsol t ht ↦ ?_⟩
  let X₀ : EnergySpace P := ⟨u 0, h20ToH10L P.l (v 0), h10ValL P.l (w 0)⟩
  obtain ⟨hz0, hφ0⟩ := (weakEq1_and_weakEq2Dist_iff_dae P (u 0) (h10ValL P.l (z 0)) (φ 0)
    (h10ValL P.l (w 0))).mp ⟨hsol.eq1 0 le_rfl, (weakEq2_iff_weakEq2Dist P _ _ _ _).mp
      (hsol.eq2 0 le_rfl)⟩
  have hX₀_phase : energySpaceToPhase P X₀ = strongPhaseTrajectory P u v z φ w 0 := by
    rw [energySpaceToPhase_apply, strongPhaseTrajectory_apply]
    exact congrArg₂ (·, ·) rfl (congrArg₂ (·, ·) rfl
      (congrArg₂ (·, ·) hz0.symm (congrArg₂ (·, ·) hφ0.symm rfl)))
  let gw : BeamL2 P.l := P.κ⁻¹ • (P.α • w_t 0 + P.d • h10GradL P.l (φ_t 0) +
    P.k • h10ValL P.l (w 0))
  have hw0_lap : ∀ w_bar : BeamH10 P.l,
      ⟪h10GradL P.l (w 0), h10GradL P.l w_bar⟫_ℝ = -⟪gw, h10ValL P.l w_bar⟫_ℝ := fun w_bar ↦ by
    have e3 := hsol.eq3 0 le_rfl w_bar
    simp only [gw, inner_smul_left, inner_add_left, RCLike.conj_to_real]
    have hinv : P.κ⁻¹ * (P.κ * ⟪h10GradL P.l (w 0), h10GradL P.l w_bar⟫_ℝ) =
        ⟪h10GradL P.l (w 0), h10GradL P.l w_bar⟫_ℝ := by field_simp [P.κ_pos.ne']
    rw [← hinv]; linear_combination P.κ⁻¹ * e3
  obtain ⟨W₀, ⟨hW₀_to, -⟩, -⟩ := exists_h20_of_weakLaplacian (w 0) gw hw0_lap
  have hX₀_mem : X₀ ∈ porousGeneratorDomain P :=
    ⟨⟨v 0, rfl⟩, ⟨z 0, hz0⟩, ⟨W₀, by rw [h20ValL_apply, hW₀_to]⟩⟩
  obtain ⟨u', v', z', φ', w', z_t', φ_t', w_t', hsol', -, htraj'⟩ :=
    exists_strongVariationalSolution_of_mem_domain P hX₀_mem
  have hdiff := isStrongVariationalSolution_sub P hsol hsol'
  have hanti := antitone_of_hasDerivWithinAt_nonpos_Ici
    (fun s hs ↦ hasDerivWithinAt_energy_of_strongVariational P hdiff hs)
    (fun s _ ↦ by
      have := P.κ_pos.le; have := P.k_pos.le
      nlinarith [sq_nonneg ‖h10GradL P.l (w s - w' s)‖, sq_nonneg ‖h10ValL P.l (w s - w' s)‖])
    ht
  have hsub_eq : ∀ s, strongPhaseTrajectory P (fun r ↦ u r - u' r) (fun r ↦ v r - v' r)
      (fun r ↦ z r - z' r) (fun r ↦ φ r - φ' r) (fun r ↦ w r - w' r) s =
      strongPhaseTrajectory P u v z φ w s - strongPhaseTrajectory P u' v' z' φ' w' s := fun s ↦ by
    simp only [strongPhaseTrajectory_apply, map_sub]; rfl
  have h0_eq : strongPhaseTrajectory P (fun r ↦ u r - u' r) (fun r ↦ v r - v' r)
      (fun r ↦ z r - z' r) (fun r ↦ φ r - φ' r) (fun r ↦ w r - w' r) 0 = 0 := by
    rw [hsub_eq 0, htraj' 0 le_rfl, porousOrbit_zero, hX₀_phase, sub_self]
  rw [h0_eq, energy_zero] at hanti
  have hEt0 : energy P (strongPhaseTrajectory P u v z φ w t -
      strongPhaseTrajectory P u' v' z' φ' w' t) = 0 :=
    le_antisymm (by simpa only [hsub_eq] using hanti) (energy_nonneg P _)
  have heq_t : strongPhaseTrajectory P u v z φ w t =
      energySpaceToPhase P (porousOrbit P X₀ t) := by
    rw [← htraj' t ht]; exact sub_eq_zero.mp ((energy_eq_zero_iff P _).mp hEt0)
  rw [heq_t, ← hX₀_phase]
  exact hdec X₀ ht

end Papers.arxiv_2205_04337
