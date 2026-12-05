module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12256.LocalStability
public import Papers.arxiv_2203_12256.Instability

import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Almost Global Asymptotic Stability and Decentralized Scalability (Theorem 3, Remark 1)

Formalization of Theorem 3 and Remark 1 (Section III.B) of A. Tayyebi and
F. Dörfler, *Hybrid Angle Control and Almost Global Stability of Non-synchronous Hybrid AC/DC
Power Grids* (`arXiv:2203.12256v1`), proved under standard Lean axioms:

1. **Almost global asymptotic stability on `StateManifold n m` and `FullState n m`**:
   `HybridGrid.IsAlmostGloballyAsymptoticallyStable`,
   `HybridGrid.almostGlobalAsymptoticStability_of_stabilityCond`,
   `HybridGrid.ae_tendsto_desiredEquilibrium_of_stabilityCond`,
   `HybridGrid.volume_pos_basin_desiredEquilibrium_of_stabilityCond`,
   `HybridGrid.almostGlobalAttractivity_fullState_of_stabilityCond`, and
   `HybridGrid.ae_tendsto_shiftAngle_liftedDesiredEquilibrium_of_stabilityCond`.
2. **Decentralized scalability, DC-network / timescale invariance, and gain tuning (Remark 1)**:
   `HybridGrid.refACVec_eq_of_local_eq`, `HybridGrid.DMin_eq_of_local_eq`,
   `HybridGrid.gammaMin_eq_of_local_eq`, `HybridGrid.hasStabilityCond_iff_of_local_eq`,
   `HybridGrid.withControlGains`, and `HybridGrid.exists_gamma_hasStabilityCond_of_DMin_lt_D`.
3. **Two-grid example**: `HybridGrid.sampleTwoGridBalanced_almostGlobalAsymptoticStability`
   on `sampleTwoGridBalanced` (`n = 2, m = 1`, $\omega_{\mathrm{r}} = (50, 60)$).

## Main declarations

* `HybridGrid.IsAlmostGloballyAsymptoticallyStable`,
  `HybridGrid.almostGlobalAsymptoticStability_of_stabilityCond`
* `HybridGrid.ae_tendsto_desiredEquilibrium_of_stabilityCond`,
  `HybridGrid.volume_pos_basin_desiredEquilibrium_of_stabilityCond`
* `HybridGrid.almostGlobalAttractivity_fullState_of_stabilityCond`,
  `HybridGrid.ae_tendsto_shiftAngle_liftedDesiredEquilibrium_of_stabilityCond`
* `HybridGrid.refACVec_eq_of_local_eq`, `HybridGrid.DMin_eq_of_local_eq`
* `HybridGrid.gammaMin_eq_of_local_eq`, `HybridGrid.hasStabilityCond_iff_of_local_eq`
* `HybridGrid.withControlGains`, `HybridGrid.exists_gamma_hasStabilityCond_of_DMin_lt_D`
* `HybridGrid.sampleTwoGridBalanced_almostGlobalAsymptoticStability`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`), Section III.B:
  - Theorem 3 (lines 673–675) and Remark 1 (lines 678–681).
-/

public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Matrix

namespace Papers.arxiv_2203_12256

open scoped Papers.arxiv_2203_12256

namespace HybridGrid

section AlmostGlobalAsymptoticStability

variable {n m : ℕ} (p : HybridGrid n m)

/-- **Almost global asymptotic stability (AGAS)** of the closed-loop hybrid AC/DC power grid with
respect to `p.desiredEquilibrium` on `StateManifold n m`: membership in `p.equilibriumSet`, global
forward existence on `[0, ∞)` from every lift of every manifold state, Lyapunov stability of
`p.desiredEquilibrium`, and measure-zero failure set for asymptotic convergence on
`StateManifold n m`. -/
def IsAlmostGloballyAsymptoticallyStable : Prop :=
  p.desiredEquilibrium ∈ p.equilibriumSet ∧
  (∀ z₀ : StateManifold n m, ∀ x₀ : FullState n m, projectState x₀ = z₀ →
    ∃ γ : ℝ → FullState n m,
      γ 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (p.vectorField (γ t)) t) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ z₀ : StateManifold n m, dist z₀ p.desiredEquilibrium < δ →
    ∀ γ : ℝ → FullState n m, IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
      projectState (γ 0) = z₀ →
      ∀ t ∈ Ici (0 : ℝ), dist (projectState (γ t)) p.desiredEquilibrium < ε) ∧
  (volume : Measure (StateManifold n m))
    {z₀ : StateManifold n m | ¬ ∀ γ : ℝ → FullState n m,
      IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → projectState (γ 0) = z₀ →
      Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium)} = 0

lemma isAlmostGloballyAsymptoticallyStable_def :
    p.IsAlmostGloballyAsymptoticallyStable =
      (p.desiredEquilibrium ∈ p.equilibriumSet ∧
      (∀ z₀ : StateManifold n m, ∀ x₀ : FullState n m, projectState x₀ = z₀ →
        ∃ γ : ℝ → FullState n m,
          γ 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (p.vectorField (γ t)) t) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z₀ : StateManifold n m, dist z₀ p.desiredEquilibrium < δ →
        ∀ γ : ℝ → FullState n m, IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
          projectState (γ 0) = z₀ →
          ∀ t ∈ Ici (0 : ℝ), dist (projectState (γ t)) p.desiredEquilibrium < ε) ∧
      (volume : Measure (StateManifold n m))
        {z₀ : StateManifold n m | ¬ ∀ γ : ℝ → FullState n m,
          IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → projectState (γ 0) = z₀ →
          Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium)} = 0) := by rfl

@[simp, grind =] lemma isAlmostGloballyAsymptoticallyStable_iff :
    p.IsAlmostGloballyAsymptoticallyStable ↔
      p.desiredEquilibrium ∈ p.equilibriumSet ∧
      (∀ z₀ : StateManifold n m, ∀ x₀ : FullState n m, projectState x₀ = z₀ →
        ∃ γ : ℝ → FullState n m,
          γ 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (p.vectorField (γ t)) t) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z₀ : StateManifold n m, dist z₀ p.desiredEquilibrium < δ →
        ∀ γ : ℝ → FullState n m, IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
          projectState (γ 0) = z₀ →
          ∀ t ∈ Ici (0 : ℝ), dist (projectState (γ t)) p.desiredEquilibrium < ε) ∧
      (volume : Measure (StateManifold n m))
        {z₀ : StateManifold n m | ¬ ∀ γ : ℝ → FullState n m,
          IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → projectState (γ 0) = z₀ →
          Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium)} = 0 := by rfl

/-- **Almost global asymptotic stability of the desired equilibrium (`StateManifold n m`)**:
if `p.IsRegulated` and `p.HasStabilityCond` hold, then the closed-loop hybrid AC/DC grid is
almost globally asymptotically stable with respect to `p.desiredEquilibrium`. -/
theorem almostGlobalAsymptoticStability_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    p.IsAlmostGloballyAsymptoticallyStable := by
  refine ⟨p.desiredEquilibrium_mem_equilibriumSet,
    fun z₀ ↦ (p.globalAttractivity_stateManifold_of_stabilityCond hreg hstab z₀).1,
    p.localStability_desiredEquilibrium_of_stabilityCond hreg hstab, ?_⟩
  refine measure_mono_null (fun z₀ hz₀ ↦ ?_)
    (p.measure_union_undesiredEquilibriumSet_basins_eq_zero hreg hstab)
  rw [mem_ofPred_eq] at hz₀; push Not at hz₀
  obtain ⟨γ, hγ, hproj0, hnot_tend⟩ := hz₀
  obtain ⟨zStar, hzStar, htend⟩ :=
    (p.globalAttractivity_stateManifold_of_stabilityCond hreg hstab z₀).2 γ hγ hproj0
  have hne : zStar ≠ p.desiredEquilibrium := fun heq ↦ hnot_tend (heq ▸ htend)
  exact ⟨zStar, p.mem_undesiredEquilibriumSet_iff.mpr ⟨hzStar, hne⟩, γ, hγ, hproj0, htend⟩

/-- Almost-everywhere formulation of almost global attractivity on `StateManifold n m`: under
`p.IsRegulated` and `p.HasStabilityCond`, for `volume`-almost every `z₀ : StateManifold n m`,
every forward integral curve starting at any lift of `z₀` projects asymptotically to
`p.desiredEquilibrium`. -/
theorem ae_tendsto_desiredEquilibrium_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    ∀ᵐ z₀ : StateManifold n m ∂volume, ∀ γ : ℝ → FullState n m,
      IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → projectState (γ 0) = z₀ →
      Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium) :=
  ae_iff.mpr (p.almostGlobalAsymptoticStability_of_stabilityCond hreg hstab).2.2.2

/-- Non-degeneracy of product Haar-Lebesgue volume on `StateManifold n m`: under `p.IsRegulated`
and `p.HasStabilityCond`, the global region of attraction of `p.desiredEquilibrium` has strictly
positive volume. -/
theorem volume_pos_basin_desiredEquilibrium_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    0 < (volume : Measure (StateManifold n m))
      {z₀ : StateManifold n m | ∀ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → projectState (γ 0) = z₀ →
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium)} := by
  obtain ⟨-, -, δ, hδ_pos, hattr⟩ :=
    p.localAsymptoticStability_desiredEquilibrium_of_stabilityCond hreg hstab
  have hsub : ball p.desiredEquilibrium δ ⊆
      {z₀ : StateManifold n m | ∀ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → projectState (γ 0) = z₀ →
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium)} :=
    fun z₀ hz₀ γ hγ hproj0 ↦ hattr z₀ (mem_ball.mp hz₀) γ hγ hproj0
  exact (isOpen_ball.measure_pos volume ⟨p.desiredEquilibrium, mem_ball_self hδ_pos⟩).trans_le
    (measure_mono hsub)

private noncomputable def liftedEqAt (k : Fin n → ℤ) : FullState n m :=
  toFullState (fun j ↦ p.deltaR j + (k j : ℝ) * (2 * Real.pi)) p.refNonAngleEq

private lemma liftedEqAt_mem_liftedEquilibriumSet (k : Fin n → ℤ) :
    p.liftedEqAt k ∈ p.liftedEquilibriumSet :=
  ⟨fun j ↦ ⟨k j, rfl⟩, nonAnglePart_toFullState _ _⟩

/-- **Almost global attractivity on the lifted Euclidean state space `FullState n m`**:
under `p.IsRegulated` and `p.HasStabilityCond`, outside a set of Lebesgue measure zero in
`FullState n m`, every forward integral curve converges pointwise to a `4π`-lattice translate
`shiftAngle q p.liftedDesiredEquilibrium` of the lifted desired equilibrium. -/
theorem almostGlobalAttractivity_fullState_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    (volume : Measure (FullState n m))
      {x₀ : FullState n m | ¬ ∀ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → γ 0 = x₀ →
        ∃ q : Fin n → ℤ,
          Tendsto γ atTop (𝓝 (shiftAngle q p.liftedDesiredEquilibrium))} = 0 := by
  classical
  let basinAt : (Fin n → ℤ) → Set (FullState n m) := fun k ↦
    if projectState (p.liftedEqAt k) ∈ p.undesiredEquilibriumSet then
      {x₀ : FullState n m | ∃ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
        γ 0 = x₀ ∧ Tendsto γ atTop (𝓝 (p.liftedEqAt k))}
    else ∅
  have hcover :
      {x₀ : FullState n m | ¬ ∀ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → γ 0 = x₀ →
        ∃ q : Fin n → ℤ,
          Tendsto γ atTop (𝓝 (shiftAngle q p.liftedDesiredEquilibrium))} ⊆
        ⋃ k : Fin n → ℤ, basinAt k := by
    intro x₀ hx₀; rw [mem_ofPred_eq] at hx₀; push Not at hx₀
    obtain ⟨γ, hγ, hγ0, hnot_shift⟩ := hx₀
    obtain ⟨xStar, hxStar, htend⟩ :=
      p.exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond hreg hstab hγ
    choose k hk using hxStar.1
    have hxStar_eq : xStar = p.liftedEqAt k := by
      ext idx; rcases idx with j | idx
      · rw [← deltaOf_eq, hk j]; rfl
      · exact congrFun (congrArg WithLp.ofLp hxStar.2) idx
    have hu : projectState (p.liftedEqAt k) ∈ p.undesiredEquilibriumSet := by
      rw [← hxStar_eq, p.mem_undesiredEquilibriumSet_iff]
      refine ⟨(p.projectState_mem_equilibriumSet_iff xStar).mpr hxStar, fun hproj_des ↦ ?_⟩
      rw [← p.projectState_liftedDesiredEquilibrium, projectState_eq_iff_exists_shiftAngle]
        at hproj_des
      obtain ⟨q, hq⟩ := hproj_des
      exact hnot_shift q (hq ▸ htend)
    refine mem_iUnion.mpr ⟨k, ?_⟩
    dsimp only [basinAt]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    exact ⟨γ, hγ, hγ0, hxStar_eq ▸ htend⟩
  refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  dsimp only [basinAt]; split_ifs with hu
  · exact p.measure_stableSet_eq_zero_of_mem_liftedUndesired hreg hstab
      (p.liftedEqAt_mem_liftedEquilibriumSet k) hu
  · exact measure_empty

/-- Almost-everywhere formulation of lifted almost global attractivity on `FullState n m`. -/
theorem ae_tendsto_shiftAngle_liftedDesiredEquilibrium_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    ∀ᵐ x₀ : FullState n m ∂volume, ∀ γ : ℝ → FullState n m,
      IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) → γ 0 = x₀ →
      ∃ q : Fin n → ℤ, Tendsto γ atTop (𝓝 (shiftAngle q p.liftedDesiredEquilibrium)) :=
  ae_iff.mpr (p.almostGlobalAttractivity_fullState_of_stabilityCond hreg hstab)

end AlmostGlobalAsymptoticStability

section Decentralization

/-- **Local invariance of the steady-state AC solution `refACVec j`**: between
`p₁ : HybridGrid n m₁` and `p₂ : HybridGrid n m₂` (even with distinct DC line counts `m₁, m₂`), the
equilibrium AC vector at converter `j` depends solely on converter `j`'s local AC and modulation
parameters `(omegaR j, b j, Lg j, Rg j, vDcR j, mu j, L j, R j, C j, G j, deltaR j)`. -/
theorem refACVec_eq_of_local_eq {n m₁ m₂ : ℕ}
    (p₁ : HybridGrid n m₁) (p₂ : HybridGrid n m₂) (j : Fin n)
    (homegaR : p₁.omegaR j = p₂.omegaR j) (hb : p₁.b j = p₂.b j)
    (hLg : p₁.Lg j = p₂.Lg j) (hRg : p₁.Rg j = p₂.Rg j)
    (hvDcR : p₁.vDcR j = p₂.vDcR j) (hmu : p₁.mu j = p₂.mu j)
    (hL : p₁.L j = p₂.L j) (hR : p₁.R j = p₂.R j) (hC : p₁.C j = p₂.C j) (hG : p₁.G j = p₂.G j)
    (hdeltaR : p₁.deltaR j = p₂.deltaR j) :
    p₁.refACVec j = p₂.refACVec j := by
  have hmat : p₁.acLinearMatrix j (p₁.omegaR j) = p₂.acLinearMatrix j (p₂.omegaR j) := by
    ext r c; simp only [acLinearMatrix_apply, homegaR, hL, hR, hC, hG, hLg, hRg]
  have hrhs : p₁.acRhs j (p₁.deltaR j) = p₂.acRhs j (p₂.deltaR j) := by
    ext ⟨r, a⟩
    fin_cases r
    · simp only [Fin.zero_eta, acRhs_zero, modVec_apply, hmu, hdeltaR, hvDcR]
    · simp only [Fin.mk_one, acRhs_one]
    · fin_cases a <;>
        simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, acRhs_two, psiVec_zero, psiVec_one,
          hb, homegaR]
  refine p₁.refACVec_eq_of_mulVec j ?_
  rw [hmat, hrhs, p₂.acLinearMatrix_mulVec_refACVec j]

/-- **Decentralized invariance of `DMin j`**: `DMin j` depends only on converter `j`'s local
steady-state AC parameters and is independent of DC network topology (`m₁, m₂`, `B`, `Rdc`, `Ldc`),
DC source parameters (`tauDc`, `kappaDc`, `iDcR`), capacitances/inertias (`Cdc`, `J`),
turbine/governor parameters (`tauG`, `kappaG`, `Tr`), COI dampings (`Df`, `Dd`), DC conductances
(`Gdc`), HAC gains (`eta`, `gamma`), and all parameters of converters `i ≠ j`. -/
theorem DMin_eq_of_local_eq {n m₁ m₂ : ℕ}
    (p₁ : HybridGrid n m₁) (p₂ : HybridGrid n m₂) (j : Fin n)
    (homegaR : p₁.omegaR j = p₂.omegaR j) (hb : p₁.b j = p₂.b j)
    (hLg : p₁.Lg j = p₂.Lg j) (hRg : p₁.Rg j = p₂.Rg j)
    (hvDcR : p₁.vDcR j = p₂.vDcR j) (hmu : p₁.mu j = p₂.mu j)
    (hL : p₁.L j = p₂.L j) (hR : p₁.R j = p₂.R j) (hC : p₁.C j = p₂.C j) (hG : p₁.G j = p₂.G j)
    (hdeltaR : p₁.deltaR j = p₂.deltaR j) :
    p₁.DMin j = p₂.DMin j := by
  have href := refACVec_eq_of_local_eq p₁ p₂ j homegaR hb hLg hRg hvDcR hmu hL hR hC hG hdeltaR
  have hi : p₁.iStar j = p₂.iStar j := funext fun a ↦ by simp only [iStar_apply, href]
  have hv : p₁.vStar j = p₂.vStar j := funext fun a ↦ by simp only [vStar_apply, href]
  have hig : p₁.iGridStar j = p₂.iGridStar j := funext fun a ↦ by simp only [iGridStar_apply, href]
  rw [p₁.DMin_def, p₂.DMin_def, hL, hR, hC, hG, hLg, hRg, hi, hv, hig]

/-- **Decentralized invariance of `gammaMin j`**: `gammaMin j` depends only on converter `j`'s local
parameters `(Df j, Dd j, omegaR j, b j, Lg j, Rg j, vDcR j, Gdc j, mu j, L j, R j, C j, G j,
eta j, deltaR j)` and is independent of DC network interconnections (`m₁, m₂`, `B`, `Rdc`, `Ldc`),
DC source controls (`tauDc`, `kappaDc`, `iDcR`), timescale constants (`Cdc`, `J`, `tauG`,
`kappaG`), torque references (`Tr`), angle gains (`gamma`), and all parameters of converters
`i ≠ j`. -/
theorem gammaMin_eq_of_local_eq {n m₁ m₂ : ℕ}
    (p₁ : HybridGrid n m₁) (p₂ : HybridGrid n m₂) (j : Fin n)
    (hDf : p₁.Df j = p₂.Df j) (hDd : p₁.Dd j = p₂.Dd j)
    (homegaR : p₁.omegaR j = p₂.omegaR j) (hb : p₁.b j = p₂.b j)
    (hLg : p₁.Lg j = p₂.Lg j) (hRg : p₁.Rg j = p₂.Rg j)
    (hvDcR : p₁.vDcR j = p₂.vDcR j) (hGdc : p₁.Gdc j = p₂.Gdc j)
    (hmu : p₁.mu j = p₂.mu j) (hL : p₁.L j = p₂.L j) (hR : p₁.R j = p₂.R j)
    (hC : p₁.C j = p₂.C j) (hG : p₁.G j = p₂.G j) (heta : p₁.eta j = p₂.eta j)
    (hdeltaR : p₁.deltaR j = p₂.deltaR j) :
    p₁.gammaMin j = p₂.gammaMin j := by
  have href := refACVec_eq_of_local_eq p₁ p₂ j homegaR hb hLg hRg hvDcR hmu hL hR hC hG hdeltaR
  have hDMin := DMin_eq_of_local_eq p₁ p₂ j homegaR hb hLg hRg hvDcR hmu hL hR hC hG hdeltaR
  have hi : p₁.iStar j = p₂.iStar j := funext fun a ↦ by simp only [iStar_apply, href]
  have hD : p₁.D j = p₂.D j := by rw [p₁.D_def, p₂.D_def, hDf, hDd]
  rw [p₁.gammaMin_def, p₂.gammaMin_def, heta, hmu, hi, hGdc, hvDcR, hR, hD, hDMin]

/-- **Decentralized scalability and DC-network / timescale invariance of `HasStabilityCond`**:
two hybrid AC/DC power grids `p₁ : HybridGrid n m₁` and `p₂ : HybridGrid n m₂` sharing the same
per-converter steady-state AC and HAC parameters
`(Df, Dd, omegaR, b, Lg, Rg, vDcR, Gdc, mu, L, R, C, G, eta, gamma, deltaR)` satisfy
`p₁.HasStabilityCond ↔ p₂.HasStabilityCond`, regardless of DC network topology (`m₁, m₂`, `B`,
`Rdc`, `Ldc`), DC source parameters (`tauDc`, `kappaDc`, `iDcR`), DC-link capacitances (`Cdc`),
COI inertias (`J`), or turbine/governor parameters (`tauG`, `kappaG`, `Tr`). -/
theorem hasStabilityCond_iff_of_local_eq {n m₁ m₂ : ℕ}
    (p₁ : HybridGrid n m₁) (p₂ : HybridGrid n m₂)
    (hDf : p₁.Df = p₂.Df) (hDd : p₁.Dd = p₂.Dd)
    (homegaR : p₁.omegaR = p₂.omegaR) (hb : p₁.b = p₂.b)
    (hLg : p₁.Lg = p₂.Lg) (hRg : p₁.Rg = p₂.Rg)
    (hvDcR : p₁.vDcR = p₂.vDcR) (hGdc : p₁.Gdc = p₂.Gdc)
    (hmu : p₁.mu = p₂.mu) (hL : p₁.L = p₂.L) (hR : p₁.R = p₂.R)
    (hC : p₁.C = p₂.C) (hG : p₁.G = p₂.G) (heta : p₁.eta = p₂.eta)
    (hgamma : p₁.gamma = p₂.gamma) (hdeltaR : p₁.deltaR = p₂.deltaR) :
    p₁.HasStabilityCond ↔ p₂.HasStabilityCond := by
  simp only [hasStabilityCond_iff]
  refine forall_congr' fun j ↦ ?_
  have hDMin := DMin_eq_of_local_eq p₁ p₂ j (congrFun homegaR j) (congrFun hb j)
    (congrFun hLg j) (congrFun hRg j) (congrFun hvDcR j) (congrFun hmu j)
    (congrFun hL j) (congrFun hR j) (congrFun hC j) (congrFun hG j) (congrFun hdeltaR j)
  have hgamMin := gammaMin_eq_of_local_eq p₁ p₂ j (congrFun hDf j) (congrFun hDd j)
    (congrFun homegaR j) (congrFun hb j) (congrFun hLg j) (congrFun hRg j)
    (congrFun hvDcR j) (congrFun hGdc j) (congrFun hmu j) (congrFun hL j)
    (congrFun hR j) (congrFun hC j) (congrFun hG j) (congrFun heta j) (congrFun hdeltaR j)
  have hD : p₁.D j = p₂.D j := by rw [p₁.D_def, p₂.D_def, congrFun hDf j, congrFun hDd j]
  rw [hDMin, hD, hgamMin, congrFun hgamma j]

end Decentralization

section ControlGainTuning

variable {n m : ℕ} (p : HybridGrid n m) (eta : Fin n → ℝ) (heta : ∀ j, 0 < eta j)
  (gamma : Fin n → ℝ) (hgamma : ∀ j, 0 < gamma j)

/-- Reassign the HAC control gains `(eta, gamma)` of a hybrid AC/DC grid `p` while keeping all
physical network parameters and steady-state references unchanged. -/
def withControlGains : HybridGrid n m :=
  { p with eta := eta, heta := heta, gamma := gamma, hgamma := hgamma }

lemma withControlGains_def :
    p.withControlGains eta heta gamma hgamma =
      { p with eta := eta, heta := heta, gamma := gamma, hgamma := hgamma } := by rfl

@[simp] lemma withControlGains_eta :
    (p.withControlGains eta heta gamma hgamma).eta = eta := by rfl

@[simp] lemma withControlGains_gamma :
    (p.withControlGains eta heta gamma hgamma).gamma = gamma := by rfl

@[simp] lemma withControlGains_D (j : Fin n) :
    (p.withControlGains eta heta gamma hgamma).D j = p.D j := by rw [D_def, D_def]; rfl

@[simp] lemma withControlGains_refACVec (j : Fin n) :
    (p.withControlGains eta heta gamma hgamma).refACVec j = p.refACVec j :=
  refACVec_eq_of_local_eq _ p j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

@[simp] lemma withControlGains_DMin (j : Fin n) :
    (p.withControlGains eta heta gamma hgamma).DMin j = p.DMin j :=
  DMin_eq_of_local_eq _ p j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Changing HAC control gains `(eta, gamma)` preserves Assumption 1 (`IsRegulated`). -/
theorem withControlGains_isRegulated_iff :
    (p.withControlGains eta heta gamma hgamma).IsRegulated ↔ p.IsRegulated := by
  simp only [isRegulated_iff, withControlGains_refACVec]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)
  · have hmod : modVec (p.withControlGains eta heta gamma hgamma) j
        ((p.withControlGains eta heta gamma hgamma).deltaR j) = modVec p j (p.deltaR j) := by
      ext a; simp only [modVec_apply]; rfl
    rw [hmod]; rfl
  · have hpsi : psiVec (p.withControlGains eta heta gamma hgamma) j = psiVec p j := by
      ext a; fin_cases a
      · simp only [Fin.zero_eta, psiVec_zero]; rfl
      · simp only [Fin.mk_one, psiVec_one]
    rw [hpsi]; rfl

end ControlGainTuning

/-- **Control-gain realizability of `HasStabilityCond`**: whenever `∀ j, p.DMin j < p.D j`, for
every choice of positive DC-voltage control gains `eta`, there exist positive ILC angle damping
gains `gamma` such that `(p.withControlGains eta heta gamma hgamma).HasStabilityCond` holds. -/
theorem exists_gamma_hasStabilityCond_of_DMin_lt_D {n m : ℕ} (p : HybridGrid n m)
    (hD : ∀ j : Fin n, p.DMin j < p.D j)
    (eta : Fin n → ℝ) (heta : ∀ j : Fin n, 0 < eta j) :
    ∃ (gamma : Fin n → ℝ) (hgamma : ∀ j : Fin n, 0 < gamma j),
      (p.withControlGains eta heta gamma hgamma).HasStabilityCond := by
  let pEta : HybridGrid n m := p.withControlGains eta heta (fun _ ↦ 1) (fun _ ↦ one_pos)
  have hD_eta : ∀ j : Fin n, pEta.DMin j < pEta.D j := fun j ↦ by
    simpa only [pEta, withControlGains_DMin, withControlGains_D] using hD j
  let gamma : Fin n → ℝ := fun j ↦ pEta.gammaMin j + 1
  have hgamma : ∀ j : Fin n, 0 < gamma j := fun j ↦
    add_pos (pEta.gammaMin_pos j (hD_eta j)) one_pos
  refine ⟨gamma, hgamma, ?_⟩
  rw [hasStabilityCond_iff]
  intro j
  have hgam_eq : (p.withControlGains eta heta gamma hgamma).gammaMin j = pEta.gammaMin j :=
    gammaMin_eq_of_local_eq _ pEta j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨by simpa only [withControlGains_DMin, withControlGains_D] using hD j, ?_⟩
  rw [hgam_eq, withControlGains_gamma]
  exact lt_add_one (pEta.gammaMin j)

section SampleWitness

/-- Theorem 3 instantiated on `sampleTwoGridBalanced` (`n = 2, m = 1`, `ω_r = (50, 60)`):
the balanced non-synchronous two-grid hybrid AC/DC system is almost globally asymptotically stable
on `StateManifold 2 1` with strictly positive-volume region of attraction, and almost globally
attractive up to `4π`-shifts on `FullState 2 1`. -/
theorem sampleTwoGridBalanced_almostGlobalAsymptoticStability :
    sampleTwoGridBalanced.IsAlmostGloballyAsymptoticallyStable ∧
    0 < (volume : Measure (StateManifold 2 1))
      {z₀ : StateManifold 2 1 | ∀ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) →
        projectState (γ 0) = z₀ →
        Tendsto (fun t ↦ projectState (γ t)) atTop
          (𝓝 sampleTwoGridBalanced.desiredEquilibrium)} ∧
    (volume : Measure (FullState 2 1))
      {x₀ : FullState 2 1 | ¬ ∀ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) →
        γ 0 = x₀ →
        ∃ q : Fin 2 → ℤ,
          Tendsto γ atTop
            (𝓝 (shiftAngle q sampleTwoGridBalanced.liftedDesiredEquilibrium))} = 0 :=
  ⟨sampleTwoGridBalanced.almostGlobalAsymptoticStability_of_stabilityCond
      sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond,
    sampleTwoGridBalanced.volume_pos_basin_desiredEquilibrium_of_stabilityCond
      sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond,
    sampleTwoGridBalanced.almostGlobalAttractivity_fullState_of_stabilityCond
      sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond⟩

end SampleWitness

end HybridGrid

end Papers.arxiv_2203_12256
