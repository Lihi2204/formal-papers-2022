module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Compactness
public import Papers.arxiv_2206_02174.Stability.Conservation

/-!
# Section 6 & Section 1.3: Nonlinear Orbital Stability of the QGSW Lamb Dipoles

Proves Section 6 (`\label{sect5}`), Theorem `6.1` (`\label{lm5.1}`, orbital stability of the
variational maximizer set `maximizerSet μ ν lam`) and Section 1.3, Theorem `1.2` (`\label{thm1.4}`,
nonlinear orbital stability of the translating QGSW Lamb dipole family `lambVorticity lam W`),
together with an intended-domain joint non-vacuity verification on `translatingLambDipole lam W`,
from Shanfa Lai, Guolin Qin, and Weicheng Zhan (`main.tex`,
`arXiv:2206.02174v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».theorem_6_1_orbital_stability_maximizerSet`: Theorem `6.1`
  (`\label{lm5.1}`), orbital stability of `maximizerSet μ ν lam` for `1 < lam`, `0 < μ`, and
  `thresholdNu lam μ ≤ ν` (noting that display `(6.1)` / `\label{5.2}` in `main.tex` line 1353
  writes `\le \delta` as a typographical slip for `\le \varepsilon`, confirmed by proof lines
  1358–1365 and Theorem `1.2`).
* `Papers.«arxiv-2206.02174».theorem_1_2_lambDipole_orbital_stability`: Theorem `1.2`
  (`\label{thm1.4}`), nonlinear orbital stability of the QGSW Lamb dipole `lambVorticity lam W` for
  all `1 < lam` and `0 < W`.
* `Papers.«arxiv-2206.02174».lambDipole_satisfies_theorem_1_2_hypotheses`: intended-domain joint
  non-vacuity check instantiating every hypothesis of `theorem_1_2_lambDipole_orbital_stability` on
  `lambVorticity lam W` and `translatingLambDipole lam W`.

## Totalization guard

* Because `orbitalNorm` converts `eLpNorm (fun x ↦ x 1 * (ζ₀ x - ω x)) 1` from `ℝ≥0∞` to `ℝ` via
  `.toReal` (where `(∞ : ℝ≥0∞).toReal = 0`), Theorems `6.1` and `1.2` include the explicit
  finiteness guard `IntegrableOn (fun x ↦ x 1 * ζ₀ x) PDE.upperHalfPlane volume` matching the
  finite weighted norm hypothesis `‖x₂ (ζ₀ - ω)‖_{L¹(Π)} ≤ δ` (`eLpNorm_impulse_sub_lt_top`).

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`):
  - Section 1.3, Theorem `1.2` (`\label{thm1.4}`, lines 488–498):
    `theorem_1_2_lambDipole_orbital_stability`, `lambDipole_satisfies_theorem_1_2_hypotheses`.
  - Section 6 (`\label{sect5}`), Theorem `6.1` (`\label{lm5.1}`, equations `(6.1)`–`(6.2)` /
    `\label{5.2}`–`\label{5.3}`, lines 1346–1388): `theorem_6_1_orbital_stability_maximizerSet`.

## Formalization notes

* None beyond the typographical `\le \delta` for `\le \varepsilon` in display `(6.1)`
  (`\label{5.2}`) of Theorem `6.1` (`main.tex` line 1353), which is immediately clarified as
  `\varepsilon` by the proof on lines 1358–1365 (`\varepsilon_0 > 0`) and by Theorem `1.2`
  (`main.tex` line 495).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Orbital stability of the variational maximizer set `maximizerSet μ ν lam`: let `1 < lam`,
`0 < μ`, and `thresholdNu lam μ ≤ ν`. For every `ε > 0`, there exists `δ > 0` such that for any
a.e. nonnegative initial vorticity `ζ₀ ∈ L¹(Π) ∩ L²(Π)` with integrable `x₂`-impulse density
satisfying `orbitalDistMaximizers μ ν lam ζ₀ ≤ δ`, every `L²`-regular QGSW solution `ζ` with
initial data `oddExtendSecond ζ₀` satisfies `orbitalDistMaximizers μ ν lam (ζ t) ≤ ε` for all
`t ≥ 0`. -/
theorem theorem_6_1_orbital_stability_maximizerSet
    {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ) (hν : thresholdNu lam μ ≤ ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ζ₀ : E2 → ℝ) (ζ : ℝ → E2 → ℝ),
      (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ζ₀ x) →
      MemLp ζ₀ 1 (volume.restrict PDE.upperHalfPlane) →
      MemLp ζ₀ 2 (volume.restrict PDE.upperHalfPlane) →
      IntegrableOn (fun x ↦ x 1 * ζ₀ x) PDE.upperHalfPlane volume →
      orbitalDistMaximizers μ ν lam ζ₀ ≤ δ →
      IsLpRegularSolution 2 (oddExtendSecond ζ₀) ζ →
      ∀ t ≥ 0, orbitalDistMaximizers μ ν lam (ζ t) ≤ ε := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hν_pos : 0 < ν := (thresholdNu_pos hlam hμ).trans_le hν
  by_contra h_not
  push Not at h_not
  have hex : ∀ n : ℕ, ∃ (ζ₀ : E2 → ℝ) (ζ : ℝ → E2 → ℝ) (t : ℝ),
      (∀ᵐ x ∂μU, 0 ≤ ζ₀ x) ∧
      MemLp ζ₀ 1 μU ∧
      MemLp ζ₀ 2 μU ∧
      IntegrableOn (fun x ↦ x 1 * ζ₀ x) PDE.upperHalfPlane volume ∧
      orbitalDistMaximizers μ ν lam ζ₀ ≤ 1 / ((n : ℝ) + 1) ∧
      IsLpRegularSolution 2 (oddExtendSecond ζ₀) ζ ∧
      0 ≤ t ∧
      ε < orbitalDistMaximizers μ ν lam (ζ t) := fun n ↦ by
    obtain ⟨ζ₀, ζ, hnn, h1, h2, himp, hdist, hsol, t, ht, hgt⟩ :=
      h_not (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ζ₀, ζ, t, hnn, h1, h2, himp, hdist, hsol, ht, hgt⟩
  choose ζ₀_seq ζ_seq t_seq hζ₀_nn hζ₀1 hζ₀2 hζ₀_imp hdist0 hsol ht_nn hbad using hex
  have hex_ω : ∀ n : ℕ, ∃ ω ∈ maximizerSet μ ν lam,
      orbitalNorm (ζ₀_seq n - ω) < 2 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨ω, hω, hlt⟩ :=
      exists_maximizer_orbitalNorm_lt_of_orbitalDistMaximizers_le hlam hμ hν_pos (hdist0 n)
        (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨ω, hω, by ring_nf at hlt ⊢; exact hlt⟩
  choose ω_seq hω_mem horb_lt using hex_ω
  have htend_two_div : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds (x := (2 : ℝ)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_orb : Tendsto (fun n ↦ orbitalNorm (ζ₀_seq n - ω_seq n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ orbitalNorm_nonneg _) (fun n ↦ (horb_lt n).le) htend_two_div
  obtain ⟨hmass0, hmass_ev, ⟨C, -, hL2_0⟩, himp0, hE0⟩ :=
    tendsto_invariants_of_orbitalNorm_tendsto_zero hlam hμ hν hζ₀1 hζ₀2 hζ₀_imp hω_mem htend_orb
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hmass_ev
  let g : ℕ → E2 → ℝ := fun m ↦ ζ_seq (m + N₀) (t_seq (m + N₀))
  have hcons := fun m : ℕ ↦
    isLpRegularSolution_two_halfPlane_conservation
      (hζ₀_nn (m + N₀)) (hζ₀1 (m + N₀)) (hζ₀2 (m + N₀)) (hζ₀_imp (m + N₀))
      (hsol (m + N₀)) (ht_nn (m + N₀))
  have hg_nn : ∀ m, ∀ᵐ x ∂μU, 0 ≤ g m x := fun m ↦ (hcons m).1
  have hg_lp : ∀ m, MemLp (g m) 1 μU ∧ MemLp (g m) 2 μU := fun m ↦ (hcons m).2.2.1
  have hg_imp : ∀ m, IntegrableOn (fun x ↦ x 1 * g m x) PDE.upperHalfPlane volume :=
    fun m ↦ (hcons m).2.2.2.1
  have hg_mass_eq : ∀ m, (∫ x in PDE.upperHalfPlane, g m x) =
      ∫ x in PDE.upperHalfPlane, ζ₀_seq (m + N₀) x := fun m ↦ (hcons m).2.2.2.2.1
  have hg_mass_le : ∀ m, (∫ x in PDE.upperHalfPlane, g m x) ≤ ν := fun m ↦
    (hg_mass_eq m).trans_le (hN₀ (m + N₀) (Nat.le_add_left N₀ m))
  have hg_l2 : ∀ m, (eLpNorm (g m) 2 μU).toReal ≤ C := fun m ↦ by
    rw [(hcons m).2.2.2.2.2.2.1]
    exact hL2_0 (m + N₀)
  have hshift_atTop : Tendsto (fun m : ℕ ↦ m + N₀) atTop atTop :=
    tendsto_add_atTop_nat N₀
  have hg_imp_tend : Tendsto (fun m ↦ impulseHalfPlane (g m)) atTop (𝓝 μ) :=
    (himp0.comp hshift_atTop).congr fun m ↦ ((hcons m).2.2.2.2.2.2.2.1).symm
  have hg_E_tend : Tendsto (fun m ↦ qgswEnergy lam (g m)) atTop (𝓝 (supEnergy μ ν lam)) :=
    (hE0.comp hshift_atTop).congr fun m ↦ ((hcons m).2.2.2.2.2.2.2.2 lam).symm
  obtain ⟨ωLim, hωLim, φ, hφ, c, hlp2, hwlp1, -, -⟩ :=
    theorem_5_1_maximizing_sequence_compactness hlam hμ hν
      hg_nn hg_lp hg_imp hg_mass_le hg_l2 hg_imp_tend hg_E_tend
  let f : ℕ → E2 → ℝ := fun k ↦ horizTranslate (c k) (g (φ k))
  have hf_nn : ∀ k, ∀ᵐ x ∂μU, 0 ≤ f k x := fun k ↦ by
    dsimp only [f]
    rw [horizTranslate_def]
    exact (measurePreserving_add_horizUnit_upperHalfPlane (c k)).quasiMeasurePreserving.ae
      (hg_nn (φ k))
  have hf1 : ∀ k, MemLp (f k) 1 μU := fun k ↦ by
    dsimp only [f]
    rw [horizTranslate_def]
    exact (hg_lp (φ k)).1.comp_measurePreserving
      (measurePreserving_add_horizUnit_upperHalfPlane (c k))
  have hf_mass_eq : ∀ k, (∫ x in PDE.upperHalfPlane, f k x) =
      ∫ x in PDE.upperHalfPlane, g (φ k) x := fun k ↦ by
    let τ : E2 ≃ₜ E2 := Homeomorph.addRight (c k • horizUnit)
    have hmp : MeasurePreserving τ μU μU := measurePreserving_add_horizUnit_upperHalfPlane (c k)
    simpa only [f, horizTranslate_apply, Homeomorph.coe_addRight, τ] using
      hmp.integral_comp τ.measurableEmbedding (g (φ k))
  have hg_mass_tend : Tendsto (fun m ↦ ∫ x in PDE.upperHalfPlane, g m x)
      atTop (𝓝 (μ * lambVarRho lam)) :=
    (hmass0.comp hshift_atTop).congr fun m ↦ (hg_mass_eq m).symm
  have hf_mass_tend : Tendsto (fun k ↦ ∫ x in PDE.upperHalfPlane, f k x)
      atTop (𝓝 (μ * lambVarRho lam)) :=
    (hg_mass_tend.comp hφ.tendsto_atTop).congr fun k ↦ (hf_mass_eq k).symm
  have horb_f : Tendsto (fun k ↦ orbitalNorm (f k - ωLim)) atTop (𝓝 0) :=
    tendsto_orbitalNorm_zero_of_lp2_impulse_and_mass hlam hμ hν hωLim hf_nn hf1
      hf_mass_tend hlp2 hwlp1
  obtain ⟨K, hK⟩ := (horb_f.eventually (eventually_lt_nhds hε)).exists
  have hmem_shift : horizTranslate (-c K) ωLim ∈ maximizerSet μ ν lam :=
    horizTranslate_mem_maximizerSet hlam hμ hν (-c K) hωLim
  have hsub_shift : horizTranslate (c K) (g (φ K) - horizTranslate (-c K) ωLim) = f K - ωLim := by
    ext x
    simp only [Pi.sub_apply, horizTranslate_apply, f]
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  have hdist_le : orbitalDistMaximizers μ ν lam (g (φ K)) ≤ orbitalNorm (f K - ωLim) := by
    calc orbitalDistMaximizers μ ν lam (g (φ K))
        ≤ orbitalNorm (g (φ K) - horizTranslate (-c K) ωLim) :=
          orbitalDistMaximizers_le_of_mem hmem_shift (g (φ K))
      _ = orbitalNorm (horizTranslate (c K) (g (φ K) - horizTranslate (-c K) ωLim)) :=
          (orbitalNorm_horizTranslate (c K) _).symm
      _ = orbitalNorm (f K - ωLim) := by rw [hsub_shift]
  have hgt_K : ε < orbitalDistMaximizers μ ν lam (g (φ K)) := hbad (φ K + N₀)
  linarith

/-- Nonlinear orbital stability of the QGSW Lamb dipole `lambVorticity lam W` (`1 < lam`,
`0 < W`): for every `ε > 0`, there exists `δ > 0` such that for any a.e. nonnegative initial
vorticity `ζ₀ ∈ L¹(Π) ∩ L²(Π)` with integrable `x₂`-impulse density satisfying
`orbitalDistDipole lam W ζ₀ ≤ δ`, every `L²`-regular QGSW solution `ζ` with initial data
`oddExtendSecond ζ₀` satisfies `orbitalDistDipole lam W (ζ t) ≤ ε` for all `t ≥ 0`. -/
theorem theorem_1_2_lambDipole_orbital_stability
    {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ζ₀ : E2 → ℝ) (ζ : ℝ → E2 → ℝ),
      (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ζ₀ x) →
      MemLp ζ₀ 1 (volume.restrict PDE.upperHalfPlane) →
      MemLp ζ₀ 2 (volume.restrict PDE.upperHalfPlane) →
      IntegrableOn (fun x ↦ x 1 * ζ₀ x) PDE.upperHalfPlane volume →
      orbitalDistDipole lam W ζ₀ ≤ δ →
      IsLpRegularSolution 2 (oddExtendSecond ζ₀) ζ →
      ∀ t ≥ 0, orbitalDistDipole lam W (ζ t) ≤ ε := by
  let I₁ : ℝ := impulseHalfPlane (lambVorticity lam 1)
  have hI₁ : 0 < I₁ := by
    dsimp only [I₁]
    rw [impulseHalfPlane_def, PDE.upperHalfPlane_def]
    exact setIntegral_impulse_lambVorticity_pos hlam zero_lt_one
  let μ : ℝ := W * I₁
  have hμ : 0 < μ := mul_pos hW hI₁
  let ν : ℝ := thresholdNu lam μ
  have hspeed : lambDipoleSpeed lam μ = W := by
    rw [lambDipoleSpeed_def]
    dsimp only [μ, I₁]
    exact mul_div_cancel_right₀ W hI₁.ne'
  have hdist_eq : ∀ f : E2 → ℝ, orbitalDistMaximizers μ ν lam f = orbitalDistDipole lam W f :=
    fun f ↦ by rw [orbitalDistMaximizers_eq_orbitalDistDipole hlam hμ le_rfl f, hspeed]
  obtain ⟨δ, hδ, hstab⟩ := theorem_6_1_orbital_stability_maximizerSet hlam hμ
    (le_rfl : thresholdNu lam μ ≤ ν) hε
  refine ⟨δ, hδ, fun ζ₀ ζ hnn h1 h2 himp hdist0 hsol t ht ↦ ?_⟩
  rw [← hdist_eq (ζ t)]
  refine hstab ζ₀ ζ hnn h1 h2 himp ?_ hsol t ht
  rwa [hdist_eq ζ₀]

/-- Joint intended-domain non-vacuity verification for `theorem_1_2_lambDipole_orbital_stability`:
for every `1 < lam`, `0 < W`, and `δ ≥ 0`, the QGSW Lamb dipole profile `lambVorticity lam W` and
its translating solution `translatingLambDipole lam W` simultaneously inhabit all hypotheses of
`theorem_1_2_lambDipole_orbital_stability` and satisfy
`orbitalDistDipole lam W (translatingLambDipole lam W t) = 0` for all `t : ℝ`. -/
theorem lambDipole_satisfies_theorem_1_2_hypotheses
    {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ lambVorticity lam W x) ∧
      MemLp (lambVorticity lam W) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (lambVorticity lam W) 2 (volume.restrict PDE.upperHalfPlane) ∧
      IntegrableOn (fun x ↦ x 1 * lambVorticity lam W x) PDE.upperHalfPlane volume ∧
      orbitalDistDipole lam W (lambVorticity lam W) ≤ δ ∧
      IsLpRegularSolution 2 (oddExtendSecond (lambVorticity lam W))
        (translatingLambDipole lam W) ∧
      ∀ t : ℝ, orbitalDistDipole lam W (translatingLambDipole lam W t) = 0 := by
  have hnn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ lambVorticity lam W x :=
    Eventually.of_forall fun x ↦ by
      rw [lambVorticity_def]
      exact mul_nonneg (by linarith) (le_max_right _ _)
  have h1 : MemLp (lambVorticity lam W) 1 (volume.restrict PDE.upperHalfPlane) := by
    rw [PDE.upperHalfPlane_def]; exact memLp_one_lambVorticity hlam hW
  have h2 : MemLp (lambVorticity lam W) 2 (volume.restrict PDE.upperHalfPlane) := by
    rw [PDE.upperHalfPlane_def]; exact memLp_two_lambVorticity hlam hW
  have himp : IntegrableOn (fun x ↦ x 1 * lambVorticity lam W x) PDE.upperHalfPlane volume := by
    rw [PDE.upperHalfPlane_def]; exact integrableOn_impulse_lambVorticity hlam hW
  have horb0 : orbitalNorm (0 : E2 → ℝ) = 0 := by
    rw [orbitalNorm_def]
    simp
  have hdist_t : ∀ t : ℝ, orbitalDistDipole lam W (translatingLambDipole lam W t) = 0 := fun t ↦ by
    refine le_antisymm ?_ (orbitalDistDipole_nonneg lam W _)
    calc orbitalDistDipole lam W (translatingLambDipole lam W t)
        ≤ orbitalNorm (translatingLambDipole lam W t -
            horizTranslate (-(W * t)) (lambVorticity lam W)) :=
          orbitalDistDipole_le lam W (-(W * t)) _
      _ = orbitalNorm (0 : E2 → ℝ) := by
          refine orbitalNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
          have hx_shift : 0 < (x - (W * t) • horizUnit) 1 := by
            simpa using PDE.mem_upperHalfPlane_iff.mp hxU
          dsimp only [Pi.sub_apply, Pi.zero_apply]
          rw [translatingLambDipole_apply, oddExtendSecond_of_pos _ hx_shift,
            horizTranslate_apply, neg_smul, ← sub_eq_add_neg, sub_self]
      _ = 0 := horb0
  have hdist0 : orbitalDistDipole lam W (lambVorticity lam W) = 0 := by
    refine le_antisymm ?_ (orbitalDistDipole_nonneg lam W _)
    calc orbitalDistDipole lam W (lambVorticity lam W)
        ≤ orbitalNorm (lambVorticity lam W - horizTranslate 0 (lambVorticity lam W)) :=
          orbitalDistDipole_le lam W 0 _
      _ = orbitalNorm (0 : E2 → ℝ) := by rw [horizTranslate_zero, sub_self]
      _ = 0 := horb0
  exact ⟨hnn, h1, h2, himp, hdist0.trans_le hδ,
    isLpRegularSolution_translating_lambDipole hlam hW one_le_two, hdist_t⟩

end Papers.arxiv_2206_02174

end
