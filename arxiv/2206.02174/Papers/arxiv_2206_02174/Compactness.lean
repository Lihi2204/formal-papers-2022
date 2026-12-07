module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Compactness.Dichotomy
public import Papers.arxiv_2206_02174.Compactness.Tightness

/-!
# Section 5: Compactness of Maximizing Sequences Up to Horizontal Translations

Assembles Section 5 (`\label{sect4}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan
(`main.tex`, `arXiv:2206.02174v2`), proved under standard Lean
axioms, re-exporting Lemma `5.2` (`\label{lm4.2}`, `lemma_5_2_concentration_compactness`) together
with its converging-mass counterexample (`lemma52_uniform_all_k_counterexample`), Step 1 vanishing
exclusion (`not_vanishing_of_maximizing_sequence`), Step 2 dichotomy exclusion
(`not_dichotomy_of_maximizing_sequence`), Step 3 tightness-to-norm convergence
(`exists_maximizer_tendsto_of_impulse_tight`), and proving Theorem `5.1` (`\label{lm4.1}`,
`maximizing_sequence_compactness` and `theorem_5_1_maximizing_sequence_compactness`).

## Main declarations

* `Papers.«arxiv-2206.02174».maximizing_sequence_compactness`: compactness of maximizing sequences
  up to horizontal translations in `L²(Π)` and `x₂`-weighted `L¹(Π)` for arbitrary `1 < lam`,
  `0 < μ`, and `0 < ν`.
* `Papers.«arxiv-2206.02174».theorem_5_1_maximizing_sequence_compactness`: Theorem `5.1`
  (`\label{lm4.1}`) for `thresholdNu lam μ ≤ ν`, together with real-valued `.toReal` norm limits.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`), Section 5 (`\label{sect4}`):
  - Lemma `5.2` (`\label{lm4.2}`, lines 1090–1115): `lemma_5_2_concentration_compactness`,
    `lemma52_uniform_all_k_counterexample` (in `Compactness.Lions`).
  - Theorem `5.1` (`\label{lm4.1}`, equations `(5.1)`–`(5.5)` / `\label{4.1}`–`\label{4.5}`, lines
    1066–1086 and proof lines 1117–1342): `maximizing_sequence_compactness`,
    `theorem_5_1_maximizing_sequence_compactness`.

## Formalization notes

* Section 5, Lemma `5.2` (`\label{lm4.2}`, lines 1090–1115): under converging mass `∫_Π ξ_n → μ`
  (rather than constant mass `∫_Π ξ_n = μ`), compactness `(i)` holds eventually in `k` (`∀ᶠ k in
  atTop`) with uniform exterior tail `∀ k, ∫_{Π \ B_R(y_k)} ξ_{n_k} ≤ ε`, rather than uniformly
  for all `k ≥ 1`; see `lemma52_uniform_all_k_counterexample` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Compactness of maximizing sequences up to horizontal translations in `L²(Π)` and `x₂`-weighted
`L¹(Π)` for arbitrary `1 < lam`, `0 < μ`, and `0 < ν`, proved by concentration-compactness of the
impulse density `x ↦ x₂ ω_n(x)` on `Π`. -/
theorem maximizing_sequence_compactness
    {ω : ℕ → E2 → ℝ} {lam μ ν C : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν)
    (hω0 : ∀ n, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω n x)
    (hωLp : ∀ n, MemLp (ω n) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω n) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ n, IntegrableOn (fun x ↦ x 1 * ω n x) PDE.upperHalfPlane volume)
    (hmass : ∀ n, (∫ x in PDE.upperHalfPlane, ω n x) ≤ ν)
    (hL2 : ∀ n, (eLpNorm (ω n) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp_lim : Tendsto (fun n ↦ impulseHalfPlane (ω n)) atTop (𝓝 μ))
    (hE_lim : Tendsto (fun n ↦ qgswEnergy lam (ω n)) atTop (𝓝 (supEnergy μ ν lam))) :
    ∃ ωLim ∈ maximizerSet μ ν lam, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun k ↦
        eLpNorm (horizTranslate (c k) (ω (φ k)) - ωLim) 2
          (volume.restrict PDE.upperHalfPlane)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        eLpNorm (fun x ↦ x 1 * (horizTranslate (c k) (ω (φ k)) x - ωLim x)) 1
          (volume.restrict PDE.upperHalfPlane)) atTop (𝓝 0) := by
  let ξ : ℕ → E2 → ℝ := fun n x ↦ x 1 * ω n x
  have hξ_nn : ∀ n, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ξ n x := fun n ↦ by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω0 n] with x hxU hx0
    exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx0
  have hξ_lim : Tendsto (fun n ↦ ∫ x in PDE.upperHalfPlane, ξ n x) atTop (𝓝 μ) :=
    himp_lim.congr fun n ↦ impulseHalfPlane_def (ω n)
  obtain ⟨φ, hφ, hcases⟩ := lemma_5_2_concentration_compactness hμ himp hξ_nn hξ_lim
  have hω0' : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω (φ k) x := fun k ↦ hω0 (φ k)
  have hωLp' : ∀ k, MemLp (ω (φ k)) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω (φ k)) 2 (volume.restrict PDE.upperHalfPlane) := fun k ↦ hωLp (φ k)
  have himp' : ∀ k, IntegrableOn (fun x ↦ x 1 * ω (φ k) x) PDE.upperHalfPlane volume :=
    fun k ↦ himp (φ k)
  have hmass' : ∀ k, (∫ x in PDE.upperHalfPlane, ω (φ k) x) ≤ ν := fun k ↦ hmass (φ k)
  have hL2' : ∀ k, (eLpNorm (ω (φ k)) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C :=
    fun k ↦ hL2 (φ k)
  have himp_lim' : Tendsto (fun k ↦ impulseHalfPlane (ω (φ k))) atTop (𝓝 μ) :=
    himp_lim.comp hφ.tendsto_atTop
  have hE_lim' : Tendsto (fun k ↦ qgswEnergy lam (ω (φ k))) atTop (𝓝 (supEnergy μ ν lam)) :=
    hE_lim.comp hφ.tendsto_atTop
  rcases hcases with htight | hvan | hdich
  · obtain ⟨ωLim, hωLim, ψ, hψ, c, hlp2, hwlp1⟩ :=
      exists_maximizer_tendsto_of_impulse_tight hlam hμ hν hω0' hωLp' himp' hmass' hL2'
        himp_lim' hE_lim' htight
    exact ⟨ωLim, hωLim, fun j ↦ φ (ψ j), hφ.comp hψ, c, hlp2, hwlp1⟩
  · exfalso
    have hS_pos : 0 < supEnergy μ ν lam := (supEnergy_pos_and_le hlam hμ hν).2.2.1
    exact not_vanishing_of_maximizing_sequence (zero_lt_one.trans hlam) hS_pos
      hω0' hωLp' himp' hmass' hL2' hE_lim' hvan
  · exfalso
    exact not_dichotomy_of_maximizing_sequence hlam hμ hν
      hω0' hωLp' himp' hmass' hL2' himp_lim' hE_lim' hdich

/-- Let `1 < lam`, `0 < μ`, and `thresholdNu lam μ ≤ ν`. For any sequence `ω : ℕ → ℝ² → ℝ` of a.e.
nonnegative vorticities in `L¹(Π) ∩ L²(Π)` with integrable `x₂`-impulse density, half-plane mass
`∫_Π ω_n ≤ ν`, uniform `L²(Π)` bound `‖ω_n‖_{L²(Π)} ≤ C`, `impulseHalfPlane (ω_n) → μ`, and
`qgswEnergy lam (ω_n) → supEnergy μ ν lam`, there exist `ωLim ∈ maximizerSet μ ν lam`, a strictly
increasing subsequence `φ : ℕ → ℕ`, and horizontal shifts `c : ℕ → ℝ` such that
`ω_{φ(k)}(· + c_k e₁) → ωLim` strongly in `L²(Π)` and `x₂ ω_{φ(k)}(· + c_k e₁) → x₂ ωLim`
strongly in `L¹(Π)`. -/
theorem theorem_5_1_maximizing_sequence_compactness
    {ω : ℕ → E2 → ℝ} {lam μ ν C : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : thresholdNu lam μ ≤ ν)
    (hω0 : ∀ n, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω n x)
    (hωLp : ∀ n, MemLp (ω n) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω n) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ n, IntegrableOn (fun x ↦ x 1 * ω n x) PDE.upperHalfPlane volume)
    (hmass : ∀ n, (∫ x in PDE.upperHalfPlane, ω n x) ≤ ν)
    (hL2 : ∀ n, (eLpNorm (ω n) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp_lim : Tendsto (fun n ↦ impulseHalfPlane (ω n)) atTop (𝓝 μ))
    (hE_lim : Tendsto (fun n ↦ qgswEnergy lam (ω n)) atTop (𝓝 (supEnergy μ ν lam))) :
    ∃ ωLim ∈ maximizerSet μ ν lam, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun k ↦
        eLpNorm (horizTranslate (c k) (ω (φ k)) - ωLim) 2
          (volume.restrict PDE.upperHalfPlane)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        eLpNorm (fun x ↦ x 1 * (horizTranslate (c k) (ω (φ k)) x - ωLim x)) 1
          (volume.restrict PDE.upperHalfPlane)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        (eLpNorm (horizTranslate (c k) (ω (φ k)) - ωLim) 2
          (volume.restrict PDE.upperHalfPlane)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        (eLpNorm (fun x ↦ x 1 * (horizTranslate (c k) (ω (φ k)) x - ωLim x)) 1
          (volume.restrict PDE.upperHalfPlane)).toReal) atTop (𝓝 0) := by
  have hν_pos : 0 < ν := (thresholdNu_pos hlam hμ).trans_le hν
  obtain ⟨ωLim, hωLim, φ, hφ, c, hlp2, hwlp1⟩ :=
    maximizing_sequence_compactness hlam hμ hν_pos hω0 hωLp himp hmass hL2 himp_lim hE_lim
  exact ⟨ωLim, hωLim, φ, hφ, c, hlp2, hwlp1,
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlp2,
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hwlp1⟩

end Papers.arxiv_2206_02174

end
