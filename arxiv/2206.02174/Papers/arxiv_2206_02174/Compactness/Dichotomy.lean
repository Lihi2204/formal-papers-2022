module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Multiplier
public import Papers.arxiv_2206_02174.Compactness.Vanishing
public import Papers.arxiv_2206_02174.Compactness.DichotomyAux

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 5: Exclusion of Dichotomy Along Maximizing Sequences

Formalizes Step 2 (exclusion of dichotomy) of the proof of Theorem `5.1` (`\label{lm4.1}`) in
Section 5 (`\label{sect4}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability
of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v1`), proved under standard Lean
axioms, and re-exports the separated-potential decay and strict-subadditivity helpers from
`Compactness.DichotomyAux`:

1. **Steiner-symmetrized weak-`L²(Π)` limit extraction** (`weak_limit_steiner_properties`,
   `exists_weak_limits_of_dichotomy`): divides the dichotomy components `ξ₁ k, ξ₂ k` by `x₂` on
   `Π`, applies Steiner symmetrization (`lemma_3_3_steiner_symmetrization`) and weak-`L²(Π)`
   kinetic-energy continuity (`tendsto_besselKineticEnergy_of_steiner_weak`), and obtains limiting
   profiles `ω₁*, ω₂*` satisfying `∫_Π ω₁* + ∫_Π ω₂* ≤ ν`, `impulseHalfPlane ω₁* ≤ α`,
   `impulseHalfPlane ω₂* ≤ μ - α`, and
   `supEnergy μ ν lam ≤ qgswEnergy lam ω₁* + qgswEnergy lam ω₂*`.
2. **Theorem 5.1 Step 2 — dichotomy exclusion** (`not_dichotomy_of_maximizing_sequence`): proves
   strict positivity of both limiting impulses and masses via `supEnergy_strictMono_mu` and
   concludes via `strict_subadditivity_supEnergy_contradiction`.

## Main declarations

* `Papers.«arxiv-2206.02174».not_dichotomy_of_maximizing_sequence`: Step 2 of Theorem `5.1`,
  ruling out concentration-compactness dichotomy `(iii)` of Lemma `5.2` for `x₂ ω_k` along any
  maximizing sequence of `qgswEnergy lam` on `Π`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 5 / `\label{sect4}`):
  - Proof of Theorem `5.1` (`\label{lm4.1}`), Step 2 (equation `(5.7)`, lines 1169–1253):
    `not_dichotomy_of_maximizing_sequence`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Steiner-Symmetrized Weak-`L²(Π)` Limit Transfer -/

private lemma weak_limit_steiner_properties
    {ωStar : ℕ → E2 → ℝ} {lam μ ν M₂ γ s : ℝ}
    (hlam_pos : 0 < lam) (hμ : 0 < μ) (hν : 0 < ν) (hM₂_pos : 0 < M₂) (hγ_pos : 0 < γ)
    (hS_nn : ∀ k x, 0 ≤ ωStar k x)
    (hS_ev : ∀ k x₁ x₂, ωStar k !₂[-x₁, x₂] = ωStar k !₂[x₁, x₂])
    (hS_anti : ∀ k x₂ a b, 0 < a → a ≤ b → ωStar k !₂[b, x₂] ≤ ωStar k !₂[a, x₂])
    (hS_1 : ∀ k, MemLp (ωStar k) 1 (volume.restrict PDE.upperHalfPlane))
    (hS_2 : ∀ k, MemLp (ωStar k) 2 (volume.restrict PDE.upperHalfPlane))
    (hS_imp_int : ∀ k, IntegrableOn (fun x ↦ x 1 * ωStar k x) PDE.upperHalfPlane volume)
    (hmass_le : ∀ k, (∫ x in PDE.upperHalfPlane, ωStar k x) ≤ ν)
    (himp_le : ∀ k, impulseHalfPlane (ωStar k) ≤ 2 * μ)
    (hL2_le : ∀ k, (eLpNorm (ωStar k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ M₂)
    (himp_lim : Tendsto (fun k ↦ impulseHalfPlane (ωStar k)) atTop (𝓝 γ))
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_coe : ∀ k, (u k : E2 → ℝ) =ᵐ[volume.restrict PDE.upperHalfPlane] ωStar k)
    (hu_norm : ∀ k, ‖u k‖ = (eLpNorm (ωStar k) 2 (volume.restrict PDE.upperHalfPlane)).toReal)
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u k))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim)))
    (hs_tend : Tendsto (fun k ↦ ‖u k‖ ^ (2 : ℝ)) atTop (𝓝 s)) :
    let ωLim : E2 → ℝ := (uLim : E2 → ℝ)
    (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ωLim x) ∧
    IntegrableOn ωLim PDE.upperHalfPlane volume ∧
    MemLp ωLim 1 (volume.restrict PDE.upperHalfPlane) ∧
    MemLp ωLim 2 (volume.restrict PDE.upperHalfPlane) ∧
    (∫ x in PDE.upperHalfPlane, ωLim x) ≤ ν ∧
    IntegrableOn (fun x ↦ x 1 * ωLim x) PDE.upperHalfPlane volume ∧
    impulseHalfPlane ωLim ≤ γ ∧
    Tendsto (fun k ↦ qgswEnergy lam (ωStar k)) atTop
      (𝓝 (PDE.besselKineticEnergy ωLim - (1 / (2 * lam)) * s)) ∧
    PDE.besselKineticEnergy ωLim - (1 / (2 * lam)) * s ≤ qgswEnergy lam ωLim := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let ωLim : E2 → ℝ := (uLim : E2 → ℝ)
  have hωLim2 : MemLp ωLim 2 μU := Lp.memLp uLim
  have hu_nn : ∀ k, ∀ᵐ x ∂μU, 0 ≤ (u k : E2 → ℝ) x := fun k ↦
    (hu_coe k).mono fun x hx ↦ hx ▸ hS_nn k x
  have hωLim_nn : ∀ᵐ x ∂μU, 0 ≤ ωLim x := ae_nonneg_of_weak_nonneg hu_nn hu_weak
  have hmass_lim : IntegrableOn ωLim PDE.upperHalfPlane volume ∧
      (∫ x in PDE.upperHalfPlane, ωLim x) ≤ ν := by
    simpa only [one_mul] using integrableOn_weight_mul_and_le_of_weak
      (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ zero_le_one) hu_nn hu_weak hν.le
      (fun k ↦ (memLp_one_iff_integrable.mp (hS_1 k)).congr <|
        (hu_coe k).symm.mono fun _ hx ↦ by dsimp only; rw [one_mul, hx])
      (fun k ↦ by
        have hc : (∫ x in PDE.upperHalfPlane, 1 * (u k : E2 → ℝ) x) =
            ∫ x in PDE.upperHalfPlane, ωStar k x :=
          integral_congr_ae ((hu_coe k).mono fun _ hx ↦ by dsimp only; rw [one_mul, hx])
        exact hc.trans_le (hmass_le k))
  have hωLim1 : MemLp ωLim 1 μU := memLp_one_iff_integrable.mpr hmass_lim.1
  have himp_lim_int : IntegrableOn (fun x ↦ x 1 * ωLim x) PDE.upperHalfPlane volume :=
    (integrableOn_weight_mul_and_le_of_weak (w := fun x : E2 ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      (fun _ hxU ↦ (PDE.mem_upperHalfPlane_iff.mp hxU).le) hu_nn hu_weak
      (C := 2 * μ) (by positivity)
      (fun k ↦ (hS_imp_int k).congr_fun_ae <|
        (hu_coe k).mono fun x hx ↦ congrArg (x 1 * ·) hx.symm)
      (fun k ↦ by
        have hc : (∫ x in PDE.upperHalfPlane, x 1 * (u k : E2 → ℝ) x) =
            impulseHalfPlane (ωStar k) := by
          rw [impulseHalfPlane_def]
          exact integral_congr_ae ((hu_coe k).mono fun x hx ↦ congrArg (x 1 * ·) hx)
        exact hc.trans_le (himp_le k))).1
  have himp_le_γ : impulseHalfPlane ωLim ≤ γ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (himp_lim.eventually (eventually_lt_nhds (lt_add_of_pos_right γ hε)))
    have hw := integrableOn_weight_mul_and_le_of_weak (w := fun x : E2 ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      (fun _ hxU ↦ (PDE.mem_upperHalfPlane_iff.mp hxU).le)
      (u := fun n ↦ u (n + K))
      (fun n ↦ hu_nn (n + K))
      (hu_weak.comp (tendsto_add_atTop_nat K))
      (C := γ + ε) (by positivity)
      (fun n ↦ (hS_imp_int (n + K)).congr_fun_ae <|
        (hu_coe (n + K)).mono fun x hx ↦ congrArg (x 1 * ·) hx.symm)
      (fun n ↦ by
        have hc : (∫ x in PDE.upperHalfPlane, x 1 * (u (n + K) : E2 → ℝ) x) =
            impulseHalfPlane (ωStar (n + K)) := by
          rw [impulseHalfPlane_def]
          exact integral_congr_ae ((hu_coe (n + K)).mono fun x hx ↦ congrArg (x 1 * ·) hx)
        exact hc.trans_le (hK (n + K) (Nat.le_add_left _ _)).le)
    exact (impulseHalfPlane_def ωLim).trans_le hw.2
  have htend_kin : Tendsto (fun k ↦ PDE.besselKineticEnergy (ωStar k)) atTop
      (𝓝 (PDE.besselKineticEnergy ωLim)) :=
    tendsto_besselKineticEnergy_of_steiner_weak
      hS_nn hS_ev hS_anti hS_1 hS_2 hS_imp_int (by positivity : 0 < 2 * μ) hν hM₂_pos
      hmass_le himp_le hL2_le hu_coe hu_weak hωLim1
  have hE_tend : Tendsto (fun k ↦ qgswEnergy lam (ωStar k)) atTop
      (𝓝 (PDE.besselKineticEnergy ωLim - (1 / (2 * lam)) * s)) := by
    have hrew : (fun k ↦ qgswEnergy lam (ωStar k)) =
        fun k ↦ PDE.besselKineticEnergy (ωStar k) - (1 / (2 * lam)) * ‖u k‖ ^ (2 : ℝ) := by
      ext k
      rw [qgswEnergy_apply, Real.rpow_two, hu_norm k,
        eLpNorm_two_toReal_sq_eq_integral_sq (hS_2 k)]
    rw [hrew]
    exact htend_kin.sub (hs_tend.const_mul _)
  have hlsc := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (by norm_num : (1 : ℝ) ≤ 2)
    hu_weak
  rw [hs_tend.liminf_eq, Real.rpow_two, Lp.norm_def,
    eLpNorm_two_toReal_sq_eq_integral_sq hωLim2] at hlsc
  have hm := mul_le_mul_of_nonneg_left hlsc (by positivity : (0 : ℝ) ≤ 1 / (2 * lam))
  have hE_le : PDE.besselKineticEnergy ωLim - (1 / (2 * lam)) * s ≤ qgswEnergy lam ωLim := by
    rw [qgswEnergy_apply]; linarith
  exact ⟨hωLim_nn, hmass_lim.1, hωLim1, hωLim2, hmass_lim.2, himp_lim_int, himp_le_γ,
    hE_tend, hE_le⟩

/-! ### 2. Extraction of Weak-Limit Components Under Dichotomy -/

private lemma exists_weak_limits_of_dichotomy
    {ω : ℕ → E2 → ℝ} {lam μ ν C α : ℝ} {ξ₁ ξ₂ : ℕ → E2 → ℝ} {d : ℕ → ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν) (hα : α ∈ Ioo 0 μ)
    (hω0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω k x)
    (hωLp : ∀ k, MemLp (ω k) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω k) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ k, IntegrableOn (fun x ↦ x 1 * ω k x) PDE.upperHalfPlane volume)
    (hmass : ∀ k, (∫ x in PDE.upperHalfPlane, ω k x) ≤ ν)
    (hL2 : ∀ k, (eLpNorm (ω k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp_lim : Tendsto (fun k ↦ impulseHalfPlane (ω k)) atTop (𝓝 μ))
    (hE_lim : Tendsto (fun k ↦ qgswEnergy lam (ω k)) atTop (𝓝 (supEnergy μ ν lam)))
    (hξ_int : ∀ k, IntegrableOn (ξ₁ k) PDE.upperHalfPlane volume ∧
      IntegrableOn (ξ₂ k) PDE.upperHalfPlane volume)
    (hξ_bd : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane,
      0 ≤ ξ₁ k x ∧ 0 ≤ ξ₂ k x ∧ ξ₁ k x + ξ₂ k x ≤ x 1 * ω k x)
    (hξ_tend : Tendsto (fun k ↦
      (∫ x in PDE.upperHalfPlane, |x 1 * ω k x - ξ₁ k x - ξ₂ k x|) +
        |α - ∫ x in PDE.upperHalfPlane, ξ₁ k x| +
        |μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x|) atTop (𝓝 0))
    (hd_lim : Tendsto d atTop atTop)
    (hd_sep : ∀ k, ∀ x ∈ Function.support (ξ₁ k), ∀ z ∈ Function.support (ξ₂ k),
      d k ≤ dist x z) :
    ∃ ω₁Lim ω₂Lim : E2 → ℝ,
      (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₁Lim x) ∧
      (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₂Lim x) ∧
      IntegrableOn ω₁Lim PDE.upperHalfPlane volume ∧
      IntegrableOn ω₂Lim PDE.upperHalfPlane volume ∧
      MemLp ω₁Lim 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp ω₁Lim 2 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp ω₂Lim 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp ω₂Lim 2 (volume.restrict PDE.upperHalfPlane) ∧
      (∫ x in PDE.upperHalfPlane, ω₁Lim x) ≤ ν ∧
      (∫ x in PDE.upperHalfPlane, ω₂Lim x) ≤ ν ∧
      (∫ x in PDE.upperHalfPlane, ω₁Lim x) + (∫ x in PDE.upperHalfPlane, ω₂Lim x) ≤ ν ∧
      IntegrableOn (fun x ↦ x 1 * ω₁Lim x) PDE.upperHalfPlane volume ∧
      IntegrableOn (fun x ↦ x 1 * ω₂Lim x) PDE.upperHalfPlane volume ∧
      impulseHalfPlane ω₁Lim ≤ α ∧
      impulseHalfPlane ω₂Lim ≤ μ - α ∧
      supEnergy μ ν lam ≤ qgswEnergy lam ω₁Lim + qgswEnergy lam ω₂Lim := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨hα_pos, hα_lt⟩ := hα
  have hμα_pos : 0 < μ - α := sub_pos.mpr hα_lt
  let ω₁ : ℕ → E2 → ℝ := fun k x ↦ if 0 < x 1 then ξ₁ k x / x 1 else 0
  let ω₂ : ℕ → E2 → ℝ := fun k x ↦ if 0 < x 1 then ξ₂ k x / x 1 else 0
  let ω₃ : ℕ → E2 → ℝ := fun k x ↦ ω k x - ω₁ k x - ω₂ k x
  have hsum_ω : ∀ k, ω k = (ω₁ k + ω₂ k) + ω₃ k := fun k ↦ by
    ext x; dsimp only [ω₃, Pi.add_apply]; ring
  have hae_bounds : ∀ k, ∀ᵐ x ∂μU,
      0 ≤ ω₁ k x ∧ 0 ≤ ω₂ k x ∧ 0 ≤ ω₃ k x ∧
      ω₁ k x + ω₂ k x ≤ ω k x ∧ ω₁ k x ≤ ω k x ∧ ω₂ k x ≤ ω k x ∧ ω₃ k x ≤ ω k x := fun k ↦ by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω0 k, hξ_bd k]
      with x hxU _ ⟨hξ1, hξ2, hξ12⟩
    have hx1 : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp hxU
    have h1_eq : ω₁ k x = ξ₁ k x / x 1 := ite_eq_left_iff.mpr fun h ↦ absurd hx1 h
    have h2_eq : ω₂ k x = ξ₂ k x / x 1 := ite_eq_left_iff.mpr fun h ↦ absurd hx1 h
    have h1_nn : 0 ≤ ω₁ k x := h1_eq ▸ div_nonneg hξ1 hx1.le
    have h2_nn : 0 ≤ ω₂ k x := h2_eq ▸ div_nonneg hξ2 hx1.le
    have h12_le : ω₁ k x + ω₂ k x ≤ ω k x := by
      rw [h1_eq, h2_eq, ← add_div, div_le_iff₀ hx1, mul_comm]; exact hξ12
    have h3_nn : 0 ≤ ω₃ k x := by dsimp only [ω₃]; linarith
    refine ⟨h1_nn, h2_nn, h3_nn, h12_le, by linarith, by linarith, ?_⟩
    dsimp only [ω₃]; linarith
  have hω₁_0 : ∀ k, ∀ᵐ x ∂μU, 0 ≤ ω₁ k x := fun k ↦ (hae_bounds k).mono fun _ h ↦ h.1
  have hω₂_0 : ∀ k, ∀ᵐ x ∂μU, 0 ≤ ω₂ k x := fun k ↦ (hae_bounds k).mono fun _ h ↦ h.2.1
  have hω₃_0 : ∀ k, ∀ᵐ x ∂μU, 0 ≤ ω₃ k x := fun k ↦ (hae_bounds k).mono fun _ h ↦ h.2.2.1
  have hinv_m : Measurable (fun x : E2 ↦ (x 1)⁻¹) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.inv
  have hω₁_asm : ∀ k, AEStronglyMeasurable (ω₁ k) μU := fun k ↦ by
    refine ((hξ_int k).1.aestronglyMeasurable.mul hinv_m.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
    have hx1 : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp hxU
    dsimp only [Pi.mul_apply, ω₁]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, div_eq_mul_inv]
  have hω₂_asm : ∀ k, AEStronglyMeasurable (ω₂ k) μU := fun k ↦ by
    refine ((hξ_int k).2.aestronglyMeasurable.mul hinv_m.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
    have hx1 : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp hxU
    dsimp only [Pi.mul_apply, ω₂]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, div_eq_mul_inv]
  have hω₁_norm_le : ∀ k, ∀ᵐ x ∂μU, ‖ω₁ k x‖ ≤ ‖ω k x‖ := fun k ↦ by
    filter_upwards [hae_bounds k, hω0 k] with x hx hωx
    rw [Real.norm_of_nonneg hx.1, Real.norm_of_nonneg hωx]; exact hx.2.2.2.2.1
  have hω₂_norm_le : ∀ k, ∀ᵐ x ∂μU, ‖ω₂ k x‖ ≤ ‖ω k x‖ := fun k ↦ by
    filter_upwards [hae_bounds k, hω0 k] with x hx hωx
    rw [Real.norm_of_nonneg hx.2.1, Real.norm_of_nonneg hωx]; exact hx.2.2.2.2.2.1
  have hω₃_norm_le : ∀ k, ∀ᵐ x ∂μU, ‖ω₃ k x‖ ≤ ‖ω k x‖ := fun k ↦ by
    filter_upwards [hae_bounds k, hω0 k] with x hx hωx
    rw [Real.norm_of_nonneg hx.2.2.1, Real.norm_of_nonneg hωx]; exact hx.2.2.2.2.2.2
  have hω₁1 : ∀ k, MemLp (ω₁ k) 1 μU := fun k ↦ (hωLp k).1.mono (hω₁_asm k) (hω₁_norm_le k)
  have hω₁2 : ∀ k, MemLp (ω₁ k) 2 μU := fun k ↦ (hωLp k).2.mono (hω₁_asm k) (hω₁_norm_le k)
  have hω₂1 : ∀ k, MemLp (ω₂ k) 1 μU := fun k ↦ (hωLp k).1.mono (hω₂_asm k) (hω₂_norm_le k)
  have hω₂2 : ∀ k, MemLp (ω₂ k) 2 μU := fun k ↦ (hωLp k).2.mono (hω₂_asm k) (hω₂_norm_le k)
  have hω₃1 : ∀ k, MemLp (ω₃ k) 1 μU := fun k ↦ ((hωLp k).1.sub (hω₁1 k)).sub (hω₂1 k)
  have hω₃2 : ∀ k, MemLp (ω₃ k) 2 μU := fun k ↦ ((hωLp k).2.sub (hω₁2 k)).sub (hω₂2 k)
  have hL2_1 : ∀ k, (eLpNorm (ω₁ k) 2 μU).toReal ≤ C := fun k ↦
    (ENNReal.toReal_mono (hωLp k).2.eLpNorm_ne_top
      (eLpNorm_mono_ae (hω₁2 k).aestronglyMeasurable (hω₁_norm_le k))).trans (hL2 k)
  have hL2_2 : ∀ k, (eLpNorm (ω₂ k) 2 μU).toReal ≤ C := fun k ↦
    (ENNReal.toReal_mono (hωLp k).2.eLpNorm_ne_top
      (eLpNorm_mono_ae (hω₂2 k).aestronglyMeasurable (hω₂_norm_le k))).trans (hL2 k)
  have hL2_3 : ∀ k, (eLpNorm (ω₃ k) 2 μU).toReal ≤ C := fun k ↦
    (ENNReal.toReal_mono (hωLp k).2.eLpNorm_ne_top
      (eLpNorm_mono_ae (hω₃2 k).aestronglyMeasurable (hω₃_norm_le k))).trans (hL2 k)
  have hmass_12 : ∀ k,
      (∫ x in PDE.upperHalfPlane, ω₁ k x) + (∫ x in PDE.upperHalfPlane, ω₂ k x) ≤ ν := fun k ↦ by
    rw [← integral_add (memLp_one_iff_integrable.mp (hω₁1 k))
      (memLp_one_iff_integrable.mp (hω₂1 k))]
    exact (integral_mono_ae
      ((memLp_one_iff_integrable.mp (hω₁1 k)).add (memLp_one_iff_integrable.mp (hω₂1 k)))
      (memLp_one_iff_integrable.mp (hωLp k).1)
      ((hae_bounds k).mono fun _ h ↦ h.2.2.2.1)).trans (hmass k)
  have hmass₁ : ∀ k, (∫ x in PDE.upperHalfPlane, ω₁ k x) ≤ ν := fun k ↦ by
    linarith [hmass_12 k, integral_nonneg_of_ae (hω₂_0 k)]
  have hmass₂ : ∀ k, (∫ x in PDE.upperHalfPlane, ω₂ k x) ≤ ν := fun k ↦ by
    linarith [hmass_12 k, integral_nonneg_of_ae (hω₁_0 k)]
  have himp₁_eq_ξ : ∀ k, ∀ x ∈ PDE.upperHalfPlane, x 1 * ω₁ k x = ξ₁ k x := fun k x hxU ↦ by
    have hx1 : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp hxU
    dsimp only [ω₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, mul_div_cancel₀ _ hx1.ne']
  have himp₂_eq_ξ : ∀ k, ∀ x ∈ PDE.upperHalfPlane, x 1 * ω₂ k x = ξ₂ k x := fun k x hxU ↦ by
    have hx1 : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp hxU
    dsimp only [ω₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, mul_div_cancel₀ _ hx1.ne']
  have himp₁_int : ∀ k, IntegrableOn (fun x ↦ x 1 * ω₁ k x) PDE.upperHalfPlane volume := fun k ↦
    (hξ_int k).1.congr_fun (fun x hxU ↦ (himp₁_eq_ξ k x hxU).symm) PDE.measurableSet_upperHalfPlane
  have himp₂_int : ∀ k, IntegrableOn (fun x ↦ x 1 * ω₂ k x) PDE.upperHalfPlane volume := fun k ↦
    (hξ_int k).2.congr_fun (fun x hxU ↦ (himp₂_eq_ξ k x hxU).symm) PDE.measurableSet_upperHalfPlane
  have himp₃_int : ∀ k, IntegrableOn (fun x ↦ x 1 * ω₃ k x) PDE.upperHalfPlane volume := fun k ↦ by
    have hrew : (fun x : E2 ↦ x 1 * ω₃ k x) =
        fun x ↦ x 1 * ω k x - x 1 * ω₁ k x - x 1 * ω₂ k x := by
      ext x; dsimp only [ω₃]; ring
    rw [hrew]; exact ((himp k).sub (himp₁_int k)).sub (himp₂_int k)
  have himp₁_le_ω : ∀ k, impulseHalfPlane (ω₁ k) ≤ impulseHalfPlane (ω k) := fun k ↦ by
    rw [impulseHalfPlane_def, impulseHalfPlane_def]
    refine integral_mono_ae (himp₁_int k) (himp k) ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hae_bounds k] with x hxU hx
    exact mul_le_mul_of_nonneg_left hx.2.2.2.2.1 (PDE.mem_upperHalfPlane_iff.mp hxU).le
  have himp₂_le_ω : ∀ k, impulseHalfPlane (ω₂ k) ≤ impulseHalfPlane (ω k) := fun k ↦ by
    rw [impulseHalfPlane_def, impulseHalfPlane_def]
    refine integral_mono_ae (himp₂_int k) (himp k) ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hae_bounds k] with x hxU hx
    exact mul_le_mul_of_nonneg_left hx.2.2.2.2.2.1 (PDE.mem_upperHalfPlane_iff.mp hxU).le
  have ht₁_nn : ∀ k, 0 ≤ ∫ x in PDE.upperHalfPlane, |x 1 * ω k x - ξ₁ k x - ξ₂ k x| :=
    fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have htend_rem_imp : Tendsto (fun k ↦ ∫ x in PDE.upperHalfPlane, x 1 * ω₃ k x) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ ∫ x in PDE.upperHalfPlane, |x 1 * ω k x - ξ₁ k x - ξ₂ k x|)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξ_tend ht₁_nn fun k ↦ by
        linarith [abs_nonneg (α - ∫ x in PDE.upperHalfPlane, ξ₁ k x),
          abs_nonneg (μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x)]
    refine ht1.congr fun k ↦ integral_congr_ae ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hξ_bd k] with x hxU hx_bd
    rw [abs_of_nonneg (by linarith [hx_bd.2.2])]
    dsimp only [ω₃]; rw [mul_sub, mul_sub, himp₁_eq_ξ k x hxU, himp₂_eq_ξ k x hxU]
  have himp₁_lim : Tendsto (fun k ↦ impulseHalfPlane (ω₁ k)) atTop (𝓝 α) := by
    have ht2 : Tendsto (fun k ↦ |α - ∫ x in PDE.upperHalfPlane, ξ₁ k x|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξ_tend
        (fun _ ↦ abs_nonneg _) fun k ↦ by
          linarith [ht₁_nn k, abs_nonneg (μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x)]
    rw [tendsto_iff_dist_tendsto_zero]
    refine ht2.congr fun k ↦ ?_
    rw [Real.dist_eq, abs_sub_comm, impulseHalfPlane_def]; congr 2
    exact (setIntegral_congr_fun PDE.measurableSet_upperHalfPlane (himp₁_eq_ξ k)).symm
  have himp₂_lim : Tendsto (fun k ↦ impulseHalfPlane (ω₂ k)) atTop (𝓝 (μ - α)) := by
    have ht3 : Tendsto (fun k ↦ |μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξ_tend
        (fun _ ↦ abs_nonneg _) fun k ↦ by
          linarith [ht₁_nn k, abs_nonneg (α - ∫ x in PDE.upperHalfPlane, ξ₁ k x)]
    rw [tendsto_iff_dist_tendsto_zero]
    refine ht3.congr fun k ↦ ?_
    rw [Real.dist_eq, abs_sub_comm, impulseHalfPlane_def]; congr 2
    exact (setIntegral_congr_fun PDE.measurableSet_upperHalfPlane (himp₂_eq_ξ k)).symm
  have hd_sep_ω : ∀ k, ∀ x ∈ Function.support (ω₁ k), ∀ z ∈ Function.support (ω₂ k),
      d k ≤ dist x z := fun k x hx z hz ↦ by
    have hx' : x ∈ Function.support (ξ₁ k) := fun h0 ↦ hx (by dsimp only [ω₁]; simp [h0])
    have hz' : z ∈ Function.support (ξ₂ k) := fun h0 ↦ hz (by dsimp only [ω₂]; simp [h0])
    exact hd_sep k x hx' z hz'
  have htend_cross := tendsto_cross_potential_zero_of_dist_atTop hν.le hω₁_0 hω₂_0 hω₁1 hω₂1
    hω₂2 hmass₁ hmass₂ hd_lim hd_sep_ω
  have htend_rem := tendsto_remainder_potential_zero_of_impulse_zero hν.le hω0
    (fun k ↦ (hωLp k).1) hmass hω₃_0 hω₃1 hω₃2 hL2_3 himp₃_int htend_rem_imp
  let rem : ℕ → ℝ := fun k ↦
    (∫ x in PDE.upperHalfPlane, ω₁ k x * PDE.besselPotentialHalfPlane (ω₂ k) x) +
      ∫ x in PDE.upperHalfPlane, ω k x * PDE.besselPotentialHalfPlane (ω₃ k) x
  have htend_rem_tot : Tendsto rem atTop (𝓝 0) := by
    simpa only [add_zero] using htend_cross.add htend_rem
  choose ω₁Star h1S_nn h1S_ev h1S_anti h1S_norm h1S_1 h1S_2 h1S_mass _ h1S_imp_int h1S_imp _ h1S_E
    using fun k ↦ lemma_3_3_steiner_symmetrization (hω₁_0 k) (hω₁1 k) (hω₁2 k) (himp₁_int k)
  choose ω₂Star h2S_nn h2S_ev h2S_anti h2S_norm h2S_1 h2S_2 h2S_mass _ h2S_imp_int h2S_imp _ h2S_E
    using fun k ↦ lemma_3_3_steiner_symmetrization (hω₂_0 k) (hω₂1 k) (hω₂2 k) (himp₂_int k)
  have hE_upper : ∀ k,
      qgswEnergy lam (ω k) ≤ qgswEnergy lam (ω₁Star k) + qgswEnergy lam (ω₂Star k) + rem k :=
    fun k ↦ by
      have hsp := qgswEnergy_le_add_cross_and_remainder hlam_pos (hsum_ω k) (hω₁_0 k) (hω₂_0 k)
        (hω₃_0 k) (hω₁1 k) (hω₁2 k) (hω₂1 k) (hω₂2 k) (hω₃1 k) (hω₃2 k)
      linarith [h1S_E k lam, h2S_E k lam]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (himp_lim.eventually (eventually_lt_nhds (by linarith : μ < 2 * μ)))
  set M₂ : ℝ := max C 1
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let u₁ : ℕ → Lp ℝ 2 μU := fun k ↦ (h1S_2 k).toLp (ω₁Star k)
  let u₂ : ℕ → Lp ℝ 2 μU := fun k ↦ (h2S_2 k).toLp (ω₂Star k)
  have hu₁_coe : ∀ k, (u₁ k : E2 → ℝ) =ᵐ[μU] ω₁Star k := fun k ↦ (h1S_2 k).coeFn_toLp
  have hu₂_coe : ∀ k, (u₂ k : E2 → ℝ) =ᵐ[μU] ω₂Star k := fun k ↦ (h2S_2 k).coeFn_toLp
  have h1S_L2 : ∀ k, (eLpNorm (ω₁Star k) 2 μU).toReal ≤ M₂ := fun k ↦ by
    have heq := h1S_norm k 2 ⟨by norm_num, le_rfl⟩
    rw [ENNReal.ofReal_ofNat] at heq
    exact (congrArg ENNReal.toReal heq).trans_le ((hL2_1 k).trans (le_max_left _ _))
  have h2S_L2 : ∀ k, (eLpNorm (ω₂Star k) 2 μU).toReal ≤ M₂ := fun k ↦ by
    have heq := h2S_norm k 2 ⟨by norm_num, le_rfl⟩
    rw [ENNReal.ofReal_ofNat] at heq
    exact (congrArg ENNReal.toReal heq).trans_le ((hL2_2 k).trans (le_max_left _ _))
  have hu₁_norm : ∀ k, ‖u₁ k‖ = (eLpNorm (ω₁Star k) 2 μU).toReal := fun k ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hu₁_coe k)]
  have hu₂_norm : ∀ k, ‖u₂ k‖ = (eLpNorm (ω₂Star k) 2 μU).toReal := fun k ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hu₂_coe k)]
  have hu₁_le : ∀ k, ‖u₁ k‖ ≤ M₂ := fun k ↦ (hu₁_norm k).trans_le (h1S_L2 k)
  have hu₂_le : ∀ k, ‖u₂ k‖ ≤ M₂ := fun k ↦ (hu₂_norm k).trans_le (h2S_L2 k)
  obtain ⟨u₁Lim, φ₁, hφ₁, hu₁_w0⟩ := exists_tendsto_subseq_toWeakSpace_lp_two hu₁_le
  obtain ⟨u₂Lim, φ₂, hφ₂, hu₂_w0⟩ := exists_tendsto_subseq_toWeakSpace_lp_two
    (u := fun j ↦ u₂ (φ₁ j)) (fun j ↦ hu₂_le (φ₁ j))
  let φ₃ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ (j + K₀))
  have hφ₃ : StrictMono φ₃ := hφ₁.comp (hφ₂.comp fun a b hab ↦ Nat.add_lt_add_right hab K₀)
  obtain ⟨s₁, _, ψ₁, hψ₁, hs₁_w0⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j ↦ ‖u₁ (φ₃ j)‖ ^ (2 : ℝ)) fun j ↦ by
      rw [Real.rpow_two]; exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hu₁_le (φ₃ j)) 2⟩
  obtain ⟨s₂, _, ψ₂, hψ₂, hs₂_w0⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j ↦ ‖u₂ (φ₃ (ψ₁ j))‖ ^ (2 : ℝ)) fun j ↦ by
      rw [Real.rpow_two]
      exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hu₂_le (φ₃ (ψ₁ j))) 2⟩
  let φ : ℕ → ℕ := fun k ↦ φ₃ (ψ₁ (ψ₂ k))
  have hφ : StrictMono φ := hφ₃.comp (hψ₁.comp hψ₂)
  have hφ_ge_K₀ : ∀ k, K₀ ≤ φ k := fun k ↦
    (Nat.le_add_left K₀ _).trans ((hφ₂.id_le _).trans (hφ₁.id_le _))
  have hsh_atTop : Tendsto (fun k ↦ ψ₁ (ψ₂ k) + K₀) atTop atTop :=
    (tendsto_add_atTop_nat K₀).comp (hψ₁.comp hψ₂).tendsto_atTop
  have hu₁_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μU) (u₁ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μU) u₁Lim)) :=
    hu₁_w0.comp (hφ₂.tendsto_atTop.comp hsh_atTop)
  have hu₂_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μU) (u₂ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μU) u₂Lim)) :=
    hu₂_w0.comp hsh_atTop
  have hs₁_tend : Tendsto (fun k ↦ ‖u₁ (φ k)‖ ^ (2 : ℝ)) atTop (𝓝 s₁) :=
    hs₁_w0.comp hψ₂.tendsto_atTop
  have hs₂_tend : Tendsto (fun k ↦ ‖u₂ (φ k)‖ ^ (2 : ℝ)) atTop (𝓝 s₂) := hs₂_w0
  obtain ⟨hω₁Lim_nn, hmass₁_int, hω₁Lim1, hω₁Lim2, hmass₁_le, himp₁_lim_int, hα₁_le,
      hE1_tend, hE1_lsc⟩ :=
    weak_limit_steiner_properties hlam_pos hμ hν hM₂_pos hα_pos
      (fun k ↦ h1S_nn (φ k)) (fun k ↦ h1S_ev (φ k)) (fun k ↦ h1S_anti (φ k))
      (fun k ↦ h1S_1 (φ k)) (fun k ↦ h1S_2 (φ k)) (fun k ↦ h1S_imp_int (φ k))
      (fun k ↦ (h1S_mass (φ k)).trans_le (hmass₁ (φ k)))
      (fun k ↦ (h1S_imp (φ k)).trans_le ((himp₁_le_ω (φ k)).trans (hK₀ (φ k) (hφ_ge_K₀ k)).le))
      (fun k ↦ h1S_L2 (φ k))
      ((himp₁_lim.comp hφ.tendsto_atTop).congr fun k ↦ (h1S_imp (φ k)).symm)
      (fun k ↦ hu₁_coe (φ k)) (fun k ↦ hu₁_norm (φ k)) hu₁_weak hs₁_tend
  obtain ⟨hω₂Lim_nn, hmass₂_int, hω₂Lim1, hω₂Lim2, hmass₂_le, himp₂_lim_int, hβ₁_le,
      hE2_tend, hE2_lsc⟩ :=
    weak_limit_steiner_properties hlam_pos hμ hν hM₂_pos hμα_pos
      (fun k ↦ h2S_nn (φ k)) (fun k ↦ h2S_ev (φ k)) (fun k ↦ h2S_anti (φ k))
      (fun k ↦ h2S_1 (φ k)) (fun k ↦ h2S_2 (φ k)) (fun k ↦ h2S_imp_int (φ k))
      (fun k ↦ (h2S_mass (φ k)).trans_le (hmass₂ (φ k)))
      (fun k ↦ (h2S_imp (φ k)).trans_le ((himp₂_le_ω (φ k)).trans (hK₀ (φ k) (hφ_ge_K₀ k)).le))
      (fun k ↦ h2S_L2 (φ k))
      ((himp₂_lim.comp hφ.tendsto_atTop).congr fun k ↦ (h2S_imp (φ k)).symm)
      (fun k ↦ hu₂_coe (φ k)) (fun k ↦ hu₂_norm (φ k)) hu₂_weak hs₂_tend
  have hmass_sum_lim :
      (∫ x in PDE.upperHalfPlane, (u₁Lim : E2 → ℝ) x) +
        (∫ x in PDE.upperHalfPlane, (u₂Lim : E2 → ℝ) x) ≤ ν := by
    have hu12_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μU) (u₁ (φ k) + u₂ (φ k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μU) (u₁Lim + u₂Lim))) := by
      simpa only [map_add] using hu₁_weak.add hu₂_weak
    have hu12_coe : ∀ k, ((u₁ (φ k) + u₂ (φ k) : Lp ℝ 2 μU) : E2 → ℝ) =ᵐ[μU]
        fun x ↦ ω₁Star (φ k) x + ω₂Star (φ k) x := fun k ↦ by
      filter_upwards [Lp.coeFn_add (u₁ (φ k)) (u₂ (φ k)), hu₁_coe (φ k), hu₂_coe (φ k)]
        with x hadd hx1 hx2
      rw [hadd, Pi.add_apply, hx1, hx2]
    have hu12_nn : ∀ k, ∀ᵐ x ∂μU, 0 ≤ ((u₁ (φ k) + u₂ (φ k) : Lp ℝ 2 μU) : E2 → ℝ) x := fun k ↦
      (hu12_coe k).mono fun x hx ↦ hx ▸ add_nonneg (h1S_nn (φ k) x) (h2S_nn (φ k) x)
    have hw12 := integrableOn_weight_mul_and_le_of_weak
      (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ zero_le_one) hu12_nn hu12_weak hν.le
      (fun k ↦ ((memLp_one_iff_integrable.mp (h1S_1 (φ k))).add
        (memLp_one_iff_integrable.mp (h2S_1 (φ k)))).congr <|
        (hu12_coe k).symm.mono fun _ hx ↦ by dsimp only [Pi.add_apply]; rw [one_mul]; exact hx)
      (fun k ↦ by
        have hc : (∫ x in PDE.upperHalfPlane,
              1 * ((u₁ (φ k) + u₂ (φ k) : Lp ℝ 2 μU) : E2 → ℝ) x) =
            (∫ x in PDE.upperHalfPlane, ω₁Star (φ k) x) +
              ∫ x in PDE.upperHalfPlane, ω₂Star (φ k) x := by
          rw [← integral_add (memLp_one_iff_integrable.mp (h1S_1 (φ k)))
            (memLp_one_iff_integrable.mp (h2S_1 (φ k)))]
          exact integral_congr_ae ((hu12_coe k).mono fun _ hx ↦ by dsimp only; rw [one_mul, hx])
        rw [hc, h1S_mass (φ k), h2S_mass (φ k)]
        exact hmass_12 (φ k))
    have hlim_eq : (∫ x in PDE.upperHalfPlane, 1 * ((u₁Lim + u₂Lim : Lp ℝ 2 μU) : E2 → ℝ) x) =
        (∫ x in PDE.upperHalfPlane, (u₁Lim : E2 → ℝ) x) +
          ∫ x in PDE.upperHalfPlane, (u₂Lim : E2 → ℝ) x := by
      rw [← integral_add hmass₁_int hmass₂_int]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u₁Lim u₂Lim] with x hadd
      rw [one_mul, hadd, Pi.add_apply]
    exact hlim_eq ▸ hw12.2
  have hS_le_sum : supEnergy μ ν lam ≤
      qgswEnergy lam (u₁Lim : E2 → ℝ) + qgswEnergy lam (u₂Lim : E2 → ℝ) := by
    have hrhs_tend := (hE1_tend.add hE2_tend).add (htend_rem_tot.comp hφ.tendsto_atTop)
    have hle_raw := le_of_tendsto_of_tendsto (hE_lim.comp hφ.tendsto_atTop) hrhs_tend
      (Eventually.of_forall fun k ↦ hE_upper (φ k))
    linarith
  exact ⟨(u₁Lim : E2 → ℝ), (u₂Lim : E2 → ℝ), hω₁Lim_nn, hω₂Lim_nn, hmass₁_int, hmass₂_int,
    hω₁Lim1, hω₁Lim2, hω₂Lim1, hω₂Lim2, hmass₁_le, hmass₂_le, hmass_sum_lim,
    himp₁_lim_int, himp₂_lim_int, hα₁_le, hβ₁_le, hS_le_sum⟩

/-! ### 3. Theorem 5.1 Step 2: Exclusion of Dichotomy (`not_dichotomy_of_maximizing_sequence`) -/

/-- Exclusion of concentration-compactness dichotomy along maximizing sequences: for any sequence
`ω_k ≥ 0` a.e. on `Π` uniformly bounded in `L¹(Π)` (by `ν > 0`) and `L²(Π)` (by `C`) with
`impulseHalfPlane (ω_k) → μ` (`μ > 0`) and `qgswEnergy lam (ω_k) → supEnergy μ ν lam` (`1 < lam`),
the impulse density `x ↦ x₂ ω_k(x)` cannot split into two positive-mass pieces `ξ₁ k, ξ₂ k` on `Π`
with diverging support separation `d k → ∞`. -/
theorem not_dichotomy_of_maximizing_sequence
    {ω : ℕ → E2 → ℝ} {lam μ ν C : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν)
    (hω0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω k x)
    (hωLp : ∀ k, MemLp (ω k) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω k) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ k, IntegrableOn (fun x ↦ x 1 * ω k x) PDE.upperHalfPlane volume)
    (hmass : ∀ k, (∫ x in PDE.upperHalfPlane, ω k x) ≤ ν)
    (hL2 : ∀ k, (eLpNorm (ω k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp_lim : Tendsto (fun k ↦ impulseHalfPlane (ω k)) atTop (𝓝 μ))
    (hE_lim : Tendsto (fun k ↦ qgswEnergy lam (ω k)) atTop (𝓝 (supEnergy μ ν lam))) :
    ¬ (∃ α ∈ Ioo 0 μ, ∃ ξ₁ ξ₂ : ℕ → E2 → ℝ,
        (∀ k, IntegrableOn (ξ₁ k) PDE.upperHalfPlane volume ∧
          IntegrableOn (ξ₂ k) PDE.upperHalfPlane volume) ∧
        (∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane,
          0 ≤ ξ₁ k x ∧ 0 ≤ ξ₂ k x ∧ ξ₁ k x + ξ₂ k x ≤ x 1 * ω k x) ∧
        Tendsto (fun k ↦
          (∫ x in PDE.upperHalfPlane, |x 1 * ω k x - ξ₁ k x - ξ₂ k x|) +
            |α - ∫ x in PDE.upperHalfPlane, ξ₁ k x| +
            |μ - α - ∫ x in PDE.upperHalfPlane, ξ₂ k x|) atTop (𝓝 0) ∧
        ∃ d : ℕ → ℝ, Tendsto d atTop atTop ∧
          ∀ k, ∀ x ∈ Function.support (ξ₁ k), ∀ z ∈ Function.support (ξ₂ k),
            d k ≤ dist x z) := by
  rintro ⟨α, hα, ξ₁, ξ₂, hξ_int, hξ_bd, hξ_tend, d, hd_lim, hd_sep⟩
  obtain ⟨hα_pos, hα_lt⟩ := hα
  obtain ⟨-, -, hS_pos, -⟩ := supEnergy_pos_and_le hlam hμ hν
  obtain ⟨ω₁Lim, ω₂Lim, hω₁Lim_nn, hω₂Lim_nn, hmass₁_int, hmass₂_int,
      hω₁Lim1, hω₁Lim2, hω₂Lim1, hω₂Lim2, hmass₁_le, hmass₂_le, hmass_sum_lim,
      himp₁_lim_int, himp₂_lim_int, hα₁_le, hβ₁_le, hS_le_sum⟩ :=
    exists_weak_limits_of_dichotomy hlam hμ hν ⟨hα_pos, hα_lt⟩ hω0 hωLp himp hmass hL2
      himp_lim hE_lim hξ_int hξ_bd hξ_tend hd_lim hd_sep
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  set α₁ : ℝ := impulseHalfPlane ω₁Lim
  set β₁ : ℝ := impulseHalfPlane ω₂Lim
  set ν₁ : ℝ := ∫ x in PDE.upperHalfPlane, ω₁Lim x
  set ν₂ : ℝ := ∫ x in PDE.upperHalfPlane, ω₂Lim x
  have hα₁_nn : 0 ≤ α₁ := by
    rw [show α₁ = ∫ x in PDE.upperHalfPlane, x 1 * ω₁Lim x from impulseHalfPlane_def ω₁Lim]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω₁Lim_nn] with x hxU hx
    exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx
  have hβ₁_nn : 0 ≤ β₁ := by
    rw [show β₁ = ∫ x in PDE.upperHalfPlane, x 1 * ω₂Lim x from impulseHalfPlane_def ω₂Lim]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω₂Lim_nn] with x hxU hx
    exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx
  have hα₁_pos : 0 < α₁ := by
    rcases hα₁_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hE1_0 := qgswEnergy_eq_zero_of_impulse_zero lam hω₁Lim_nn himp₁_lim_int h0.symm
      have hβ₁_pos : 0 < β₁ := by
        rcases hβ₁_nn.eq_or_lt with hb0 | hbpos
        · have hE2_0 := qgswEnergy_eq_zero_of_impulse_zero lam hω₂Lim_nn himp₂_lim_int hb0.symm
          linarith
        · exact hbpos
      obtain ⟨-, hbdd₂, -, -⟩ := supEnergy_pos_and_le hlam hβ₁_pos hν
      have hadm₂ : ω₂Lim ∈ admissibleSet β₁ ν := by
        rw [mem_admissibleSet_iff]
        exact ⟨hω₂Lim2, hω₂Lim1, himp₂_lim_int, hω₂Lim_nn, rfl, hmass₂_le⟩
      have hle_sup₂ : qgswEnergy lam ω₂Lim ≤ supEnergy β₁ ν lam := by
        rw [supEnergy_def]; exact le_csSup hbdd₂ ⟨ω₂Lim, hadm₂, rfl⟩
      have hlt_mu : supEnergy β₁ ν lam < supEnergy μ ν lam :=
        supEnergy_strictMono_mu hlam hν hβ₁_pos (by linarith)
      linarith
    · exact hpos
  have hβ₁_pos : 0 < β₁ := by
    rcases hβ₁_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hE2_0 := qgswEnergy_eq_zero_of_impulse_zero lam hω₂Lim_nn himp₂_lim_int h0.symm
      obtain ⟨-, hbdd₁, -, -⟩ := supEnergy_pos_and_le hlam hα₁_pos hν
      have hadm₁ : ω₁Lim ∈ admissibleSet α₁ ν := by
        rw [mem_admissibleSet_iff]
        exact ⟨hω₁Lim2, hω₁Lim1, himp₁_lim_int, hω₁Lim_nn, rfl, hmass₁_le⟩
      have hle_sup₁ : qgswEnergy lam ω₁Lim ≤ supEnergy α₁ ν lam := by
        rw [supEnergy_def]; exact le_csSup hbdd₁ ⟨ω₁Lim, hadm₁, rfl⟩
      have hlt_mu : supEnergy α₁ ν lam < supEnergy μ ν lam :=
        supEnergy_strictMono_mu hlam hν hα₁_pos (by linarith)
      linarith
    · exact hpos
  have hν₁_pos : 0 < ν₁ := by
    rcases (integral_nonneg_of_ae hω₁Lim_nn).eq_or_lt with h0 | hpos
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hω₁Lim_nn hmass₁_int).mp h0.symm
      have himp0 : α₁ = 0 := by
        rw [show α₁ = ∫ x in PDE.upperHalfPlane, x 1 * ω₁Lim x from impulseHalfPlane_def ω₁Lim]
        have hm0 : (fun x : E2 ↦ x 1 * ω₁Lim x) =ᵐ[μU] 0 :=
          hae0.mono fun _ hx ↦ by simp [hx]
        simpa using integral_congr_ae hm0
      linarith
    · exact hpos
  have hν₂_pos : 0 < ν₂ := by
    rcases (integral_nonneg_of_ae hω₂Lim_nn).eq_or_lt with h0 | hpos
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hω₂Lim_nn hmass₂_int).mp h0.symm
      have himp0 : β₁ = 0 := by
        rw [show β₁ = ∫ x in PDE.upperHalfPlane, x 1 * ω₂Lim x from impulseHalfPlane_def ω₂Lim]
        have hm0 : (fun x : E2 ↦ x 1 * ω₂Lim x) =ᵐ[μU] 0 :=
          hae0.mono fun _ hx ↦ by simp [hx]
        simpa using integral_congr_ae hm0
      linarith
    · exact hpos
  obtain ⟨-, hbdd_α₁, -, -⟩ := supEnergy_pos_and_le hlam hα₁_pos hν₁_pos
  obtain ⟨-, hbdd_β₁, -, -⟩ := supEnergy_pos_and_le hlam hβ₁_pos hν₂_pos
  have hE1_le : qgswEnergy lam ω₁Lim ≤ supEnergy α₁ ν₁ lam := by
    rw [supEnergy_def]
    refine le_csSup hbdd_α₁ ⟨ω₁Lim, ?_, rfl⟩
    rw [mem_admissibleSet_iff]
    exact ⟨hω₁Lim2, hω₁Lim1, himp₁_lim_int, hω₁Lim_nn, rfl, le_rfl⟩
  have hE2_le : qgswEnergy lam ω₂Lim ≤ supEnergy β₁ ν₂ lam := by
    rw [supEnergy_def]
    refine le_csSup hbdd_β₁ ⟨ω₂Lim, ?_, rfl⟩
    rw [mem_admissibleSet_iff]
    exact ⟨hω₂Lim2, hω₂Lim1, himp₂_lim_int, hω₂Lim_nn, rfl, le_rfl⟩
  exact strict_subadditivity_supEnergy_contradiction (μ := μ) hlam hν hα₁_pos hβ₁_pos
    hν₁_pos hν₂_pos hmass_sum_lim (by linarith) (by linarith)

end Papers.arxiv_2206_02174

end
