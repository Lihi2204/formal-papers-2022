module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2204_04336.Properties
public import PaperLib.Probability.Copula.Archimedean.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bivariate Finite-Generator Archimedean Rigidity in `𝒞`

This module formalizes the bivariate (`d = 2`) finite-generator case of the Corollary in
Section 2.2 of Lalancette and Zimmerman (`arXiv:2204.04336`, lines 183–191): no copula
$C_f \in \mathcal{C}$ with $d = 2$ can equal a finite-generator Archimedean copula
`Copula.ofFiniteArchimedean φ hφ`.

## Main declarations

* `Papers.arxiv_2204_04336.copulaOfDensity_two_eq_primitive_sub`: lower-triangle primitive
  representation $C_f(u, v) = H(u + v) - H(u) - H(v)$ for $u + v \le 1$.
* `Papers.arxiv_2204_04336.not_mem_copulaFamily_two_of_equivBivariate_eq_ofFiniteArchimedean`:
  non-Archimedean rigidity in $d = 2$ for finite Archimedean generators.

## Source correspondence

Corresponds to `copula_density.tex`, Section 2.2, lines 183–191
(together with the standing convention $d \ge 2$ at line 103).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

/-- Lower-triangle representation of the bivariate copula `C_f`: for `0 ≤ u`, `0 ≤ v`, and
`u + v ≤ 1`, `C_f(u, v) = H(u + v) - H(u) - H(v)` where `H(t) = ∫_0^t ∫_0^s f(r) dr ds`. -/
theorem copulaOfDensity_two_eq_primitive_sub {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huv : u + v ≤ 1) :
    let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f₀ s
    let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, F s
    copulaOfDensity 2 le_rfl f hf
        ![⟨u, ⟨hu0, by linarith⟩⟩, ⟨v, ⟨hv0, by linarith⟩⟩] =
      H (u + v) - H u - H v := by
  intro f₀ F H
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hf₀_int.intervalIntegrable) 0
  rw [copulaOfDensity_eq_setIntegral]
  let e := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hpre : e ⁻¹' (Set.univ.pi fun k : Fin 2 ↦
      Set.Icc (0 : ℝ)
        ((![⟨u, ⟨hu0, by linarith⟩⟩, ⟨v, ⟨hv0, by linarith⟩⟩] k : unitInterval) : ℝ)) =
      Set.Icc (0 : ℝ) u ×ˢ Set.Icc (0 : ℝ) v := by
    ext ⟨x, y⟩
    simp only [e, Set.mem_preimage, MeasurableEquiv.piFinTwo_symm_apply, Set.mem_univ_pi,
      Fin.forall_fin_two, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_prod]
  have hint : Integrable (fun p : ℝ × ℝ ↦ copulaDensityReal f (e p))
      ((volume.restrict (Set.Icc (0 : ℝ) u)).prod (volume.restrict (Set.Icc (0 : ℝ) v))) := by
    rw [Measure.prod_restrict, ← hpre]
    refine (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      ((integrableOn_copulaDensityReal hf 2).mono_set fun z hz ↦ ?_)
    rw [mem_unitCube]; rw [Set.mem_univ_pi] at hz
    intro k
    fin_cases k
    · obtain ⟨hz0_ge, hz0_le⟩ := hz 0
      simp only [Matrix.cons_val_zero] at hz0_ge hz0_le
      exact ⟨hz0_ge, hz0_le.trans (by linarith)⟩
    · obtain ⟨hz1_ge, hz1_le⟩ := hz 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hz1_ge hz1_le
      exact ⟨hz1_ge, hz1_le.trans (by linarith)⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) u)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) v)) := ⟨by simp⟩
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding (copulaDensityReal f) _, hpre,
    ← Measure.prod_restrict, integral_prod _ hint]
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) u,
      (∫ y in Set.Icc (0 : ℝ) v, copulaDensityReal f (e (x, y))) = F (x + v) - F x := by
    intro x hx
    have hcongr : ∀ᵐ y ∂volume, y ∈ Set.Icc (0 : ℝ) v →
        copulaDensityReal f (e (x, y)) = f₀ (x + y) := by
      have hae : ∀ᵐ y ∂volume, y ≠ 1 - x := ae_iff.mpr (by simp)
      filter_upwards [hae] with y hy hymem
      have hlt1 : x + y < 1 :=
        lt_of_le_of_ne (by linarith [hx.2, hymem.2]) fun heq ↦ hy (by linarith)
      have hmem01 : x + y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hymem.1], hlt1.le⟩
      simp only [e, copulaDensityReal_apply, MeasurableEquiv.piFinTwo_symm_apply, Fin.sum_univ_two,
        Fin.cons_zero, Fin.cons_one, f₀, Set.indicator_of_mem hmem01]
      rw [Int.fract_eq_self.mpr ⟨hmem01.1, hlt1⟩]
    rw [setIntegral_congr_ae measurableSet_Icc hcongr,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hv0]
    have hshift : (∫ y in (0 : ℝ)..v, f₀ (y + x)) = ∫ s in x..(x + v), f₀ s := by
      have h1 := intervalIntegral.integral_comp_add_right f₀ x (a := 0) (b := v)
      simp only [zero_add] at h1
      rw [add_comm v x] at h1
      exact h1
    have hsub_add : (∫ s in (0 : ℝ)..x, f₀ s) + (∫ s in x..(x + v), f₀ s) =
        ∫ s in (0 : ℝ)..(x + v), f₀ s :=
      intervalIntegral.integral_add_adjacent_intervals
        hf₀_int.intervalIntegrable hf₀_int.intervalIntegrable
    have hcomm : (∫ y in (0 : ℝ)..v, f₀ (x + y)) = ∫ y in (0 : ℝ)..v, f₀ (y + x) :=
      intervalIntegral.integral_congr fun y _ ↦ by ring_nf
    rw [hcomm, hshift]; dsimp only [F]; linarith
  have hint_add_F : IntervalIntegrable (fun x : ℝ ↦ F (x + v)) volume 0 u :=
    (hF_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 u
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hu0,
    intervalIntegral.integral_sub hint_add_F (hF_cont.intervalIntegrable 0 u)]
  have hshiftH : (∫ x in (0 : ℝ)..u, F (x + v)) = ∫ s in v..(u + v), F s := by
    simp [zero_add]
  have hsubH : (∫ s in (0 : ℝ)..v, F s) + (∫ s in v..(u + v), F s) =
      ∫ s in (0 : ℝ)..(u + v), F s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 v) (hF_cont.intervalIntegrable v (u + v))
  rw [hshiftH]; dsimp only [H]; linarith

/-- Helper deriving `False` once a finite Archimedean generator `φ` is affine with slope `-m`
around its zero-divisor `z` (`2 * z < 1`) and `C(x, y) = H (x + y)` on `(0, 2 * z)²`. -/
private lemma finiteArchimedean_contradiction_of_affine_slope
    {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanGenerator φ)
    (z : unitInterval) (hz0 : (0 : ℝ) < (z : ℝ)) (hz1 : (z : ℝ) < 1)
    (h2z_lt1 : 2 * (z : ℝ) < 1) (H : ℝ → ℝ)
    (hφ_sum_eq : ∀ {u₁ v₁ u₂ v₂ : unitInterval},
      0 < Copula.ofFiniteArchimedean φ hφ u₁ v₁ →
      Copula.ofFiniteArchimedean φ hφ u₁ v₁ = Copula.ofFiniteArchimedean φ hφ u₂ v₂ →
      φ u₁ + φ v₁ = φ u₂ + φ v₂)
    (hcop_H : ∀ {x y : ℝ} (hx0 : 0 ≤ x) (hx_t₀ : x < 2 * (z : ℝ))
      (hy0 : 0 ≤ y) (hy_t₀ : y < 2 * (z : ℝ)),
      2 * (z : ℝ) < x + y → x + y ≤ 1 →
      0 < Copula.ofFiniteArchimedean φ hφ ⟨x, ⟨hx0, hx_t₀.le.trans h2z_lt1.le⟩⟩
        ⟨y, ⟨hy0, hy_t₀.le.trans h2z_lt1.le⟩⟩ ∧
      Copula.ofFiniteArchimedean φ hφ ⟨x, ⟨hx0, hx_t₀.le.trans h2z_lt1.le⟩⟩
        ⟨y, ⟨hy0, hy_t₀.le.trans h2z_lt1.le⟩⟩ = H (x + y))
    {d₀ m : ℝ} (hd₀_pos : 0 < d₀)
    (hL2_mem : (z : ℝ) - d₀ ∈ Set.Icc (0 : ℝ) 1)
    (hR1_mem : (z : ℝ) + d₀ ∈ Set.Icc (0 : ℝ) 1)
    (hR2_mem : (z : ℝ) + 2 * d₀ ∈ Set.Icc (0 : ℝ) 1)
    (hsl_L_z : -m ≤ (φ z - φ ((z : ℝ) - d₀)) / ((z : ℝ) - ((z : ℝ) - d₀)))
    (hsl_z_R : (φ z - φ ((z : ℝ) - d₀)) / ((z : ℝ) - ((z : ℝ) - d₀)) ≤
      (φ ((z : ℝ) + d₀) - φ z) / (((z : ℝ) + d₀) - (z : ℝ)))
    (hsl_R : (φ ((z : ℝ) + 2 * d₀) - φ ((z : ℝ) + d₀)) /
      (((z : ℝ) + 2 * d₀) - ((z : ℝ) + d₀)) = -m)
    (hsl_z_d0 : (φ ((z : ℝ) + d₀) - φ z) / (((z : ℝ) + d₀) - (z : ℝ)) = -m)
    (hz_val : φ z = φ 0 / 2) :
    False := by
  have hconv := hφ.convexOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz_mem : (z : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0.le, hz1.le⟩
  let t₀ : ℝ := 2 * (z : ℝ)
  have hsymm_le : ∀ s ∈ Set.Ioo (0 : ℝ) z, φ ((z : ℝ) - s) + φ ((z : ℝ) + s) ≤ φ 0 := by
    intro s hs
    let δ : ℝ := min (((z : ℝ) - s) / 2) (min (d₀ / 4) ((1 - t₀) / 2))
    have hδ0 : 0 < δ := lt_min (by linarith only [hs.2])
      (lt_min (by linarith only [hd₀_pos]) (by linarith only [h2z_lt1]))
    have hδ_zs : δ < (z : ℝ) - s := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hs.2])
    have hδ_d0 : δ < d₀ :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [hd₀_pos])
    have hδ_t0 : t₀ + δ < 1 := by
      have h1 : δ ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [h1, h2z_lt1]
    have h1 := hcop_H (x := (z : ℝ) - s) (y := (z : ℝ) + s + δ)
      (by linarith only [hs.2]) (by linarith only [hz0, hs.1])
      (by linarith only [hz0, hs.1, hδ0]) (by linarith only [hδ_zs])
      (by linarith only [hδ0]) (by linarith only [hδ_t0])
    have h2 := hcop_H (x := (z : ℝ)) (y := (z : ℝ) + δ)
      (by linarith only [hz0]) (by linarith only [hz0])
      (by linarith only [hz0, hδ0]) (by linarith only [hδ_zs, hs.1])
      (by linarith only [hδ0]) (by linarith only [hδ_t0])
    have hsum_eq : ((z : ℝ) - s) + ((z : ℝ) + s + δ) = (z : ℝ) + ((z : ℝ) + δ) := by ring
    have hcop_eq : Copula.ofFiniteArchimedean φ hφ
        ⟨(z : ℝ) - s, ⟨by linarith only [hs.2], by linarith only [hs.1, hz1]⟩⟩
        ⟨(z : ℝ) + s + δ, ⟨by linarith only [hz0, hs.1, hδ0], by linarith only [hs.2, hδ_t0]⟩⟩ =
        Copula.ofFiniteArchimedean φ hφ
        ⟨(z : ℝ), ⟨hz0.le, hz1.le⟩⟩
        ⟨(z : ℝ) + δ, ⟨by linarith only [hz0, hδ0], by linarith only [hz0, hδ_t0]⟩⟩ := by
      rw [h1.2, h2.2, hsum_eq]
    have hφ_eq := hφ_sum_eq h1.1 hcop_eq
    dsimp only at hφ_eq
    have hzd_mem : (z : ℝ) + δ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hz0, hδ0], by linarith only [hz0, hδ_t0]⟩
    have hsl_zd := hconv.slope_mono_adjacent hz_mem hR1_mem
      (y := (z : ℝ) + δ) (by linarith only [hδ0]) (by linarith only [hδ_d0])
    rw [div_le_div_iff₀ (by linarith only [hδ0]) (by linarith only [hδ_d0])] at hsl_zd
    have hden_zd1 : ((z : ℝ) + δ) - (z : ℝ) = δ := by ring
    have hden_zd2 : ((z : ℝ) + d₀) - ((z : ℝ) + δ) = d₀ - δ := by ring
    rw [hden_zd1, hden_zd2] at hsl_zd
    have hm_zd0 : φ ((z : ℝ) + d₀) - φ z = -m * d₀ := by
      have hd0_ne : ((z : ℝ) + d₀) - (z : ℝ) ≠ 0 := by linarith only [hd₀_pos]
      have h := (div_eq_iff hd0_ne).mp hsl_z_d0
      linarith only [h]
    have hφ_zd_le : φ ((z : ℝ) + δ) ≤ φ z - m * δ := by nlinarith
    have hzs_mem : (z : ℝ) + s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hz0, hs.1], by linarith only [hs.2, h2z_lt1]⟩
    have hzsd_mem : (z : ℝ) + s + δ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hz0, hs.1, hδ0], by linarith only [hs.2, hδ_t0]⟩
    have hsl_zsd : -m ≤ (φ ((z : ℝ) + s + δ) - φ ((z : ℝ) + s)) /
        (((z : ℝ) + s + δ) - ((z : ℝ) + s)) := by
      rcases lt_trichotomy d₀ s with hds | rfl | hsd
      · have h1' := hconv.slope_mono_adjacent hz_mem hzs_mem
          (y := (z : ℝ) + d₀) (by linarith only [hd₀_pos]) (by linarith only [hds])
        have h2' := hconv.slope_mono_adjacent hR1_mem hzsd_mem
          (y := (z : ℝ) + s) (by linarith only [hds]) (by linarith only [hδ0])
        rw [hsl_z_d0] at h1'; exact h1'.trans h2'
      · have h1' := hconv.slope_mono_adjacent hz_mem hzsd_mem
          (y := (z : ℝ) + d₀) (by linarith only [hd₀_pos]) (by linarith only [hδ0])
        rw [hsl_z_d0] at h1'; exact h1'
      · have hsl_Lz_eq : (φ z - φ ((z : ℝ) - d₀)) / ((z : ℝ) - ((z : ℝ) - d₀)) = -m :=
          le_antisymm (hsl_z_R.trans hsl_z_d0.le) hsl_L_z
        have h1' := hconv.slope_mono_adjacent hL2_mem hzs_mem
          (y := (z : ℝ)) (by linarith only [hd₀_pos]) (by linarith only [hs.1])
        have h2' := hconv.slope_mono_adjacent hz_mem hR1_mem
          (y := (z : ℝ) + s) (by linarith only [hs.1]) (by linarith only [hsd])
        have h3' := hconv.slope_mono_adjacent hzs_mem hR2_mem
          (y := (z : ℝ) + d₀) (by linarith only [hsd]) (by linarith only [hd₀_pos])
        rw [hsl_Lz_eq] at h1'; rw [hsl_R] at h3'
        have hsl_zs : (φ ((z : ℝ) + s) - φ z) / (((z : ℝ) + s) - (z : ℝ)) = -m :=
          le_antisymm (h2'.trans h3') h1'
        have h4' := hconv.slope_mono_adjacent hz_mem hzsd_mem
          (y := (z : ℝ) + s) (by linarith only [hs.1]) (by linarith only [hδ0])
        rw [hsl_zs] at h4'; exact h4'
    rw [le_div_iff₀ (by linarith only [hδ0])] at hsl_zsd
    have hden_zsd : ((z : ℝ) + s + δ) - ((z : ℝ) + s) = δ := by ring
    rw [hden_zsd] at hsl_zsd
    linarith only [hφ_eq, hφ_zd_le, hsl_zsd, hden_zsd, hz_val]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := hφ.isFiniteArchimedeanPreGenerator.continuousOn
  have h2z_mem : 2 * (z : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hz0], by linarith only [h2z_lt1]⟩
  have h_sub_tendsto : Tendsto (fun s : ℝ ↦ (z : ℝ) - s) (𝓝[<] (z : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ (z : ℝ) - s) (𝓝 (z : ℝ)) (𝓝 ((z : ℝ) - (z : ℝ))) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h_add_tendsto : Tendsto (fun s : ℝ ↦ (z : ℝ) + s) (𝓝[<] (z : ℝ)) (𝓝 (2 * (z : ℝ))) := by
    have h1 : Tendsto (fun s : ℝ ↦ (z : ℝ) + s) (𝓝 (z : ℝ)) (𝓝 ((z : ℝ) + (z : ℝ))) :=
      tendsto_const_nhds.add tendsto_id
    have h2z : (z : ℝ) + (z : ℝ) = 2 * (z : ℝ) := (two_mul _).symm
    rw [h2z] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h_maps_sub : MapsTo (fun s : ℝ ↦ (z : ℝ) - s) (Set.Ioo (0 : ℝ) z) (Set.Icc 0 1) :=
    fun s hs ↦ ⟨by linarith only [hs.2], by linarith only [hs.1, hz1]⟩
  have h_maps_add : MapsTo (fun s : ℝ ↦ (z : ℝ) + s) (Set.Ioo (0 : ℝ) z) (Set.Icc 0 1) :=
    fun s hs ↦ ⟨by linarith only [hs.1, hz0], by linarith only [hs.2, h2z_lt1]⟩
  have hioo_mem : Set.Ioo (0 : ℝ) z ∈ 𝓝[<] (z : ℝ) := Ioo_mem_nhdsLT hz0
  have ht_sub : Tendsto (fun s : ℝ ↦ φ ((z : ℝ) - s)) (𝓝[<] (z : ℝ)) (𝓝 (φ 0)) :=
    (hφ_cont 0 h0_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_sub_tendsto
        (Eventually.mono hioo_mem h_maps_sub))
  have ht_add : Tendsto (fun s : ℝ ↦ φ ((z : ℝ) + s)) (𝓝[<] (z : ℝ)) (𝓝 (φ (2 * (z : ℝ)))) :=
    (hφ_cont (2 * (z : ℝ)) h2z_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_add_tendsto
        (Eventually.mono hioo_mem h_maps_add))
  have hle_lim : φ 0 + φ (2 * (z : ℝ)) ≤ φ 0 :=
    le_of_tendsto (ht_sub.add ht_add) (Eventually.mono hioo_mem hsymm_le)
  have hgt_0 : 0 < φ (2 * (z : ℝ)) := lt_of_le_of_lt
    (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨zero_le_one, le_rfl⟩)
    (hφ.isFiniteArchimedeanPreGenerator.strictAntiOn
      h2z_mem ⟨zero_le_one, le_rfl⟩ (by linarith only [h2z_lt1]))
  linarith only [hle_lim, hgt_0]

/-- Helper for `not_mem_copulaFamily_two_of_equivBivariate_eq_ofFiniteArchimedean` in the
boundary case where the zero-set supremum of the cumulative primitive `F` equals `2 * z < 1`. -/
private lemma finiteArchimedean_not_eq_of_primitive_zero_eq_two_mul
    {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanGenerator φ)
    {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (harch : MultivariateCopula.equivBivariate (copulaOfDensity 2 le_rfl f hf) =
      Copula.ofFiniteArchimedean φ hφ)
    (z : unitInterval) (hz0 : (0 : ℝ) < (z : ℝ)) (hz1 : (z : ℝ) < 1)
    (hz_eq_zd : z = archimedeanZeroDivisor φ hφ.isFiniteArchimedeanPreGenerator)
    (h2z_lt1 : 2 * (z : ℝ) < 1)
    (hH_zero_2z : ∀ s ∈ Set.Icc (0 : ℝ) (2 * (z : ℝ)),
      (∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, (Set.Icc (0 : ℝ) 1).indicator f u) = 0)
    (hH_gt_2z : ∀ {t : ℝ}, 2 * (z : ℝ) < t → t ≤ 1 →
      0 < ∫ r in (0 : ℝ)..t, ∫ u in (0 : ℝ)..r, (Set.Icc (0 : ℝ) 1).indicator f u) :
    False := by
  let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f₀ s
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, F s
  let t₀ : ℝ := 2 * (z : ℝ)
  let b : ℝ := min (2 * (z : ℝ)) (1 / 2)
  have hzb : (z : ℝ) < b := lt_min (by linarith) (by linarith)
  have hb1 : b ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hφ_sum_eq : ∀ {u₁ v₁ u₂ v₂ : unitInterval},
      0 < Copula.ofFiniteArchimedean φ hφ u₁ v₁ →
      Copula.ofFiniteArchimedean φ hφ u₁ v₁ = Copula.ofFiniteArchimedean φ hφ u₂ v₂ →
      φ u₁ + φ v₁ = φ u₂ + φ v₂ := by
    intro u₁ v₁ u₂ v₂ hpos1 heq12
    have hlt1 : φ u₁ + φ v₁ < φ 0 := by
      by_contra hge; push Not at hge
      rw [Copula.ofFiniteArchimedean_apply, archimedeanOp_def,
        archimedeanPseudoInv_eq_zero_of_ge hφ.isFiniteArchimedeanPreGenerator hge] at hpos1
      linarith
    have hlt2 : φ u₂ + φ v₂ < φ 0 := by
      by_contra hge; push Not at hge
      have hpos2 : 0 < Copula.ofFiniteArchimedean φ hφ u₂ v₂ := by linarith
      rw [Copula.ofFiniteArchimedean_apply, archimedeanOp_def,
        archimedeanPseudoInv_eq_zero_of_ge hφ.isFiniteArchimedeanPreGenerator hge] at hpos2
      linarith
    have hnn1 : 0 ≤ φ u₁ + φ v₁ :=
      add_nonneg (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨u₁.2.1, u₁.2.2⟩)
        (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨v₁.2.1, v₁.2.2⟩)
    have hnn2 : 0 ≤ φ u₂ + φ v₂ :=
      add_nonneg (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨u₂.2.1, u₂.2.2⟩)
        (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨v₂.2.1, v₂.2.2⟩)
    rw [Copula.ofFiniteArchimedean_apply, archimedeanOp_def,
      Copula.ofFiniteArchimedean_apply, archimedeanOp_def] at heq12
    have happ := congrArg φ heq12
    rw [apply_archimedeanPseudoInv hφ.isFiniteArchimedeanPreGenerator hnn1,
      apply_archimedeanPseudoInv hφ.isFiniteArchimedeanPreGenerator hnn2,
      min_eq_left hlt1.le, min_eq_left hlt2.le] at happ
    exact happ
  have hcop_H : ∀ {x y : ℝ} (hx0 : 0 ≤ x) (hx_t₀ : x < t₀) (hy0 : 0 ≤ y) (hy_t₀ : y < t₀),
      t₀ < x + y → x + y ≤ 1 →
      0 < Copula.ofFiniteArchimedean φ hφ ⟨x, ⟨hx0, hx_t₀.le.trans h2z_lt1.le⟩⟩
        ⟨y, ⟨hy0, hy_t₀.le.trans h2z_lt1.le⟩⟩ ∧
      Copula.ofFiniteArchimedean φ hφ ⟨x, ⟨hx0, hx_t₀.le.trans h2z_lt1.le⟩⟩
        ⟨y, ⟨hy0, hy_t₀.le.trans h2z_lt1.le⟩⟩ = H (x + y) := by
    intro x y hx0 hx_t₀ hy0 hy_t₀ hgt hle1
    let ux : unitInterval := ⟨x, ⟨hx0, hx_t₀.le.trans h2z_lt1.le⟩⟩
    let uy : unitInterval := ⟨y, ⟨hy0, hy_t₀.le.trans h2z_lt1.le⟩⟩
    have hev := congrFun (congrFun
      (congrArg (fun C : Copula ↦ (C : unitInterval → unitInterval → ℝ)) harch) ux) uy
    rw [MultivariateCopula.equivBivariate_apply] at hev
    have hp := copulaOfDensity_two_eq_primitive_sub hf ux.2.1 uy.2.1
      (by dsimp [ux, uy]; exact hle1)
    change copulaOfDensity 2 le_rfl f hf ![ux, uy] =
      H ((ux : ℝ) + (uy : ℝ)) - H (ux : ℝ) - H (uy : ℝ) at hp
    have hsum : (ux : ℝ) + (uy : ℝ) = x + y := rfl
    rw [hsum] at hp
    dsimp only [H, F, f₀] at hp
    rw [hH_zero_2z (ux : ℝ) ⟨ux.2.1, hx_t₀.le⟩,
      hH_zero_2z (uy : ℝ) ⟨uy.2.1, hy_t₀.le⟩, sub_zero, sub_zero] at hp
    rw [hp] at hev
    exact ⟨by rw [← hev]; exact hH_gt_2z hgt hle1, hev.symm⟩
  -- Midpoint affinity of `φ` on `(z + d₀, z + 3d₀)` where `d₀ = min ((b - z) / 4) (z / 2)`
  let d₀ : ℝ := min ((b - (z : ℝ)) / 4) ((z : ℝ) / 2)
  have hd₀_pos : 0 < d₀ := lt_min (by linarith) (by linarith)
  have hd₀_bz : 4 * d₀ ≤ b - (z : ℝ) := by
    have := min_le_left ((b - (z : ℝ)) / 4) ((z : ℝ) / 2); dsimp [d₀]; linarith
  have hd₀_z : 2 * d₀ ≤ (z : ℝ) := by
    have := min_le_right ((b - (z : ℝ)) / 4) ((z : ℝ) / 2); dsimp [d₀]; linarith
  have hmid_step : φ ((z : ℝ) + 3 * d₀) + φ ((z : ℝ) + d₀) = 2 * φ ((z : ℝ) + 2 * d₀) := by
    have h1 := hcop_H (x := (z : ℝ) + 3 * d₀) (y := (z : ℝ) + d₀)
      (by linarith) (by linarith [min_le_left (2 * (z : ℝ)) (1 / 2)])
      (by linarith) (by linarith [min_le_left (2 * (z : ℝ)) (1 / 2)])
      (by linarith) (by linarith [min_le_right (2 * (z : ℝ)) (1 / 2)])
    have h2 := hcop_H (x := (z : ℝ) + 2 * d₀) (y := (z : ℝ) + 2 * d₀)
      (by linarith) (by linarith [min_le_left (2 * (z : ℝ)) (1 / 2)])
      (by linarith) (by linarith [min_le_left (2 * (z : ℝ)) (1 / 2)])
      (by linarith) (by linarith [min_le_right (2 * (z : ℝ)) (1 / 2)])
    have hsum_eq : ((z : ℝ) + 3 * d₀) + ((z : ℝ) + d₀) =
        ((z : ℝ) + 2 * d₀) + ((z : ℝ) + 2 * d₀) := by ring
    have hcop_eq : Copula.ofFiniteArchimedean φ hφ
        ⟨(z : ℝ) + 3 * d₀, ⟨by linarith, by linarith [hb1]⟩⟩
        ⟨(z : ℝ) + d₀, ⟨by linarith, by linarith [hb1]⟩⟩ =
        Copula.ofFiniteArchimedean φ hφ
        ⟨(z : ℝ) + 2 * d₀, ⟨by linarith, by linarith [hb1]⟩⟩
        ⟨(z : ℝ) + 2 * d₀, ⟨by linarith, by linarith [hb1]⟩⟩ := by
      rw [h1.2, h2.2, hsum_eq]
    have hs := hφ_sum_eq h1.1 hcop_eq
    dsimp only at hs; linarith
  let m : ℝ := (φ ((z : ℝ) + d₀) - φ ((z : ℝ) + 3 * d₀)) / (2 * d₀)
  have hφ_aff_right : ∀ δ : ℝ, 0 ≤ δ → δ ≤ d₀ →
      φ ((z : ℝ) + 2 * d₀ + δ) = φ ((z : ℝ) + 2 * d₀) - m * δ := by
    intro δ hδ0 hδd
    have hconv := hφ.convexOn
    have hz1_mem : (z : ℝ) + d₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hb1]⟩
    have hz2_mem : (z : ℝ) + 2 * d₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hb1]⟩
    have hz3_mem : (z : ℝ) + 3 * d₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hb1]⟩
    have hxu_mem : (z : ℝ) + 2 * d₀ + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hb1]⟩
    rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
    · simp
    · rcases eq_or_lt_of_le hδd with rfl | hδ_lt
      · have hadd3 : (z : ℝ) + 2 * d₀ + d₀ = (z : ℝ) + 3 * d₀ := by ring
        have hdiv : (φ ((z : ℝ) + d₀) - φ ((z : ℝ) + 3 * d₀)) / (2 * d₀) * d₀ =
            (φ ((z : ℝ) + d₀) - φ ((z : ℝ) + 3 * d₀)) / 2 := by field_simp
        rw [hadd3]; dsimp [m]; rw [hdiv]; linarith
      · have hsl1 := hconv.slope_mono_adjacent hz1_mem hxu_mem
          (y := (z : ℝ) + 2 * d₀) (by linarith) (by linarith)
        have hsl2 := hconv.slope_mono_adjacent hz2_mem hz3_mem
          (y := (z : ℝ) + 2 * d₀ + δ) (by linarith) (by linarith)
        have hsl_eq : (φ ((z : ℝ) + 2 * d₀) - φ ((z : ℝ) + d₀)) /
            (((z : ℝ) + 2 * d₀) - ((z : ℝ) + d₀)) = -m := by
          have hden : ((z : ℝ) + 2 * d₀) - ((z : ℝ) + d₀) = d₀ := by ring
          have hnum : φ ((z : ℝ) + 2 * d₀) - φ ((z : ℝ) + d₀) =
              -(φ ((z : ℝ) + d₀) - φ ((z : ℝ) + 3 * d₀)) / 2 := by linarith
          rw [hden, hnum]; dsimp [m]; ring
        have hm_d0 : φ ((z : ℝ) + 3 * d₀) - φ ((z : ℝ) + 2 * d₀) = -m * d₀ := by
          have hnum : φ ((z : ℝ) + 3 * d₀) - φ ((z : ℝ) + 2 * d₀) =
              -(φ ((z : ℝ) + d₀) - φ ((z : ℝ) + 3 * d₀)) / 2 := by linarith
          rw [hnum]; dsimp [m]; field_simp
        rw [hsl_eq] at hsl1
        rw [le_div_iff₀ (by linarith)] at hsl1
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at hsl2
        have hden1 : ((z : ℝ) + 2 * d₀ + δ) - ((z : ℝ) + 2 * d₀) = δ := by ring
        have hden2 : ((z : ℝ) + 3 * d₀) - ((z : ℝ) + 2 * d₀ + δ) = d₀ - δ := by ring
        rw [hden1] at hsl1; rw [hden1, hden2] at hsl2
        nlinarith
  -- Shift `δ ∈ (0, d₀ / 2)` onto `[z - 3d₀ / 2, z - d₀]` via `C_f = C_φ`
  have hφ_aff_left : ∀ δ : ℝ, 0 < δ → δ < d₀ / 2 →
      φ ((z : ℝ) - d₀ - δ) = φ ((z : ℝ) - d₀) + m * δ := by
    intro δ hδ0 hδd
    have h1 := hcop_H (x := (z : ℝ) - d₀) (y := (z : ℝ) + 2 * d₀ + δ)
      (by linarith) (by linarith)
      (by linarith) (by linarith [min_le_left (2 * (z : ℝ)) (1 / 2)])
      (by linarith) (by linarith [min_le_right (2 * (z : ℝ)) (1 / 2)])
    have h2 := hcop_H (x := (z : ℝ) - d₀ - δ) (y := (z : ℝ) + 2 * d₀ + 2 * δ)
      (by linarith) (by linarith)
      (by linarith) (by linarith [min_le_left (2 * (z : ℝ)) (1 / 2)])
      (by linarith) (by linarith [min_le_right (2 * (z : ℝ)) (1 / 2)])
    have hsum_eq : ((z : ℝ) - d₀) + ((z : ℝ) + 2 * d₀ + δ) =
        ((z : ℝ) - d₀ - δ) + ((z : ℝ) + 2 * d₀ + 2 * δ) := by ring
    have hcop_eq : Copula.ofFiniteArchimedean φ hφ
        ⟨(z : ℝ) - d₀, ⟨by linarith, by linarith⟩⟩
        ⟨(z : ℝ) + 2 * d₀ + δ, ⟨by linarith, by linarith [hb1]⟩⟩ =
        Copula.ofFiniteArchimedean φ hφ
        ⟨(z : ℝ) - d₀ - δ, ⟨by linarith, by linarith⟩⟩
        ⟨(z : ℝ) + 2 * d₀ + 2 * δ, ⟨by linarith, by linarith [hb1]⟩⟩ := by
      rw [h1.2, h2.2, hsum_eq]
    have hs := hφ_sum_eq h1.1 hcop_eq
    dsimp only at hs
    rw [hφ_aff_right δ hδ0.le (by linarith), hφ_aff_right (2 * δ) (by linarith) (by linarith)]
      at hs
    linarith
  let δ₁ : ℝ := d₀ / 4
  have hδ₁0 : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hδ₁d : δ₁ < d₀ / 2 := by dsimp [δ₁]; linarith
  have hconv := hφ.convexOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hL1_pos : (0 : ℝ) < (z : ℝ) - d₀ - δ₁ := by dsimp [δ₁]; linarith
  have hL1_mem : (z : ℝ) - d₀ - δ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hL1_pos.le, by linarith⟩
  have hL2_mem : (z : ℝ) - d₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz_mem : (z : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0.le, hz1.le⟩
  have hR1_mem : (z : ℝ) + d₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hb1]⟩
  have hR2_mem : (z : ℝ) + 2 * d₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hb1]⟩
  have hsl_L : (φ ((z : ℝ) - d₀) - φ ((z : ℝ) - d₀ - δ₁)) /
      (((z : ℝ) - d₀) - ((z : ℝ) - d₀ - δ₁)) = -m := by
    rw [hφ_aff_left δ₁ hδ₁0 hδ₁d]
    have hden : ((z : ℝ) - d₀) - ((z : ℝ) - d₀ - δ₁) = δ₁ := by ring
    rw [hden]; field_simp; ring
  have hsl_R : (φ ((z : ℝ) + 2 * d₀) - φ ((z : ℝ) + d₀)) /
      (((z : ℝ) + 2 * d₀) - ((z : ℝ) + d₀)) = -m := by
    have h := hφ_aff_right d₀ hd₀_pos.le le_rfl
    have hadd : (z : ℝ) + 2 * d₀ + d₀ = (z : ℝ) + 3 * d₀ := by ring
    have hden : ((z : ℝ) + 2 * d₀) - ((z : ℝ) + d₀) = d₀ := by ring
    rw [hadd] at h
    rw [hden]
    dsimp [m] at h ⊢
    field_simp at h ⊢
    linarith
  have hsl_L_z := hconv.slope_mono_adjacent hL1_mem hz_mem
    (y := (z : ℝ) - d₀) (by linarith) (by linarith)
  have hsl_z_R := hconv.slope_mono_adjacent hL2_mem hR1_mem
    (y := (z : ℝ)) (by linarith) (by linarith)
  have hsl_R_R := hconv.slope_mono_adjacent hz_mem hR2_mem
    (y := (z : ℝ) + d₀) (by linarith) (by linarith)
  rw [hsl_L] at hsl_L_z
  rw [hsl_R] at hsl_R_R
  have hsl_z_d0 : (φ ((z : ℝ) + d₀) - φ z) / (((z : ℝ) + d₀) - (z : ℝ)) = -m :=
    le_antisymm hsl_R_R (hsl_L_z.trans hsl_z_R)
  have hz_val : φ z = φ 0 / 2 := by
    rw [hz_eq_zd, coe_archimedeanZeroDivisor φ hφ.isFiniteArchimedeanPreGenerator]
    exact (apply_archimedeanPseudoInv hφ.isFiniteArchimedeanPreGenerator
      (by linarith [hφ.isFiniteArchimedeanPreGenerator.pos_zero])).trans
      (min_eq_left (by linarith [hφ.isFiniteArchimedeanPreGenerator.pos_zero]))
  exact finiteArchimedean_contradiction_of_affine_slope hφ z hz0 hz1 h2z_lt1 H hφ_sum_eq hcop_H
    hd₀_pos hL2_mem hR1_mem hR2_mem hsl_L_z hsl_z_R hsl_R hsl_z_d0 hz_val

/-- **Archimedean rigidity for `d = 2` (finite generators)**: no bivariate copula
`C ∈ copulaFamily 2 le_rfl` can equal `Copula.ofFiniteArchimedean φ hφ`. -/
theorem not_mem_copulaFamily_two_of_equivBivariate_eq_ofFiniteArchimedean
    {C : MultivariateCopula 2} (hC : C ∈ copulaFamily 2 le_rfl)
    {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanGenerator φ) :
    MultivariateCopula.equivBivariate C ≠ Copula.ofFiniteArchimedean φ hφ := by
  intro harch
  obtain ⟨f, hf, rfl⟩ := mem_copulaFamily.mp hC
  let z := archimedeanZeroDivisor φ hφ.isFiniteArchimedeanPreGenerator
  have hz := archimedeanZeroDivisor_mem_Ioo (φ := φ) hφ.isFiniteArchimedeanPreGenerator
  have hz0 : (0 : ℝ) < (z : ℝ) := hz.1
  have hz1 : (z : ℝ) < 1 := hz.2
  have hcz0 : copulaOfDensity 2 le_rfl f hf ![z, z] = 0 := by
    have hev := congrFun (congrFun
      (congrArg (fun C : Copula ↦ (C : unitInterval → unitInterval → ℝ)) harch) z) z
    rw [MultivariateCopula.equivBivariate_apply, Copula.ofFiniteArchimedean_apply,
      archimedeanOp_archimedeanZeroDivisor] at hev
    exact hev
  by_cases hz_half : 1 / 2 < (z : ℝ)
  · have hlow := Copula.frechetLower_le (MultivariateCopula.equivBivariate
      (copulaOfDensity 2 le_rfl f hf)) z z
    rw [MultivariateCopula.equivBivariate_apply, hcz0] at hlow
    have hpos : 0 < (z : ℝ) + (z : ℝ) - 1 := by linarith
    linarith [le_max_left ((z : ℝ) + (z : ℝ) - 1) 0]
  · push Not at hz_half
    let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f₀ s
    let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, F s
    have hf₀_int : Integrable f₀ volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
    have hF_cont : Continuous F :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hf₀_int.intervalIntegrable) 0
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 1 := by
      simp only [F, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set Ioc_ae_eq_Icc, f₀, setIntegral_indicator measurableSet_Icc,
        Set.inter_self]
      exact hf.integral_eq_one
    have hF_mono : MonotoneOn F (Set.Icc 0 1) := by
      intro a ha b hb hab
      simp only [F, intervalIntegral.integral_of_le ha.1, intervalIntegral.integral_of_le hb.1,
        setIntegral_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_mono_set hf₀_int.integrableOn
        (Eventually.of_forall fun s ↦ Set.indicator_nonneg (fun x hx ↦ hf.nonneg hx) s)
        (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans hab⟩)
    have hH_zero : H ((z : ℝ) + (z : ℝ)) - H z - H z = 0 := by
      have hp := copulaOfDensity_two_eq_primitive_sub hf z.2.1 z.2.1 (by linarith)
      dsimp only at hp
      have hvec : ![⟨(z : ℝ), ⟨z.2.1, z.2.2⟩⟩, ⟨(z : ℝ), ⟨z.2.1, z.2.2⟩⟩] = ![z, z] := rfl
      rw [hvec, hcz0] at hp
      linarith
    have hint_diff : (∫ x in Set.Icc (0 : ℝ) z, (F (x + z) - F x)) = 0 := by
      have hshift : (∫ x in (0 : ℝ)..(z : ℝ), F (x + z)) = ∫ s in (z : ℝ)..(2 * z), F s := by
        simp [zero_add, two_mul]
      have hadj : (∫ s in (0 : ℝ)..(z : ℝ), F s) + (∫ s in (z : ℝ)..(2 * z), F s) =
          ∫ s in (0 : ℝ)..(2 * z), F s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable 0 z) (hF_cont.intervalIntegrable z (2 * z))
      have hint_add_Fz : IntervalIntegrable (fun x : ℝ ↦ F (x + z)) volume 0 z :=
        (hF_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 z
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le z.2.1,
        intervalIntegral.integral_sub hint_add_Fz (hF_cont.intervalIntegrable 0 z), hshift]
      dsimp only [H] at hH_zero
      have h2z : (z : ℝ) + (z : ℝ) = 2 * (z : ℝ) := (two_mul _).symm
      rw [h2z] at hH_zero; linarith
    have hF_zero_2z : ∀ s ∈ Set.Icc (0 : ℝ) (2 * z), F s = 0 := by
      have hcont_d : ContinuousOn (fun x : ℝ ↦ F (x + z) - F x) (Set.Icc 0 z) :=
        ((hF_cont.comp (continuous_id.add continuous_const)).sub hF_cont).continuousOn
      have hnonneg_d : ∀ x ∈ Set.Icc (0 : ℝ) z, 0 ≤ F (x + z) - F x := fun x hx ↦
        sub_nonneg.mpr (hF_mono ⟨hx.1, hx.2.trans (by linarith)⟩
          ⟨by linarith [hx.1, z.2.1], by linarith [hx.2]⟩ (by linarith [z.2.1]))
      have hae_zero : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) z → F (x + z) - F x = 0 := by
        have h := (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Icc hnonneg_d)
          hcont_d.integrableOn_Icc).mp hint_diff
        rwa [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at h
      have hsub_zero : ∀ x ∈ Set.Icc (0 : ℝ) z, F (x + z) - F x = 0 := by
        intro x hx
        by_contra hne
        have hpos_x : 0 < F (x + z) - F x := lt_of_le_of_ne (hnonneg_d x hx) (Ne.symm hne)
        have hmem_nhds := (hcont_d x hx).preimage_mem_nhdsWithin (Ioi_mem_nhds hpos_x)
        rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
        obtain ⟨δ, hδ0, hδ⟩ := hmem_nhds
        let l : ℝ := max 0 (x - δ / 2)
        let r : ℝ := min (z : ℝ) (x + δ / 2)
        have hlr : l < r := max_lt
          (lt_min (by dsimp only [z]; exact hz.1) (by linarith [hx.1, hδ0]))
          (lt_min (by linarith [hx.2, hδ0]) (by linarith [hδ0]))
        have hsub_ball : Set.Ioo l r ⊆ Metric.ball x δ ∩ Set.Icc 0 z := by
          intro y hy
          have hyl : l < y := hy.1
          have hyr : y < r := hy.2
          refine ⟨Metric.mem_ball.mpr ?_, ⟨(le_max_left 0 _).trans hyl.le,
            hyr.le.trans (min_le_left _ _)⟩⟩
          rw [Real.dist_eq, abs_lt]
          have h1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right 0 _) hyl
          have h2 : y < x + δ / 2 := lt_of_lt_of_le hyr (min_le_right _ _)
          constructor <;> linarith
        have hae_ioo : ∀ᵐ y ∂volume, y ∈ Set.Ioo l r → False := by
          filter_upwards [hae_zero] with y hy hymem
          have hmem_icc : y ∈ Set.Icc (0 : ℝ) z := (hsub_ball hymem).2
          have hpos_y : 0 < F (y + z) - F y := hδ (hsub_ball hymem)
          linarith [hy hmem_icc]
        have hnull : volume (Set.Ioo l r) = 0 :=
          measure_mono_null (s := Set.Ioo l r) (t := {y | ¬(y ∈ Set.Ioo l r → False)})
            (fun y hy h ↦ h hy) (ae_iff.mp hae_ioo)
        rw [Real.volume_Ioo] at hnull
        simp only [ENNReal.ofReal_eq_zero, sub_nonpos] at hnull
        linarith
      have hFz0 : F z = 0 := by
        have := hsub_zero 0 ⟨le_rfl, z.2.1⟩
        rw [zero_add, hF0, sub_zero] at this; exact this
      intro s hs
      by_cases hsz : s ≤ z
      · have h1 : 0 ≤ F s := by
          rw [← hF0]; exact hF_mono ⟨le_rfl, zero_le_one⟩ ⟨hs.1, by linarith⟩ hs.1
        have h2 : F s ≤ 0 := by rw [← hFz0]; exact hF_mono ⟨hs.1, by linarith⟩ ⟨z.2.1, z.2.2⟩ hsz
        linarith
      · push Not at hsz
        have hsz_mem : s - z ∈ Set.Icc (0 : ℝ) z := ⟨by linarith, by linarith [hs.2]⟩
        have h1 : 0 ≤ F (s - z) := by
          rw [← hF0]
          exact hF_mono ⟨le_rfl, zero_le_one⟩ ⟨hsz_mem.1, by linarith [hsz_mem.2]⟩ hsz_mem.1
        have h2 : F (s - z) ≤ 0 := by
          rw [← hFz0]; exact hF_mono ⟨hsz_mem.1, by linarith [hsz_mem.2]⟩ ⟨z.2.1, z.2.2⟩ hsz_mem.2
        have hdiff0 := hsub_zero (s - z) hsz_mem
        rw [sub_add_cancel] at hdiff0; linarith
    -- Define `t₀ = sSup {t ∈ [0, 1] | F t = 0}`; show `2z = t₀ < 1` and reach contradiction
    let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | F t = 0}
    let t₀ : ℝ := sSup Z
    have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hF0⟩
    have hZ_bdd : BddAbove Z := ⟨1, fun _ ht ↦ ht.1.2⟩
    have ht₀_mem : t₀ ∈ Z := IsClosed.csSup_mem
      ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).inter (isClosed_eq hF_cont continuous_const))
      hZ_ne hZ_bdd
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ by
      have := ht₀_mem.2; rw [h1, hF1] at this; norm_num at this
    have h2z_le_t₀ : 2 * (z : ℝ) ≤ t₀ :=
      le_csSup hZ_bdd ⟨⟨by linarith [z.2.1], by linarith⟩,
        hF_zero_2z (2 * z) ⟨by linarith [z.2.1], le_rfl⟩⟩
    have hF_pos_gt : ∀ {s : ℝ}, t₀ < s → s ≤ 1 → 0 < F s := by
      intro s hst hs1
      by_contra hle
      have h0_le_s : (0 : ℝ) ≤ s := by linarith [ht₀_mem.1.1]
      have hFs0 : F s = 0 := le_antisymm (not_lt.mp hle)
        (by rw [← hF0]; exact hF_mono ⟨le_rfl, zero_le_one⟩ ⟨h0_le_s, hs1⟩ h0_le_s)
      have hs_le_t₀ : s ≤ t₀ := le_csSup hZ_bdd ⟨⟨h0_le_s, hs1⟩, hFs0⟩
      linarith
    have hH_zero_t₀ : ∀ s ∈ Set.Icc (0 : ℝ) t₀, H s = 0 := by
      intro s hs
      have hzero_F : ∀ r ∈ Set.Icc (0 : ℝ) s, F r = 0 := by
        intro r hr
        have h1 : 0 ≤ F r := by
          rw [← hF0]
          exact hF_mono ⟨le_rfl, zero_le_one⟩ ⟨hr.1, hr.2.trans (hs.2.trans ht₀_mem.1.2)⟩ hr.1
        have h2 : F r ≤ 0 := by
          rw [← ht₀_mem.2]
          exact hF_mono ⟨hr.1, hr.2.trans (hs.2.trans ht₀_mem.1.2)⟩ ht₀_mem.1 (hr.2.trans hs.2)
        linarith
      simp only [H, intervalIntegral.integral_of_le hs.1, setIntegral_congr_set Ioc_ae_eq_Icc]
      rw [setIntegral_congr_fun measurableSet_Icc hzero_F]
      simp
    by_cases h2z_lt : 2 * (z : ℝ) < t₀
    · let u : unitInterval := ⟨t₀ / 2, ⟨by linarith [ht₀_mem.1.1], by linarith [ht₀_mem.1.2]⟩⟩
      have hu_gt_z : z < u := Subtype.mk_lt_mk.mpr (by linarith)
      have hu_lt_t₀ : (u : ℝ) < t₀ := by change t₀ / 2 < t₀; linarith [ht₀_mem.1.1]
      have hcop0 : copulaOfDensity 2 le_rfl f hf ![u, u] = 0 := by
        have hp := copulaOfDensity_two_eq_primitive_sub hf u.2.1 u.2.1
          (by dsimp [u]; linarith [ht₀_mem.1.2])
        change copulaOfDensity 2 le_rfl f hf ![u, u] =
          H ((u : ℝ) + (u : ℝ)) - H (u : ℝ) - H (u : ℝ) at hp
        have hsum : (u : ℝ) + (u : ℝ) = t₀ := by dsimp [u]; ring
        rw [hsum, hH_zero_t₀ t₀ ⟨ht₀_mem.1.1, le_rfl⟩,
          hH_zero_t₀ (u : ℝ) ⟨u.2.1, hu_lt_t₀.le⟩] at hp
        linarith
      have hφ_lt : φ u + φ u < φ 0 := by
        have hlt1 : φ u < φ z := hφ.isFiniteArchimedeanPreGenerator.strictAntiOn
          ⟨z.2.1, z.2.2⟩ ⟨u.2.1, u.2.2⟩ hu_gt_z
        have hz_eq : φ z = φ 0 / 2 := by
          dsimp only [z]
          rw [coe_archimedeanZeroDivisor φ hφ.isFiniteArchimedeanPreGenerator]
          exact (apply_archimedeanPseudoInv hφ.isFiniteArchimedeanPreGenerator
            (by linarith [hφ.isFiniteArchimedeanPreGenerator.pos_zero])).trans
            (min_eq_left (by linarith [hφ.isFiniteArchimedeanPreGenerator.pos_zero]))
        linarith
      have hcop_pos : 0 < Copula.ofFiniteArchimedean φ hφ u u := by
        rw [Copula.ofFiniteArchimedean_apply, archimedeanOp_def]
        by_contra hle
        have h0 : archimedeanPseudoInv φ (φ u + φ u) = 0 := le_antisymm (not_lt.mp hle)
          (archimedeanPseudoInv_nonneg hφ.isFiniteArchimedeanPreGenerator
            (add_nonneg (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨u.2.1, u.2.2⟩)
              (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨u.2.1, u.2.2⟩)))
        have hle_iff := (archimedeanPseudoInv_le_iff hφ.isFiniteArchimedeanPreGenerator
          (add_nonneg (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨u.2.1, u.2.2⟩)
            (hφ.isFiniteArchimedeanPreGenerator.apply_nonneg ⟨u.2.1, u.2.2⟩))
          ⟨le_rfl, zero_le_one⟩).mp h0.le
        linarith
      have hev := congrFun (congrFun
        (congrArg (fun C : Copula ↦ (C : unitInterval → unitInterval → ℝ)) harch) u) u
      rw [MultivariateCopula.equivBivariate_apply, hcop0] at hev
      linarith
    · have ht₀_eq : t₀ = 2 * (z : ℝ) := le_antisymm (not_lt.mp h2z_lt) h2z_le_t₀
      have hH_gt_of_gt : ∀ {t : ℝ}, t₀ < t → t ≤ 1 → 0 < H t := by
        intro t ht0 ht1
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable (μ := volume) 0 t₀)
          (hF_cont.intervalIntegrable (μ := volume) t₀ t)
        have h0_t₀ : (∫ s in (0 : ℝ)..t₀, F s) = 0 := hH_zero_t₀ t₀ ⟨ht₀_mem.1.1, le_rfl⟩
        dsimp only [H] at h0_t₀ ⊢
        rw [h0_t₀, zero_add] at hadj
        let mid : ℝ := (t₀ + t) / 2
        have hadj2 := intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable (μ := volume) t₀ mid)
          (hF_cont.intervalIntegrable (μ := volume) mid t)
        have hnonneg1 : 0 ≤ ∫ s in t₀..mid, F s := by
          refine intervalIntegral.integral_nonneg (by dsimp [mid]; linarith) fun s hs ↦ ?_
          rw [← hF0]
          exact hF_mono ⟨le_rfl, zero_le_one⟩
            ⟨by linarith [ht₀_mem.1.1, hs.1], by dsimp [mid] at hs; linarith [hs.2]⟩
            (by linarith [ht₀_mem.1.1, hs.1])
        have hpos_mid : 0 < F mid := hF_pos_gt (by dsimp [mid]; linarith) (by dsimp [mid]; linarith)
        have hmono2 : (∫ s in mid..t, F mid) ≤ ∫ s in mid..t, F s := by
          refine intervalIntegral.integral_mono_on (by dsimp [mid]; linarith)
            intervalIntegrable_const (hF_cont.intervalIntegrable _ _) fun s hs ↦ ?_
          exact hF_mono ⟨by dsimp [mid]; linarith [ht₀_mem.1.1], by dsimp [mid]; linarith⟩
            ⟨by dsimp [mid] at hs; linarith [ht₀_mem.1.1, hs.1], hs.2.trans ht1⟩ hs.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono2
        have hpos2 : 0 < (t - mid) * F mid := mul_pos (by dsimp [mid]; linarith) hpos_mid
        linarith
      exact finiteArchimedean_not_eq_of_primitive_zero_eq_two_mul hφ hf harch z hz0 hz1 rfl
        (ht₀_eq ▸ ht₀_lt1) (ht₀_eq ▸ hH_zero_t₀) (fun ht0 ht1 ↦ hH_gt_of_gt (ht₀_eq ▸ ht0) ht1)

end Papers.arxiv_2204_04336
