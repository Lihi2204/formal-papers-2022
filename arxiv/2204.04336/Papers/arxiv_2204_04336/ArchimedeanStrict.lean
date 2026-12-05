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
public import Papers.arxiv_2204_04336.Regularity
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace

import PaperLib.Probability.Copula.Multivariate.Calculus
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bivariate Strict-Laplace Archimedean Rigidity in `𝒞`

This module formalizes the bivariate (`d = 2`) strict-Laplace case of the Corollary in
Section 2.2 of Lalancette and Zimmerman (`arXiv:2204.04336`, lines 183–191): if a bivariate
copula $C_f \in \mathcal{C}$ is Archimedean with a strict Laplace-type generator $\psi$, then
$C_f = \Pi_2$.

Convexity of $\psi^{-1}$ on $(0, 1]$ together with continuous differentiability of $C_f$
(`Papers.arxiv_2204_04336.Regularity`) forces $\psi^{-1}$ to be everywhere differentiable on
$(0, 1)$, $(\psi^{-1})'(u) F(u) = c_0 < 0$ for $F(t) = \int_0^t f(s)\,ds$, Cauchy additivity
$F(u + v) = F(u) + F(v)$ on $u + v \le 1$, and hence $F(t) = t$ and $C_f = \Pi_2$.

## Main declarations

* `Papers.arxiv_2204_04336.eq_indep_of_mem_copulaFamily_two_of_equivBivariate_eq_ofStrictLaplace`:
  if $C \in \mathcal{C}_2$ has `equivBivariate C = Copula.ofStrictLaplace ψ hψ`, then
  $C = \Pi_2$.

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

private lemma convexOn_strictLaplaceInv {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    ConvexOn ℝ (Set.Ioc (0 : ℝ) 1) (strictLaplaceInv ψ) := by
  refine ⟨convex_Ioc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hsum_nn : 0 ≤ a * strictLaplaceInv ψ u₁ + b * strictLaplaceInv ψ u₂ :=
    add_nonneg (mul_nonneg ha (strictLaplaceInv_nonneg hψ hu₁.1))
      (mul_nonneg hb (strictLaplaceInv_nonneg hψ hu₂.1))
  have hψ_le : ψ (a * strictLaplaceInv ψ u₁ + b * strictLaplaceInv ψ u₂) ≤ a * u₁ + b * u₂ := by
    calc ψ (a * strictLaplaceInv ψ u₁ + b * strictLaplaceInv ψ u₂)
        ≤ a * ψ (strictLaplaceInv ψ u₁) + b * ψ (strictLaplaceInv ψ u₂) := by
          simpa only [smul_eq_mul] using hψ.convexOn.2
            (strictLaplaceInv_nonneg hψ hu₁.1) (strictLaplaceInv_nonneg hψ hu₂.1) ha hb hab
      _ = a * u₁ + b * u₂ := by
          rw [apply_strictLaplaceInv hψ hu₁, apply_strictLaplaceInv hψ hu₂]
  rw [strictLaplaceInv_def]
  exact csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨hsum_nn, hψ_le⟩

private lemma rightDeriv_strictLaplaceInv_neg {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    derivWithin (strictLaplaceInv ψ) (Set.Ioi x) x < 0 := by
  have hg_conv := convexOn_strictLaplaceInv hψ
  have hx_int : x ∈ interior (Set.Ioc (0 : ℝ) 1) := by rw [interior_Ioc]; exact hx
  have hslope := hg_conv.rightDeriv_le_slope_of_mem_interior hx_int ⟨zero_lt_one, le_rfl⟩ hx.2
  rw [slope_def_field, strictLaplaceInv_one hψ] at hslope
  have hpos := strictLaplaceInv_pos hψ hx
  have hsl_neg : (0 - strictLaplaceInv ψ x) / (1 - x) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith [hx.2])
  linarith

private lemma firstPartialCopula_two_eq_integral_Icc (f : ℝ → ℝ) (t u : ℝ) :
    firstPartialCopula f 0 ![t, u] = ∫ s in Set.Icc (0 : ℝ) u, f (Int.fract (s + t)) := by
  let J : Finset (Fin 2) := Finset.univ.erase (0 : Fin 2)
  let e : Fin 1 ≃ J :=
    { toFun := fun _ ↦ ⟨1, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        fin_cases x
        · exact False.elim (Finset.notMem_erase 0 _ hx)
        · rfl) }
  let ψ₁ : (Fin 1 → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) e
  let ψ₂ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let ψ : ℝ ≃ᵐ (J → ℝ) := ψ₂.symm.trans ψ₁
  have hmp : MeasurePreserving ψ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) e).comp
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hψ_apply : ∀ (s : ℝ) (j : J), ψ s j = s := by
    intro s j
    obtain ⟨r, rfl⟩ := e.surjective j
    change Equiv.piCongrLeft (fun _ : J ↦ ℝ) e (ψ₂.symm s) (e r) = s
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hpre : ψ ⁻¹' (Set.univ.pi fun i : J ↦ Set.Icc (0 : ℝ) (![t, u] i.1)) =
      Set.Icc (0 : ℝ) u := by
    ext s
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h ↦ ?_, fun hs j ↦ ?_⟩
    · simpa [hψ_apply s ⟨1, by decide⟩] using h ⟨1, by decide⟩
    · have hj : j.1 = 1 := by
        rcases j with ⟨x, hx⟩
        fin_cases x
        · exact False.elim (Finset.notMem_erase 0 _ hx)
        · rfl
      rw [hψ_apply s j, hj]
      exact hs
  rw [firstPartialCopula_def, sliceBoxIntegral_def,
    ← hmp.setIntegral_preimage_emb ψ.measurableEmbedding
      (fun z : J → ℝ ↦ copulaDensityReal f (mergeSlice J z fun k ↦ ![t, u] k.1)) _, hpre]
  congr 1 with s
  rw [copulaDensityReal_apply, Fin.sum_univ_two]
  have h0 : (0 : Fin 2) ∉ J := Finset.notMem_erase 0 _
  have h1 : (1 : Fin 2) ∈ J := by decide
  rw [mergeSlice_of_notMem _ _ _ h0, mergeSlice_of_mem _ _ _ h1, hψ_apply s ⟨1, h1⟩]
  simp [add_comm]

private lemma firstPartialCopula_two_of_add_le_one {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u + v ≤ 1) :
    firstPartialCopula f 0 ![u, v] =
      (∫ s in (0 : ℝ)..(u + v), (Set.Icc (0 : ℝ) 1).indicator f s) -
        ∫ s in (0 : ℝ)..u, (Set.Icc (0 : ℝ) 1).indicator f s := by
  let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
  rw [firstPartialCopula_two_eq_integral_Icc]
  have hcongr : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) v → f (Int.fract (s + u)) = f₀ (s + u) := by
    have hae : ∀ᵐ s ∂volume, s ≠ 1 - u := ae_iff.mpr (by simp)
    filter_upwards [hae] with s hs hsmem
    have hlt1 : s + u < 1 := lt_of_le_of_ne (by linarith [hsmem.2]) fun heq ↦ hs (by linarith)
    have hmem : s + u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1, hsmem.1], hlt1.le⟩
    rw [Int.fract_eq_self.mpr ⟨hmem.1, hlt1⟩]
    exact (Set.indicator_of_mem hmem f).symm
  rw [setIntegral_congr_ae measurableSet_Icc hcongr,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hv.1]
  have hshift : (∫ s in (0 : ℝ)..v, f₀ (s + u)) = ∫ r in u..(u + v), f₀ r := by
    have h := intervalIntegral.integral_comp_add_right f₀ u (a := 0) (b := v)
    simp only [zero_add] at h
    rwa [add_comm v u] at h
  have hadj : (∫ r in (0 : ℝ)..u, f₀ r) + (∫ r in u..(u + v), f₀ r) =
      ∫ r in (0 : ℝ)..(u + v), f₀ r :=
    intervalIntegral.integral_add_adjacent_intervals
      hf₀_int.intervalIntegrable hf₀_int.intervalIntegrable
  rw [hshift]
  dsimp only [f₀]
  linarith

private lemma firstPartialCopula_two_of_one_le_add {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : 1 ≤ u + v) :
    firstPartialCopula f 0 ![u, v] =
      1 - (∫ s in (0 : ℝ)..u, (Set.Icc (0 : ℝ) 1).indicator f s) +
        ∫ s in (0 : ℝ)..(u + v - 1), (Set.Icc (0 : ℝ) 1).indicator f s := by
  let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
  rw [firstPartialCopula_two_eq_integral_Icc]
  have hf_int_fr : IntegrableOn (fun s ↦ f (Int.fract (s + u))) (Set.Icc (0 : ℝ) v) := by
    have h1 := integrableOn_Icc_fract_add_const hf.integrableOn u
    have hsub : Set.Icc (0 : ℝ) v ⊆ Set.Icc (0 : ℝ) 1 := fun _ hs ↦ ⟨hs.1, hs.2.trans hv.2⟩
    simpa only [add_comm] using h1.mono_set hsub
  have h1u0 : 0 ≤ 1 - u := by linarith [hu.2]
  have h1uv : 1 - u ≤ v := by linarith
  have hsplit : (∫ s in Set.Icc (0 : ℝ) v, f (Int.fract (s + u))) =
      (∫ s in Set.Icc (0 : ℝ) (1 - u), f (Int.fract (s + u))) +
        ∫ s in Set.Icc (1 - u) v, f (Int.fract (s + u)) := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hv.1,
      ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 - u) (c := v)
        (hf_int_fr.mono_set (fun _ hs ↦ ⟨hs.1, hs.2.trans h1uv⟩) |> fun h ↦
          intervalIntegrable_iff_integrableOn_Icc_of_le h1u0 |>.mpr h)
        (hf_int_fr.mono_set (fun _ hs ↦ ⟨h1u0.trans hs.1, hs.2⟩) |> fun h ↦
          intervalIntegrable_iff_integrableOn_Icc_of_le h1uv |>.mpr h),
      intervalIntegral.integral_of_le h1u0, intervalIntegral.integral_of_le h1uv,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hint1 : (∫ s in Set.Icc (0 : ℝ) (1 - u), f (Int.fract (s + u))) =
      1 - ∫ s in (0 : ℝ)..u, f₀ s := by
    have hcongr1 : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) (1 - u) →
        f (Int.fract (s + u)) = f₀ (s + u) := by
      have hae : ∀ᵐ s ∂volume, s ≠ 1 - u := ae_iff.mpr (by simp)
      filter_upwards [hae] with s hs hsmem
      have hlt1 : s + u < 1 := lt_of_le_of_ne (by linarith [hsmem.2]) fun heq ↦ hs (by linarith)
      have hmem : s + u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1, hsmem.1], hlt1.le⟩
      rw [Int.fract_eq_self.mpr ⟨hmem.1, hlt1⟩]
      exact (Set.indicator_of_mem hmem f).symm
    rw [setIntegral_congr_ae measurableSet_Icc hcongr1,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le h1u0]
    have hshift1 : (∫ s in (0 : ℝ)..(1 - u), f₀ (s + u)) = ∫ r in u..1, f₀ r := by
      have h := intervalIntegral.integral_comp_add_right f₀ u (a := 0) (b := 1 - u)
      simp only [zero_add, sub_add_cancel] at h
      exact h
    have hadj1 : (∫ r in (0 : ℝ)..u, f₀ r) + (∫ r in u..1, f₀ r) = ∫ r in (0 : ℝ)..1, f₀ r :=
      intervalIntegral.integral_add_adjacent_intervals
        hf₀_int.intervalIntegrable hf₀_int.intervalIntegrable
    have hF1 : (∫ r in (0 : ℝ)..1, f₀ r) = 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
      dsimp only [f₀]
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_self]
      exact hf.integral_eq_one
    rw [hshift1]
    linarith
  have hint2 : (∫ s in Set.Icc (1 - u) v, f (Int.fract (s + u))) =
      ∫ s in (0 : ℝ)..(u + v - 1), f₀ s := by
    have hcongr2 : ∀ᵐ s ∂volume, s ∈ Set.Icc (1 - u) v →
        f (Int.fract (s + u)) = f₀ (s + (u - 1)) := by
      have hae : ∀ᵐ s ∂volume, s ≠ 2 - u := ae_iff.mpr (by simp)
      filter_upwards [hae] with s hs hsmem
      have hlt2 : s + u - 1 < 1 :=
        lt_of_le_of_ne (by linarith [hsmem.2, hu.2, hv.2]) fun heq ↦ hs (by linarith)
      have hge0 : 0 ≤ s + u - 1 := by linarith [hsmem.1]
      have hmem : s + (u - 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hshift_int : s + u = (s + (u - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
      rw [hshift_int, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact (Set.indicator_of_mem hmem f).symm
    rw [setIntegral_congr_ae measurableSet_Icc hcongr2,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le h1uv]
    have h := intervalIntegral.integral_comp_add_right f₀ (u - 1) (a := 1 - u) (b := v)
    have ha : 1 - u + (u - 1) = 0 := by ring
    have hb : v + (u - 1) = u + v - 1 := by ring
    rwa [ha, hb] at h
  rw [hsplit, hint1, hint2]

private lemma strictLaplaceInv_copulaFun_eq {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : MultivariateCopula.equivBivariate (copulaOfDensity 2 le_rfl f hf) =
      Copula.ofStrictLaplace ψ hψ)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let g : ℝ → ℝ := strictLaplaceInv ψ
    let Cfun : ℝ → ℝ → ℝ := fun a b ↦
      copulaOfDensity 2 le_rfl f hf (fun i ↦ Set.projIcc 0 1 zero_le_one (![a, b] i))
    Cfun x y ∈ Set.Ioo (0 : ℝ) 1 ∧ g (Cfun x y) = g x + g y := by
  intro g Cfun
  let xU : unitInterval := ⟨x, hx.1.le, hx.2.le⟩
  let yU : unitInterval := ⟨y, hy.1.le, hy.2.le⟩
  have hproj : (fun i : Fin 2 ↦ Set.projIcc 0 1 zero_le_one (![x, y] i)) = ![xU, yU] := by
    ext i
    fin_cases i
    · simp [xU, Set.coe_projIcc, min_eq_right hx.2.le, max_eq_right hx.1.le]
    · simp [yU, Set.coe_projIcc, min_eq_right hy.2.le, max_eq_right hy.1.le]
  have hev := congrFun (congrFun
    (congrArg (fun C : Copula ↦ (C : unitInterval → unitInterval → ℝ)) harch) xU) yU
  rw [MultivariateCopula.equivBivariate_apply, Copula.ofStrictLaplace_apply_of_pos hψ hx.1 hy.1]
    at hev
  have hcfun : Cfun x y = copulaOfDensity 2 le_rfl f hf ![xU, yU] := by
    dsimp only [Cfun]
    rw [hproj]
  have hy0_mem : Cfun x y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hcfun, hev]
    have hsum_pos : 0 < g x + g y :=
      add_pos (strictLaplaceInv_pos hψ hx) (strictLaplaceInv_pos hψ hy)
    refine ⟨hψ.apply_pos hsum_pos.le, ?_⟩
    rw [← hψ.map_zero]
    exact hψ.strictAntiOn le_rfl hsum_pos.le hsum_pos
  have hg_id : g (Cfun x y) = g x + g y := by
    rw [hcfun, hev]
    exact strictLaplaceInv_apply_self hψ
      (add_nonneg (strictLaplaceInv_nonneg hψ hx.1) (strictLaplaceInv_nonneg hψ hy.1))
  exact ⟨hy0_mem, hg_id⟩

private lemma deriv_eq_mul_of_copula_eq_strictLaplace {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : MultivariateCopula.equivBivariate (copulaOfDensity 2 le_rfl f hf) =
      Copula.ofStrictLaplace ψ hψ)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    let g : ℝ → ℝ := strictLaplaceInv ψ
    let R : ℝ → ℝ := fun x ↦ derivWithin g (Set.Ioi x) x
    let Cfun : ℝ → ℝ → ℝ := fun x y ↦
      copulaOfDensity 2 le_rfl f hf (fun i ↦ Set.projIcc 0 1 zero_le_one (![x, y] i))
    0 < firstPartialCopula f 0 ![u, v] ∧
      R u = R (Cfun u v) * firstPartialCopula f 0 ![u, v] := by
  intro g R Cfun
  have hC_eq : ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
      Cfun x y ∈ Set.Ioo (0 : ℝ) 1 ∧ g (Cfun x y) = g x + g y :=
    fun hx hy ↦ strictLaplaceInv_copulaFun_eq hf hψ harch hx hy
  let C2 := copulaOfDensity 2 le_rfl f hf
  let φ : ℝ → ℝ := fun t ↦ Cfun t v
  let p : ℝ := firstPartialCopula f 0 ![u, v]
  have huv_vSet : (![u, v] : Fin 2 → ℝ) ∈ vSet 2 0 := by
    rw [mem_vSet]
    refine ⟨fun i ↦ ?_, hu⟩
    fin_cases i
    · exact ⟨hu.1.le, hu.2.le⟩
    · exact ⟨hv.1.le, hv.2.le⟩
  have hφ_eq_upd : φ = fun t : ℝ ↦
      C2 (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update ![u, v] 0 t i)) := by
    ext t; simp only [φ, Cfun, C2]
    congr 2; ext i; fin_cases i <;> rfl
  have hφ_deriv : HasDerivAt φ p u := by
    rw [hφ_eq_upd]
    exact hasDerivAt_copulaOfDensityFun le_rfl hf 0 ![u, v] huv_vSet
  have hφ_strictMono : ∀ {t : ℝ}, t ∈ Set.Ioo u 1 → φ u < φ t := by
    intro t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans ht.1, ht.2⟩
    let uU : unitInterval := ⟨u, hu.1.le, hu.2.le⟩
    let tU : unitInterval := ⟨t, ht01.1.le, ht01.2.le⟩
    let vU : unitInterval := ⟨v, hv.1.le, hv.2.le⟩
    have hle : φ u ≤ φ t := by
      have hpu : (fun i : Fin 2 ↦ Set.projIcc 0 1 zero_le_one (![u, v] i)) =
          Function.update ![uU, vU] 0 uU := by
        ext i; fin_cases i
        · simp [uU, Set.coe_projIcc, min_eq_right hu.2.le, max_eq_right hu.1.le]
        · simp [vU, Set.coe_projIcc, min_eq_right hv.2.le, max_eq_right hv.1.le]
      have hpt : (fun i : Fin 2 ↦ Set.projIcc 0 1 zero_le_one (![t, v] i)) =
          Function.update ![uU, vU] 0 tU := by
        ext i; fin_cases i
        · simp [tU, Set.coe_projIcc, min_eq_right ht01.2.le, max_eq_right ht01.1.le]
        · simp [vU, Set.coe_projIcc, min_eq_right hv.2.le, max_eq_right hv.1.le]
      change C2 (fun i ↦ Set.projIcc 0 1 zero_le_one (![u, v] i)) ≤
        C2 (fun i ↦ Set.projIcc 0 1 zero_le_one (![t, v] i))
      rw [hpu, hpt]
      exact C2.mono_update ![uU, vU] 0 (Subtype.mk_le_mk.mpr ht.1.le)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h1 := (hC_eq hu hv).2
    have h2 := (hC_eq ht01 hv).2
    have hgu : g u = g t := by
      change g (φ u) = g u + g v at h1
      change g (φ t) = g t + g v at h2
      linarith [congrArg g heq]
    have hgt : g t < g u :=
      strictAntiOn_strictLaplaceInv hψ ⟨hu.1, hu.2.le⟩ ⟨ht01.1, ht01.2.le⟩ ht.1
    linarith
  have hg_conv := convexOn_strictLaplaceInv hψ
  have hu_int : u ∈ interior (Set.Ioc (0 : ℝ) 1) := by rw [interior_Ioc]; exact hu
  have hCu_int : Cfun u v ∈ interior (Set.Ioc (0 : ℝ) 1) := by
    rw [interior_Ioc]; exact (hC_eq hu hv).1
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
    refine firstPartialCopula_mem_Icc le_rfl hf 0 fun i ↦ ?_
    fin_cases i
    · exact ⟨hu.1.le, hu.2.le⟩
    · exact ⟨hv.1.le, hv.2.le⟩
  have hslope_mul_eq : ∀ {t : ℝ}, t ∈ Set.Ioo u 1 →
      slope g (φ u) (φ t) * slope φ u t = slope g u t := by
    intro t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans ht.1, ht.2⟩
    have hne_φ : φ t - φ u ≠ 0 := sub_ne_zero.mpr (hφ_strictMono ht).ne'
    have hnum : g (φ t) - g (φ u) = g t - g u := by
      have h1 := (hC_eq hu hv).2
      have h2 := (hC_eq ht01 hv).2
      change g (φ u) = g u + g v at h1
      change g (φ t) = g t + g v at h2
      linarith
    simp only [slope_def_field]
    rw [div_mul_div_cancel₀ hne_φ, hnum]
  have hp_pos : 0 < p := by
    by_contra hp_le
    have hp0 : p = 0 := le_antisymm (not_lt.mp hp_le) hp_mem.1
    have h_ev : ∀ᶠ t in 𝓝[>] u, R (Cfun u v) * slope φ u t ≤ slope g u t := by
      filter_upwards [Ioo_mem_nhdsGT hu.2] with t ht
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans ht.1, ht.2⟩
      have hsl_le := hg_conv.rightDeriv_le_slope_of_mem_interior hCu_int
        (Ioo_subset_Ioc_self (hC_eq ht01 hv).1) (hφ_strictMono ht)
      have hsl_φ_nn : 0 ≤ slope φ u t := by
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hφ_strictMono ht).le) (sub_nonneg.mpr ht.1.le)
      have hmul := mul_le_mul_of_nonneg_right hsl_le hsl_φ_nn
      dsimp only [R]
      change derivWithin g (Set.Ioi (φ u)) (φ u) * slope φ u t ≤
        slope g (φ u) (φ t) * slope φ u t at hmul
      rwa [hslope_mul_eq ht] at hmul
    have ht_lhs : Tendsto (fun t ↦ R (Cfun u v) * slope φ u t) (𝓝[>] u) (𝓝 (0 : ℝ)) := by
      have ht_φ : Tendsto (slope φ u) (𝓝[>] u) (𝓝 p) :=
        (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
          (nhdsWithin_mono u fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      simpa [hp0] using tendsto_const_nhds.mul ht_φ
    have ht_rhs : Tendsto (slope g u) (𝓝[>] u) (𝓝 (R u)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hu_int)
    have h0le := le_of_tendsto_of_tendsto ht_lhs ht_rhs h_ev
    exact absurd h0le (not_le_of_gt (rightDeriv_strictLaplaceInv_neg hψ hu))
  refine ⟨hp_pos, ?_⟩
  have ht_φ_within : Tendsto φ (𝓝[>] u) (𝓝[>] (φ u)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hφ_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT hu.2] with t ht
    exact Set.mem_Ioi.mpr (hφ_strictMono ht)
  have ht_g_φ : Tendsto (fun t ↦ slope g (φ u) (φ t)) (𝓝[>] u) (𝓝 (R (φ u))) :=
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hCu_int)).comp ht_φ_within
  have ht_φ : Tendsto (slope φ u) (𝓝[>] u) (𝓝 p) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
      (nhdsWithin_mono u fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have ht_prod : Tendsto (slope g u) (𝓝[>] u) (𝓝 (R (φ u) * p)) := by
    refine (ht_g_φ.mul ht_φ).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu.2] with t ht
    exact hslope_mul_eq ht
  have ht_R : Tendsto (slope g u) (𝓝[>] u) (𝓝 (R u)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hu_int)
  exact tendsto_nhds_unique ht_R ht_prod

private lemma hasDerivAt_strictLaplaceInv {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : MultivariateCopula.equivBivariate (copulaOfDensity 2 le_rfl f hf) =
      Copula.ofStrictLaplace ψ hψ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (strictLaplaceInv ψ)
      (derivWithin (strictLaplaceInv ψ) (Set.Ioi u) u) u := by
  let g : ℝ → ℝ := strictLaplaceInv ψ
  let R : ℝ → ℝ := fun x ↦ derivWithin g (Set.Ioi x) x
  let L : ℝ → ℝ := fun x ↦ derivWithin g (Set.Iio x) x
  let Cfun : ℝ → ℝ → ℝ := fun x y ↦
    copulaOfDensity 2 le_rfl f hf (fun i ↦ Set.projIcc 0 1 zero_le_one (![x, y] i))
  let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f₀ s
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hf₀_int.intervalIntegrable) 0
  have hg_conv := convexOn_strictLaplaceInv hψ
  have hu_int : u ∈ interior (Set.Ioc (0 : ℝ) 1) := by rw [interior_Ioc]; exact hu
  have hR_le_L : R u ≤ L u := by
    have h_ev : ∀ᶠ v in 𝓝[<] (1 : ℝ), R u ≤ L u * firstPartialCopula f 0 ![u, v] := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [hu.1] : 1 - u < 1)] with v hv
      have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2, hv.1], hv.2⟩
      obtain ⟨hp_pos, hR_eq⟩ := deriv_eq_mul_of_copula_eq_strictLaplace hf hψ harch hu hv01
      obtain ⟨hCu_mem, hg_id⟩ := strictLaplaceInv_copulaFun_eq hf hψ harch hu hv01
      have hCu_lt_u : Cfun u v < u := by
        by_contra hle
        have hanti := (strictAntiOn_strictLaplaceInv hψ).antitoneOn
          ⟨hu.1, hu.2.le⟩ (Ioo_subset_Ioc_self hCu_mem) (not_lt.mp hle)
        have hgv_pos : 0 < g v := strictLaplaceInv_pos hψ hv01
        linarith [hg_id]
      have hCu_int : Cfun u v ∈ interior (Set.Ioc (0 : ℝ) 1) := by
        rw [interior_Ioc]; exact hCu_mem
      have hRCu_le_Lu : R (Cfun u v) ≤ L u :=
        (hg_conv.rightDeriv_le_slope_of_mem_interior hCu_int ⟨hu.1, hu.2.le⟩ hCu_lt_u).trans
          (hg_conv.slope_le_leftDeriv_of_mem_interior (Ioo_subset_Ioc_self hCu_mem) hu_int hCu_lt_u)
      change R u = R (Cfun u v) * firstPartialCopula f 0 ![u, v] at hR_eq
      rw [hR_eq]
      exact mul_le_mul_of_nonneg_right hRCu_le_Lu hp_pos.le
    have hp_eq_ev : ∀ᶠ v in 𝓝[<] (1 : ℝ),
        firstPartialCopula f 0 ![u, v] = 1 - F u + F (u + v - 1) := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [hu.1] : 1 - u < 1)] with v hv
      have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2, hv.1], hv.2⟩
      exact firstPartialCopula_two_of_one_le_add hf ⟨hu.1.le, hu.2.le⟩
        ⟨hv01.1.le, hv01.2.le⟩ (by linarith [hv.1])
    have hp_tendsto :
        Tendsto (fun v : ℝ ↦ firstPartialCopula f 0 ![u, v]) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have ht_F : Tendsto (fun v : ℝ ↦ 1 - F u + F (u + v - 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        have hcomp : Continuous (fun v : ℝ ↦ 1 - F u + F (u + v - 1)) :=
          continuous_const.add
            (hF_cont.comp ((continuous_const.add continuous_id).sub continuous_const))
        have h1 := (hcomp.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa only [add_sub_cancel_right, sub_add_cancel] using h1
      exact ht_F.congr' (hp_eq_ev.mono fun _ h ↦ h.symm)
    exact ge_of_tendsto
      (by simpa only [mul_one] using (tendsto_const_nhds (x := L u)).mul hp_tendsto) h_ev
  have hLR : L u = R u :=
    le_antisymm (hg_conv.leftDeriv_le_rightDeriv_of_mem_interior hu_int) hR_le_L
  have hL_deriv : HasDerivWithinAt g (R u) (Set.Iio u) u := by
    rw [← hLR]
    exact hg_conv.hasDerivWithinAt_leftDeriv_of_mem_interior hu_int
  have hR_deriv : HasDerivWithinAt g (R u) (Set.Ioi u) u :=
    hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hu_int
  exact hasDerivWithinAt_univ.mp
    ((Set.Iic_union_Ici (a := u)) ▸ (hL_deriv.Iic_of_Iio.union hR_deriv.Ici_of_Ioi))

private lemma exists_neg_deriv_mul_primitive_eq_const {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : MultivariateCopula.equivBivariate (copulaOfDensity 2 le_rfl f hf) =
      Copula.ofStrictLaplace ψ hψ) :
    let g : ℝ → ℝ := strictLaplaceInv ψ
    let R : ℝ → ℝ := fun x ↦ derivWithin g (Set.Ioi x) x
    let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f₀ s
    ∃ c₀ : ℝ, c₀ < 0 ∧ ∀ v ∈ Set.Ioo (0 : ℝ) 1, R v * F v = c₀ := by
  intro g R f₀ F
  let C2 := copulaOfDensity 2 le_rfl f hf
  let Cfun : ℝ → ℝ → ℝ := fun x y ↦
    C2 (fun i ↦ Set.projIcc 0 1 zero_le_one (![x, y] i))
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hf₀_int.intervalIntegrable) 0
  have hF1 : F 1 = 1 := by
    simp only [F, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioc_ae_eq_Icc, f₀, setIntegral_indicator measurableSet_Icc,
      Set.inter_self]
    exact hf.integral_eq_one
  have hg_conv := convexOn_strictLaplaceInv hψ
  have hR_mono : MonotoneOn R (Set.Ioo (0 : ℝ) 1) := by
    simpa [interior_Ioc] using hg_conv.monotoneOn_rightDeriv
  have hR_bdd : BddAbove (R '' Set.Ioo (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (rightDeriv_strictLaplaceInv_neg hψ hx).le⟩
  let c₀ : ℝ := sSup (R '' Set.Ioo (0 : ℝ) 1)
  have hR_tendsto : Tendsto R (𝓝[<] (1 : ℝ)) (𝓝 c₀) :=
    hR_mono.tendsto_nhdsWithin_Ioo_left ⟨1 / 2, by norm_num, by norm_num⟩ hR_bdd
  have hc₀_eq : ∀ v ∈ Set.Ioo (0 : ℝ) 1, R v * F v = c₀ := by
    intro v hv
    let vU : unitInterval := ⟨v, hv.1.le, hv.2.le⟩
    have hp_ev : ∀ᶠ u in 𝓝[<] (1 : ℝ),
        firstPartialCopula f 0 ![u, v] = 1 - F u + F (u + v - 1) := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [hv.1] : 1 - v < 1)] with u hu
      have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2, hu.1], hu.2⟩
      exact firstPartialCopula_two_of_one_le_add hf ⟨hu01.1.le, hu01.2.le⟩
        ⟨hv.1.le, hv.2.le⟩ (by linarith [hu.1])
    have hp_tendsto : Tendsto (fun u : ℝ ↦ firstPartialCopula f 0 ![u, v])
        (𝓝[<] (1 : ℝ)) (𝓝 (F v)) := by
      have ht_F : Tendsto (fun u : ℝ ↦ 1 - F u + F (u + v - 1)) (𝓝[<] (1 : ℝ)) (𝓝 (F v)) := by
        have hcomp : Continuous (fun u : ℝ ↦ 1 - F u + F (u + v - 1)) :=
          continuous_const.sub hF_cont |>.add
            (hF_cont.comp ((continuous_id.add continuous_const).sub continuous_const))
        have hval : 1 - F 1 + F (1 + v - 1) = F v := by rw [hF1]; ring_nf
        have h1 := (hcomp.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        rwa [hval] at h1
      exact ht_F.congr' (hp_ev.mono fun _ h ↦ h.symm)
    have hCfun_tendsto : Tendsto (fun u ↦ Cfun u v) (𝓝[<] (1 : ℝ)) (𝓝 v) := by
      have hbounds : ∀ u ∈ Set.Ioo (0 : ℝ) 1, v - (1 - u) ≤ Cfun u v ∧ Cfun u v ≤ v := by
        intro u hu
        let uU : unitInterval := ⟨u, hu.1.le, hu.2.le⟩
        have h1v : C2 ![1, vU] = v := by
          have hupd : (![(1 : unitInterval), vU] : Fin 2 → unitInterval) =
              Function.update (1 : Fin 2 → unitInterval) 1 vU := by
            ext i; fin_cases i <;> rfl
          rw [hupd, C2.uniform_margin 1 vU]
        have hpu : (fun i : Fin 2 ↦ Set.projIcc 0 1 zero_le_one (![u, v] i)) =
            Function.update ![(1 : unitInterval), vU] 0 uU := by
          ext i; fin_cases i
          · simp [uU, Set.coe_projIcc, min_eq_right hu.2.le, max_eq_right hu.1.le]
          · simp [vU, Set.coe_projIcc, min_eq_right hv.2.le, max_eq_right hv.1.le]
        have hp1 : (![(1 : unitInterval), vU] : Fin 2 → unitInterval) =
            Function.update ![(1 : unitInterval), vU] 0 1 := by
          ext i; fin_cases i <;> rfl
        have huU_le1 : uU ≤ (1 : unitInterval) :=
          Subtype.coe_le_coe.mp (by simpa using unitInterval.le_one uU)
        have hmono := C2.mono_update ![(1 : unitInterval), vU] 0 huU_le1
        have hsub := C2.sub_update_le ![(1 : unitInterval), vU] 0 huU_le1
        have hcf_le : Cfun u v ≤ v := by
          dsimp only [Cfun]; rw [← hpu, ← hp1, h1v] at hmono; exact hmono
        have hsub' : v - Cfun u v ≤ 1 - u := by
          dsimp only [Cfun]; rw [← hpu, ← hp1, h1v] at hsub; exact hsub
        exact ⟨by linarith, hcf_le⟩
      have hlo : Tendsto (fun u : ℝ ↦ v - (1 - u)) (𝓝[<] (1 : ℝ)) (𝓝 v) := by
        have hc : Continuous (fun u : ℝ ↦ v - (1 - u)) :=
          continuous_const.sub (continuous_const.sub continuous_id)
        have h1 := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa using h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
        (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ (hbounds u hu).1)
        (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ (hbounds u hu).2)
    have hCu_lt_v : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → Cfun u v < v := by
      intro u hu
      obtain ⟨hCu_mem, hg_id⟩ := strictLaplaceInv_copulaFun_eq hf hψ harch hu hv
      by_contra hle
      have hanti := (strictAntiOn_strictLaplaceInv hψ).antitoneOn
        ⟨hv.1, hv.2.le⟩ (Ioo_subset_Ioc_self hCu_mem) (not_lt.mp hle)
      have hgu_pos : 0 < g u := strictLaplaceInv_pos hψ hu
      linarith [hg_id]
    have hc₀_le : c₀ ≤ R v * F v := by
      have h_ev : ∀ᶠ u in 𝓝[<] (1 : ℝ), R u ≤ R v * firstPartialCopula f 0 ![u, v] := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
        obtain ⟨hp_pos, hR_eq⟩ := deriv_eq_mul_of_copula_eq_strictLaplace hf hψ harch hu hv
        obtain ⟨hCu_mem, _⟩ := strictLaplaceInv_copulaFun_eq hf hψ harch hu hv
        have hRCu_le := hR_mono hCu_mem hv (hCu_lt_v hu).le
        change R u = R (Cfun u v) * firstPartialCopula f 0 ![u, v] at hR_eq
        rw [hR_eq]
        exact mul_le_mul_of_nonneg_right hRCu_le hp_pos.le
      exact le_of_tendsto_of_tendsto hR_tendsto (tendsto_const_nhds.mul hp_tendsto) h_ev
    have hRvF_le : R v * F v ≤ c₀ := by
      have hy_bound : ∀ y ∈ Set.Ioo (0 : ℝ) v, slope g y v * F v ≤ c₀ := by
        intro y hy
        have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hv.2⟩
        have h_ev_lt : ∀ᶠ u in 𝓝[<] (1 : ℝ), y < Cfun u v :=
          hCfun_tendsto.eventually (Ioi_mem_nhds hy.2)
        have h_ev : ∀ᶠ u in 𝓝[<] (1 : ℝ),
            slope g y (Cfun u v) * firstPartialCopula f 0 ![u, v] ≤ R u := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h_ev_lt] with u hu hyCu
          obtain ⟨hp_pos, hR_eq⟩ := deriv_eq_mul_of_copula_eq_strictLaplace hf hψ harch hu hv
          obtain ⟨hCu_mem, _⟩ := strictLaplaceInv_copulaFun_eq hf hψ harch hu hv
          have hCu_int : Cfun u v ∈ interior (Set.Ioc (0 : ℝ) 1) := by
            rw [interior_Ioc]; exact hCu_mem
          have hsl_le : slope g y (Cfun u v) ≤ R (Cfun u v) :=
            (hg_conv.slope_le_leftDeriv_of_mem_interior (Ioo_subset_Ioc_self hy01) hCu_int
              hyCu).trans (hg_conv.leftDeriv_le_rightDeriv_of_mem_interior hCu_int)
          change R u = R (Cfun u v) * firstPartialCopula f 0 ![u, v] at hR_eq
          rw [hR_eq]
          exact mul_le_mul_of_nonneg_right hsl_le hp_pos.le
        have hg_cont : ContinuousAt g v := (hasDerivAt_strictLaplaceInv hf hψ harch hv).continuousAt
        have hsl_tendsto :
            Tendsto (fun u ↦ slope g y (Cfun u v)) (𝓝[<] (1 : ℝ)) (𝓝 (slope g y v)) := by
          have hsub_ne : v - y ≠ 0 := sub_ne_zero.mpr hy.2.ne'
          simp_rw [slope_def_field]
          exact ((hg_cont.tendsto.comp hCfun_tendsto).sub tendsto_const_nhds).div
            (hCfun_tendsto.sub tendsto_const_nhds) hsub_ne
        exact le_of_tendsto_of_tendsto (hsl_tendsto.mul hp_tendsto) hR_tendsto h_ev
      have hsl_v : Tendsto (fun y ↦ slope g y v) (𝓝[<] v) (𝓝 (R v)) := by
        have h1 := (hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_strictLaplaceInv hf hψ harch hv)).mono_left
            (nhdsWithin_mono v fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
        change Tendsto (fun y ↦ slope g v y) (𝓝[<] v) (𝓝 (R v)) at h1
        simpa only [slope_comm g v] using h1
      exact le_of_tendsto (hsl_v.mul tendsto_const_nhds)
        (Eventually.mono (Ioo_mem_nhdsLT hv.1) hy_bound)
    exact le_antisymm hRvF_le hc₀_le
  have hc₀_nonpos : c₀ ≤ 0 := by
    have hv : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    rw [← hc₀_eq (1 / 2) hv]
    have hR_neg := rightDeriv_strictLaplaceInv_neg hψ hv
    have hF_nn : 0 ≤ F (1 / 2) := by
      dsimp only [F]
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦
        Set.indicator_nonneg (fun x hx ↦ hf.nonneg hx) s
    exact mul_nonpos_of_nonpos_of_nonneg hR_neg.le hF_nn
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc₀_zero
    have hF_zero : ∀ v ∈ Set.Ioo (0 : ℝ) 1, F v = 0 := by
      intro v hv
      have hprod := hc₀_eq v hv
      rw [hc₀_zero] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left (rightDeriv_strictLaplaceInv_neg hψ hv).ne
    have ht_F : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) :=
      hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hF1_zero : F 1 = 0 := tendsto_nhds_unique ht_F
      (tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one)
        fun v hv ↦ (hF_zero v hv).symm))
    linarith [hF1, hF1_zero]
  exact ⟨c₀, lt_of_le_of_ne hc₀_nonpos hc₀_ne, hc₀_eq⟩

/-- **Archimedean rigidity for `d = 2` (strict Laplace generators)**: if
`C ∈ copulaFamily 2 le_rfl` has `MultivariateCopula.equivBivariate C = Copula.ofStrictLaplace ψ hψ`,
then `C = MultivariateCopula.indep 2`. -/
theorem eq_indep_of_mem_copulaFamily_two_of_equivBivariate_eq_ofStrictLaplace
    {C : MultivariateCopula 2} (hC : C ∈ copulaFamily 2 le_rfl)
    {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ)
    (harch : MultivariateCopula.equivBivariate C = Copula.ofStrictLaplace ψ hψ) :
    C = MultivariateCopula.indep 2 := by
  obtain ⟨f, hf, rfl⟩ := mem_copulaFamily.mp hC
  let g : ℝ → ℝ := strictLaplaceInv ψ
  let R : ℝ → ℝ := fun x ↦ derivWithin g (Set.Ioi x) x
  let f₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f₀ s
  let C2 := copulaOfDensity 2 le_rfl f hf
  let Cfun : ℝ → ℝ → ℝ := fun x y ↦ C2 (fun i ↦ Set.projIcc 0 1 zero_le_one (![x, y] i))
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
  obtain ⟨c₀, hc₀_neg, hc₀_eq⟩ := exists_neg_deriv_mul_primitive_eq_const hf hψ harch
  have hF_strictMono : StrictMonoOn F (Set.Ioo (0 : ℝ) 1) := by
    intro u hu w hw huw
    have hwu_mem : w - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.1, hw.2]⟩
    have hp_pos := (deriv_eq_mul_of_copula_eq_strictLaplace hf hψ harch hu hwu_mem).1
    have hp_eq := firstPartialCopula_two_of_add_le_one hf ⟨hu.1.le, hu.2.le⟩
      ⟨hwu_mem.1.le, hwu_mem.2.le⟩ (by linarith [hw.2])
    have huwu : u + (w - u) = w := by ring
    change firstPartialCopula f 0 ![u, w - u] = F (u + (w - u)) - F u at hp_eq
    rw [huwu] at hp_eq
    linarith
  have hF_add_Ioo_ne : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      u + v < 1 → u ≠ v → F (u + v) = F u + F v := by
    intro u v hu hv huv hne
    have h_uv := deriv_eq_mul_of_copula_eq_strictLaplace hf hψ harch hu hv
    have h_vu := deriv_eq_mul_of_copula_eq_strictLaplace hf hψ harch hv hu
    have hsymm : Cfun u v = Cfun v u := by
      dsimp only [Cfun, C2]
      have hreind := copulaOfDensity_reindex le_rfl hf (Equiv.swap (0 : Fin 2) 1)
      have happ := congrArg (fun M : MultivariateCopula 2 ↦
        M (fun i ↦ Set.projIcc 0 1 zero_le_one (![u, v] i))) hreind
      rw [MultivariateCopula.reindex_apply] at happ
      refine happ.symm.trans ?_
      congr 1; ext i; fin_cases i <;> rfl
    have hR_cross : R u * firstPartialCopula f 0 ![v, u] =
        R v * firstPartialCopula f 0 ![u, v] := by
      have h1 := h_uv.2
      have h2 := h_vu.2
      dsimp only [Cfun, R, g] at hsymm h1 h2 ⊢
      rw [hsymm] at h1
      calc R u * firstPartialCopula f 0 ![v, u]
          = (R (Cfun v u) * firstPartialCopula f 0 ![u, v]) * firstPartialCopula f 0 ![v, u] := by
            rw [← h1]
        _ = (R (Cfun v u) * firstPartialCopula f 0 ![v, u]) * firstPartialCopula f 0 ![u, v] := by
            ring
        _ = R v * firstPartialCopula f 0 ![u, v] := by rw [← h2]
    have hmul_c0 : c₀ * (F v * firstPartialCopula f 0 ![v, u]) =
        c₀ * (F u * firstPartialCopula f 0 ![u, v]) := by
      have hFu : R u * F u = c₀ := hc₀_eq u hu
      have hFv : R v * F v = c₀ := hc₀_eq v hv
      calc c₀ * (F v * firstPartialCopula f 0 ![v, u])
          = (R u * F u) * (F v * firstPartialCopula f 0 ![v, u]) := by rw [hFu]
        _ = (F u * F v) * (R u * firstPartialCopula f 0 ![v, u]) := by ring
        _ = (F u * F v) * (R v * firstPartialCopula f 0 ![u, v]) := by rw [hR_cross]
        _ = (R v * F v) * (F u * firstPartialCopula f 0 ![u, v]) := by ring
        _ = c₀ * (F u * firstPartialCopula f 0 ![u, v]) := by rw [hFv]
    have hF_cross : F v * firstPartialCopula f 0 ![v, u] =
        F u * firstPartialCopula f 0 ![u, v] :=
      mul_left_cancel₀ hc₀_neg.ne hmul_c0
    have hp_uv := firstPartialCopula_two_of_add_le_one hf ⟨hu.1.le, hu.2.le⟩
      ⟨hv.1.le, hv.2.le⟩ huv.le
    have hp_vu := firstPartialCopula_two_of_add_le_one hf ⟨hv.1.le, hv.2.le⟩
      ⟨hu.1.le, hu.2.le⟩ (by linarith)
    change firstPartialCopula f 0 ![u, v] = F (u + v) - F u at hp_uv
    change firstPartialCopula f 0 ![v, u] = F (v + u) - F v at hp_vu
    rw [hp_uv, hp_vu, add_comm v u] at hF_cross
    have hfac : (F u - F v) * (F (u + v) - (F u + F v)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hdiff0 | hsum0
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd (sub_eq_zero.mp hdiff0) (hF_strictMono hu hv hlt).ne
      · exact absurd (sub_eq_zero.mp hdiff0) (hF_strictMono hv hu hlt).ne'
    · linarith
  have hF_add_Ioo : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      u + v < 1 → F (u + v) = F u + F v := by
    intro u v hu hv huv
    by_cases hne : u = v
    · subst hne
      have h_ev : ∀ᶠ s in 𝓝[<] u, F (s + u) = F s + F u := by
        filter_upwards [Ioo_mem_nhdsLT hu.1] with s hs
        exact hF_add_Ioo_ne ⟨hs.1, hs.2.trans hu.2⟩ hu (by linarith [hs.2, huv]) hs.2.ne
      have ht_lhs : Tendsto (fun s ↦ F (s + u)) (𝓝[<] u) (𝓝 (F (u + u))) :=
        ((hF_cont.comp (continuous_id.add continuous_const)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      have ht_rhs : Tendsto (fun s ↦ F s + F u) (𝓝[<] u) (𝓝 (F u + F u)) :=
        ((hF_cont.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (ht_lhs.congr' h_ev) ht_rhs
    · exact hF_add_Ioo_ne hu hv huv hne
  have hF_add : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → F (x + y) = F x + F y := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [hF0]
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp [hF0]
      · have hx1 : x < 1 := by linarith
        have hy1 : y < 1 := by linarith
        have h_ev : ∀ᶠ s in 𝓝[<] x, F (s + y) = F s + F y := by
          filter_upwards [Ioo_mem_nhdsLT hx_pos] with s hs
          exact hF_add_Ioo ⟨hs.1, hs.2.trans hx1⟩ ⟨hy_pos, hy1⟩ (by linarith [hs.2, hxy])
        have ht_lhs : Tendsto (fun s ↦ F (s + y)) (𝓝[<] x) (𝓝 (F (x + y))) :=
          ((hF_cont.comp (continuous_id.add continuous_const)).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        have ht_rhs : Tendsto (fun s ↦ F s + F y) (𝓝[<] x) (𝓝 (F x + F y)) :=
          ((hF_cont.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (ht_lhs.congr' h_ev) ht_rhs
  have hF_nat : ∀ (n : ℕ) {y : ℝ}, 0 ≤ y → (n : ℝ) * y ≤ 1 → F ((n : ℝ) * y) = (n : ℝ) * F y := by
    intro n
    induction n with
    | zero => intro y _ _; simp [hF0]
    | succ k ih =>
      intro y hy hk1
      have hk1' : (k : ℝ) * y ≤ 1 := by
        have : (k : ℝ) * y ≤ ((k + 1 : ℕ) : ℝ) * y := by push_cast; nlinarith
        linarith
      have hsplit : ((k + 1 : ℕ) : ℝ) * y = (k : ℝ) * y + y := by push_cast; ring
      rw [hsplit, hF_add (mul_nonneg (Nat.cast_nonneg _) hy) hy (by rwa [← hsplit]),
        ih hy hk1']
      push_cast; ring
  have hF_rat : ∀ (p q : ℕ), p ≤ q → 1 ≤ q → F ((p : ℝ) / q) = (p : ℝ) / q := by
    intro p q hpq hq
    have hq_pos : (0 : ℝ) < q := (Nat.cast_pos (α := ℝ)).mpr (by omega)
    have h1 : F ((q : ℝ) * (1 / q)) = (q : ℝ) * F (1 / q) :=
      hF_nat q (div_nonneg zero_le_one hq_pos.le) (by rw [mul_one_div_cancel hq_pos.ne'])
    rw [mul_one_div_cancel hq_pos.ne', hF1] at h1
    have hunit : F (1 / q) = 1 / q := by field_simp; linarith
    have hpq_le : (p : ℝ) * (1 / q) ≤ 1 := by
      rw [mul_one_div, div_le_one hq_pos]; exact_mod_cast hpq
    have hp := hF_nat p (div_nonneg zero_le_one hq_pos.le) hpq_le
    rw [mul_one_div] at hp
    rw [hp, hunit]; ring
  have hF_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact hF1
    · by_contra hne
      have hpos : 0 < |F t - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / |F t - t|) (1 / (1 - t)))
      have hN1 : 1 / |F t - t| < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      have hN2 : 1 / (1 - t) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have hN_pos : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one (by linarith)) hN2
      let k : ℕ := ⌊(N : ℝ) * t⌋₊
      have hk_le : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg hN_pos.le ht.1)
      have hlt_k1 : (N : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_le_N : k ≤ N := by
        have hkn : (k : ℝ) ≤ (N : ℝ) := hk_le.trans (by nlinarith [ht.2])
        exact_mod_cast hkn
      have hk1_lt_N : k + 1 ≤ N := by
        have hN_mul : 1 < (N : ℝ) * (1 - t) := (div_lt_iff₀ (by linarith)).mp hN2
        have hk1_real : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
        exact_mod_cast hk1_real
      have hk_div_le : (k : ℝ) / N ≤ t := (div_le_iff₀ hN_pos).mpr (by linarith)
      have ht_le_k1 : t ≤ ((k + 1 : ℕ) : ℝ) / N := by
        rw [le_div_iff₀ hN_pos]; push_cast; linarith
      have hk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
          (div_le_one hN_pos).mpr (by exact_mod_cast hk_le_N)⟩
      have hk1_mem : ((k + 1 : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
          (div_le_one hN_pos).mpr (by exact_mod_cast hk1_lt_N)⟩
      have hN_ge1 : 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hN_pos)
      have hlo : (k : ℝ) / N ≤ F t := by
        rw [← hF_rat k N hk_le_N hN_ge1]
        exact hF_mono hk_mem ht hk_div_le
      have hhi : F t ≤ ((k + 1 : ℕ) : ℝ) / N := by
        rw [← hF_rat (k + 1) N hk1_lt_N hN_ge1]
        exact hF_mono ht hk1_mem ht_le_k1
      have hdiff_le : |F t - t| ≤ 1 / (N : ℝ) := by
        rw [abs_le]
        have hstep : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by
          push_cast; field_simp; ring
        constructor <;> linarith
      rw [div_lt_iff₀ hpos] at hN1
      rw [le_div_iff₀ hN_pos] at hdiff_le
      linarith
  have hp_eq_v : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      firstPartialCopula f 0 ![u, v] = v := by
    intro u v hu hv
    by_cases huv : u + v ≤ 1
    · rw [firstPartialCopula_two_of_add_le_one hf ⟨hu.1.le, hu.2.le⟩ hv huv]
      change F (u + v) - F u = v
      rw [hF_id (u + v) ⟨by linarith [hu.1, hv.1], huv⟩, hF_id u ⟨hu.1.le, hu.2.le⟩]
      ring
    · push Not at huv
      rw [firstPartialCopula_two_of_one_le_add hf ⟨hu.1.le, hu.2.le⟩ hv huv.le]
      change 1 - F u + F (u + v - 1) = v
      rw [hF_id u ⟨hu.1.le, hu.2.le⟩,
        hF_id (u + v - 1) ⟨by linarith, by linarith [hu.2, hv.2]⟩]
      ring
  have hC_eq_indep : ∀ (u v : unitInterval), C2 ![u, v] = (u : ℝ) * (v : ℝ) := by
    intro u v
    rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu_pos
    · have hu_eq : u = 0 := Subtype.ext hu0.symm
      rw [hu_eq, C2.map_eq_zero_of_apply_eq_zero (i := 0) rfl]
      simp
    · let h : ℝ → ℝ := fun t ↦ Cfun t (v : ℝ) - t * (v : ℝ)
      have h_cont : Continuous h := by
        have harg_cont : Continuous
            (fun t : ℝ ↦ fun i : Fin 2 ↦ Set.projIcc 0 1 zero_le_one (![t, (v : ℝ)] i)) :=
          continuous_pi fun i ↦ by
            fin_cases i
            · change Continuous (fun t : ℝ ↦ Set.projIcc 0 1 zero_le_one t)
              exact continuous_projIcc
            · change Continuous (fun _ : ℝ ↦ Set.projIcc 0 1 zero_le_one (v : ℝ))
              exact continuous_const
        have hC_cont : Continuous (fun t : ℝ ↦ Cfun t (v : ℝ)) := C2.continuous.comp harg_cont
        exact hC_cont.sub (continuous_id.mul continuous_const)
      have h_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (u : ℝ), HasDerivAt h 0 t := by
        intro t ht
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (unitInterval.le_one u)⟩
        have htv_vSet : (![t, (v : ℝ)] : Fin 2 → ℝ) ∈ vSet 2 0 := by
          rw [mem_vSet]
          refine ⟨fun i ↦ ?_, ht01⟩
          fin_cases i
          · exact ⟨ht01.1.le, ht01.2.le⟩
          · exact ⟨unitInterval.nonneg v, unitInterval.le_one v⟩
        have hC_deriv := hasDerivAt_copulaOfDensityFun le_rfl hf 0 ![t, (v : ℝ)] htv_vSet
        have hC_fun_eq : (fun s : ℝ ↦
            C2 (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update ![t, (v : ℝ)] 0 s i))) =
            fun s : ℝ ↦ Cfun s (v : ℝ) := by
          ext s; dsimp only [Cfun]; congr 2; ext i; fin_cases i <;> rfl
        rw [hC_fun_eq, hp_eq_v ht01 ⟨unitInterval.nonneg v, unitInterval.le_one v⟩] at hC_deriv
        change HasDerivAt (fun s : ℝ ↦ Cfun s (v : ℝ)) (v : ℝ) t at hC_deriv
        have hlin_deriv : HasDerivAt (fun s : ℝ ↦ s * (v : ℝ)) (v : ℝ) t := by
          simpa using (hasDerivAt_id t).mul_const (v : ℝ)
        simpa only [h, sub_self] using hC_deriv.fun_sub hlin_deriv
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ (0 : ℝ)) hu_pos
        h_cont.continuousOn h_deriv
      have h0 : h 0 = 0 := by
        have hproj0 : (fun i : Fin 2 ↦ Set.projIcc 0 1 zero_le_one (![(0 : ℝ), (v : ℝ)] i)) =
            ![0, v] := by
          funext i
          fin_cases i
          · apply Subtype.ext
            rw [Set.coe_projIcc]
            change max (0 : ℝ) (min 1 0) = 0
            norm_num
          · apply Subtype.ext
            rw [Set.coe_projIcc]
            change max (0 : ℝ) (min 1 (v : ℝ)) = (v : ℝ)
            rw [min_eq_right (unitInterval.le_one v), max_eq_right (unitInterval.nonneg v)]
        have hC0 : C2 ![0, v] = 0 := C2.map_eq_zero_of_apply_eq_zero (i := 0) rfl
        simp only [h, Cfun, hproj0, hC0, zero_mul, sub_zero]
      have hu_sub : h (u : ℝ) - h 0 = 0 := by
        have hne : (u : ℝ) - 0 ≠ 0 := by linarith
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
      have hproj_u : (fun i : Fin 2 ↦ Set.projIcc 0 1 zero_le_one (![(u : ℝ), (v : ℝ)] i)) =
          ![u, v] := by
        funext i
        fin_cases i
        · apply Subtype.ext
          rw [Set.coe_projIcc]
          change max (0 : ℝ) (min 1 (u : ℝ)) = (u : ℝ)
          rw [min_eq_right (unitInterval.le_one u), max_eq_right (unitInterval.nonneg u)]
        · apply Subtype.ext
          rw [Set.coe_projIcc]
          change max (0 : ℝ) (min 1 (v : ℝ)) = (v : ℝ)
          rw [min_eq_right (unitInterval.le_one v), max_eq_right (unitInterval.nonneg v)]
      have hhu : h (u : ℝ) = C2 ![u, v] - (u : ℝ) * (v : ℝ) := by
        dsimp only [h, Cfun]; rw [hproj_u]
      linarith [h0, hu_sub, hhu]
  ext w
  have hw_eq : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hw_eq, hC_eq_indep (w 0) (w 1), MultivariateCopula.indep_apply, Fin.prod_univ_two]
  rfl

end Papers.arxiv_2204_04336
