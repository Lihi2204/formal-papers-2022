module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.DarbouxGeometry
public import Papers.arxiv_2204_09408.QuadrantExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Linear Second Darboux Problem: `C¹` Extension, `C²` Regularity, Existence, and Uniqueness

This module establishes the `C¹` sector extension `extDarbouxOne`, `C²` regularity of the
Darboux integral series `darbouxOperator`, the mixed-derivative identity `∂_{x₁} ∂_{x₂} u = f` via
termwise differentiation and telescoping, and existence and uniqueness of classical solutions to the
linear second Darboux problem (Eq. (5.6) with `λ = 0`, Eq. (5.8)) from Section 5.2 (lines 475–480)
of `char_pal_gen.tex`.

## Main declarations

* `extDarbouxOne`, `extDarbouxOne_def`, `extDarbouxOne_apply`, `extDarbouxOne_of_mem`,
  `extDarbouxOne_eqOn`, `contDiff_one_extDarbouxOne`: global `C¹(ℝ × ℝ)` extension of a
  `C¹(darbouxCone α β)` function via linear characteristic pullback of `extFirstQuadOne`.
* `contDiffOn_two_darbouxOperator`: `C²(darbouxCone α β)` regularity of `darbouxOperator F α β`
  for `F ∈ C¹(darbouxCone α β)`.
* `partialX₁X₂_darbouxOperator`: verification of `∂_{x₁} ∂_{x₂} (darbouxOperator F α β) = F` on
  `openDarbouxCone α β` via termwise differentiation and telescoping.
* `darboux_linear_classical_solution`, `darboux_linear_unique`: existence and uniqueness of the
  classical solution to the linear second Darboux problem Eq. (5.8).

## Source correspondence

* `char_pal_gen.tex`:
  - Section 5.2 (, , lines 475–480):
    `extDarbouxOne`, `contDiffOn_two_darbouxOperator`, `partialX₁X₂_darbouxOperator`,
    `darboux_linear_classical_solution`, `darboux_linear_unique`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Global `C¹` extension from `darbouxCone α β` to `ℝ × ℝ` -/

section DarbouxExtension

/-- Global `C¹` extension of `F : ℝ × ℝ → ℝ` from `darbouxCone α β` to `ℝ × ℝ`, obtained by
pulling back `extFirstQuadOne` along the characteristic shear `(x₁, x₂) ↦ (x₂ - α x₁, β x₁ - x₂)`
when `α < β`. -/
def extDarbouxOne (α β : ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  extFirstQuadOne (fun u ↦ F ((u.1 + u.2) / (β - α), (β * u.1 + α * u.2) / (β - α)))
    (x.2 - α * x.1, β * x.1 - x.2)

theorem extDarbouxOne_def (α β : ℝ) (F : ℝ × ℝ → ℝ) :
    extDarbouxOne α β F = fun x ↦
      extFirstQuadOne (fun u ↦ F ((u.1 + u.2) / (β - α), (β * u.1 + α * u.2) / (β - α)))
        (x.2 - α * x.1, β * x.1 - x.2) := by
  rfl

@[simp]
theorem extDarbouxOne_apply (α β : ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    extDarbouxOne α β F x =
      extFirstQuadOne (fun u ↦ F ((u.1 + u.2) / (β - α), (β * u.1 + α * u.2) / (β - α)))
        (x.2 - α * x.1, β * x.1 - x.2) := by
  rfl

/-- Inside `darbouxCone α β` (when `α < β`), `extDarbouxOne α β F` agrees with `F`. -/
theorem extDarbouxOne_of_mem {α β : ℝ} (hαβ : α < β) (F : ℝ × ℝ → ℝ)
    {x : ℝ × ℝ} (hx : x ∈ darbouxCone α β) :
    extDarbouxOne α β F x = F x := by
  rw [mem_darbouxCone_iff] at hx
  have hne : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
  have hmem : (x.2 - α * x.1, β * x.1 - x.2) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
    ⟨sub_nonneg.mpr hx.2.1, sub_nonneg.mpr hx.2.2⟩
  rw [extDarbouxOne_apply, extFirstQuadOne_of_mem _ hmem]
  congr 1
  ext <;> dsimp only <;> field_simp [hne] <;> ring

theorem extDarbouxOne_eqOn {α β : ℝ} (hαβ : α < β) (F : ℝ × ℝ → ℝ) :
    EqOn (extDarbouxOne α β F) F (darbouxCone α β) :=
  fun _ hx ↦ extDarbouxOne_of_mem hαβ F hx

/-- Global `C¹(ℝ × ℝ)` regularity of `extDarbouxOne α β F` whenever `α < β` and
`F ∈ C¹(darbouxCone α β)`. -/
theorem contDiff_one_extDarbouxOne {α β : ℝ} (hαβ : α < β) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (darbouxCone α β)) :
    ContDiff ℝ 1 (extDarbouxOne α β F) := by
  have hpos : 0 < β - α := sub_pos.mpr hαβ
  let Tinv : ℝ × ℝ → ℝ × ℝ :=
    fun u ↦ ((u.1 + u.2) / (β - α), (β * u.1 + α * u.2) / (β - α))
  let T : ℝ × ℝ → ℝ × ℝ := fun x ↦ (x.2 - α * x.1, β * x.1 - x.2)
  have hTinv_cd : ContDiff ℝ 1 Tinv :=
    (((contDiff_fst.add contDiff_snd).div_const (β - α)).prodMk
      (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).div_const
        (β - α)))
  have hTinv_maps : MapsTo Tinv (Ici 0 ×ˢ Ici 0) (darbouxCone α β) := by
    rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩
    rw [mem_darbouxCone_iff]
    dsimp only [Tinv]
    refine ⟨div_nonneg (add_nonneg hu₁ hu₂) hpos.le, ?_, ?_⟩
    · rw [← sub_nonneg]
      have hdiff : (β * u₁ + α * u₂) / (β - α) - α * ((u₁ + u₂) / (β - α)) = u₁ := by
        field_simp [hpos.ne']; ring
      rw [hdiff]; exact hu₁
    · rw [← sub_nonneg]
      have hdiff : β * ((u₁ + u₂) / (β - α)) - (β * u₁ + α * u₂) / (β - α) = u₂ := by
        field_simp [hpos.ne']; ring
      rw [hdiff]; exact hu₂
  have hquad : ContDiff ℝ 1 (extFirstQuadOne (F ∘ Tinv)) :=
    contDiff_one_extFirstQuadOne (hF.comp hTinv_cd.contDiffOn hTinv_maps)
  have hT_cd : ContDiff ℝ 1 T :=
    (contDiff_snd.sub (contDiff_const.mul contDiff_fst)).prodMk
      ((contDiff_const.mul contDiff_fst).sub contDiff_snd)
  exact hquad.comp hT_cd

end DarbouxExtension

/-! ### Second-order regularity of `darbouxOperator` via M-test -/

section DarbouxRegularity

private lemma darbouxTerms_eqOn_of_eqOn {G₁ G₂ : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hG : EqOn G₁ G₂ (darbouxCone α β))
    {q : ℝ × ℝ} (hq : q ∈ darbouxCone α β) (i : ℕ) :
    darbouxRectTerm G₁ α β q i = darbouxRectTerm G₂ α β q i ∧
      darbouxTermFstDeriv G₁ α β q i = darbouxTermFstDeriv G₂ α β q i ∧
      darbouxTermSndDeriv G₁ α β q i = darbouxTermSndDeriv G₂ α β q i := by
  have hle1 := darbouxP_succ_fst_le hα hβ hq i
  have hle2 := darbouxP_succ_snd_le hα hβ hq i
  have hrect := darboux_rect_subset_darbouxCone hα hβ hq i
  have hs1 : ∀ b ∈ Icc (darbouxP α β q (i + 1)).1 (darbouxP α β q i).1,
      ∫ z₂ in (darbouxP α β q (i + 1)).2..(darbouxP α β q i).2, G₁ (b, z₂) =
        ∫ z₂ in (darbouxP α β q (i + 1)).2..(darbouxP α β q i).2, G₂ (b, z₂) := fun b hb ↦
    intervalIntegral.integral_congr fun z₂ hz₂ ↦
      hG (hrect ⟨hb, uIcc_of_le hle2 ▸ hz₂⟩)
  have hs2 : ∀ d ∈ Icc (darbouxP α β q (i + 1)).2 (darbouxP α β q i).2,
      ∫ z₁ in (darbouxP α β q (i + 1)).1..(darbouxP α β q i).1, G₁ (z₁, d) =
        ∫ z₁ in (darbouxP α β q (i + 1)).1..(darbouxP α β q i).1, G₂ (z₁, d) := fun d hd ↦
    intervalIntegral.integral_congr fun z₁ hz₁ ↦
      hG (hrect ⟨uIcc_of_le hle1 ▸ hz₁, hd⟩)
  refine ⟨?_, ?_, ?_⟩
  · simp only [darbouxRectTerm_apply]
    exact intervalIntegral.integral_congr fun z₁ hz₁ ↦ intervalIntegral.integral_congr
      fun z₂ hz₂ ↦ hG (hrect ⟨uIcc_of_le hle1 ▸ hz₁, uIcc_of_le hle2 ▸ hz₂⟩)
  · simp only [darbouxTermFstDeriv_apply]
    rw [hs1 _ ⟨hle1, le_rfl⟩, hs1 _ ⟨le_rfl, hle1⟩, hs2 _ ⟨hle2, le_rfl⟩, hs2 _ ⟨le_rfl, hle2⟩]
  · simp only [darbouxTermSndDeriv_apply]
    rw [hs1 _ ⟨hle1, le_rfl⟩, hs1 _ ⟨le_rfl, hle1⟩, hs2 _ ⟨hle2, le_rfl⟩, hs2 _ ⟨le_rfl, hle2⟩]

private def darbouxPLin (α β : ℝ) : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)
  | 0 => ContinuousLinearMap.id ℝ (ℝ × ℝ)
  | i + 1 =>
    ((β⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (α • ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (darbouxPLin α β i)

private lemma darbouxPLin_apply (α β : ℝ) (i : ℕ) (p : ℝ × ℝ) :
    darbouxPLin α β i p = darbouxP α β p i := by
  induction i with
  | zero => simp [darbouxPLin]
  | succ i ih => simp [darbouxPLin, darbouxP_succ, ih, ContinuousLinearMap.prod_apply, smul_eq_mul]

private lemma darbouxP_norm_le {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (w : ℝ × ℝ) (i : ℕ) :
    ‖darbouxP α β w i‖ ≤ (α * β⁻¹) ^ (i / 2) * ‖w‖ := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hρ₀ : 0 ≤ α * β⁻¹ := mul_nonneg hα.le (inv_nonneg.mpr hβ.le)
  refine Nat.strong_induction_on i fun k ih ↦ ?_
  rcases k with _ | _ | k
  · simp
  · rw [darbouxP_succ, darbouxP_zero, show (1 : ℕ) / 2 = 0 by omega, pow_zero, one_mul,
      Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hβ.le), abs_of_nonneg hα.le]
    have h1 : β⁻¹ * |w.2| ≤ 1 * ‖w‖ :=
      mul_le_mul (inv_le_one_of_one_le₀ hβ1.le) (norm_snd_le w) (abs_nonneg _) zero_le_one
    have h2 : α * |w.1| ≤ 1 * ‖w‖ :=
      mul_le_mul hα1.le (norm_fst_le w) (abs_nonneg _) zero_le_one
    exact max_le (by simpa using h1) (by simpa using h2)
  · have hstep : darbouxP α β w (k + 2) =
        (α * β⁻¹ * (darbouxP α β w k).1, α * β⁻¹ * (darbouxP α β w k).2) := by
      rw [darbouxP_succ, darbouxP_succ]; ext <;> dsimp only <;> ring
    rw [hstep, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (α * β⁻¹),
      abs_mul (α * β⁻¹), abs_of_nonneg hρ₀, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']
    have hk := ih k (by omega)
    have h1 : α * β⁻¹ * |(darbouxP α β w k).1| ≤ α * β⁻¹ * ((α * β⁻¹) ^ (k / 2) * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hk) hρ₀
    have h2 : α * β⁻¹ * |(darbouxP α β w k).2| ≤ α * β⁻¹ * ((α * β⁻¹) ^ (k / 2) * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hk) hρ₀
    exact max_le (h1.trans_eq (by ring)) (h2.trans_eq (by ring))

private lemma pow_half_mul_pow_half_le {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (i : ℕ) :
    ρ ^ (i / 2) * ρ ^ (i / 2) ≤ ρ⁻¹ * ρ ^ i := by
  have hle : i ≤ i / 2 + i / 2 + 1 := by omega
  calc ρ ^ (i / 2) * ρ ^ (i / 2)
      = ρ⁻¹ * (ρ ^ (i / 2) * ρ ^ (i / 2) * ρ) := by
          rw [mul_comm (ρ⁻¹), mul_assoc, mul_inv_cancel₀ hρ₀.ne', mul_one]
    _ = ρ⁻¹ * ρ ^ (i / 2 + i / 2 + 1) := by rw [pow_add, pow_add, pow_one]
    _ ≤ ρ⁻¹ * ρ ^ i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ₀.le hρ₁ hle) (inv_nonneg.mpr hρ₀.le)

private lemma hasDerivAt_clm_line (c : (ℝ × ℝ) →L[ℝ] ℝ) (p₀ v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ c (p₀ + τ • v)) (c v) t := by
  have hfun : (fun τ : ℝ ↦ c (p₀ + τ • v)) = fun τ ↦ c p₀ + c v * τ :=
    funext fun τ ↦ by simp [map_add, map_smul, smul_eq_mul, mul_comm]
  rw [hfun]
  exact ((hasDerivAt_const t (c p₀)).fun_add ((hasDerivAt_id' t).const_mul (c v))).congr_deriv
    (by ring)

private def vertIntGrad (G : ℝ × ℝ → ℝ) (a c d : (ℝ × ℝ) →L[ℝ] ℝ) (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  G (a q, d q) • d - G (a q, c q) • c + (∫ z₂ in c q..d q, partialX₁ G (a q, z₂)) • a

private def horizIntGrad (G : ℝ × ℝ → ℝ) (a b d : (ℝ × ℝ) →L[ℝ] ℝ) (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  G (b q, d q) • b - G (a q, d q) • a + (∫ z₁ in a q..b q, partialX₂ G (z₁, d q)) • d

private lemma continuous_moving_integral_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E × ℝ → ℝ} {r s : E → ℝ} (hr : Continuous r) (hs : Continuous s) (hH : Continuous H) :
    Continuous (fun x ↦ ∫ z in r x..s x, H (x, z)) := by
  rw [← continuousOn_univ, ← contDiffOn_zero (𝕜 := ℝ)]
  exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
    (contDiffOn_zero.mpr hr.continuousOn) (contDiffOn_zero.mpr hs.continuousOn)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (contDiffOn_zero.mpr hH.continuousOn)

private lemma continuous_vertIntGrad {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (a c d : (ℝ × ℝ) →L[ℝ] ℝ) : Continuous (vertIntGrad G a c d) := by
  have hGc : Continuous G := hG.continuous
  have hG₁c : Continuous (partialX₁ G) :=
    continuousOn_univ.mp (continuousOn_partialX₁ isOpen_univ hG.contDiffOn)
  have h1 : Continuous (fun q ↦ G (a q, d q) • d) :=
    (hGc.comp (a.continuous.prodMk d.continuous)).smul continuous_const
  have h2 : Continuous (fun q ↦ G (a q, c q) • c) :=
    (hGc.comp (a.continuous.prodMk c.continuous)).smul continuous_const
  have hint : Continuous (fun q ↦ ∫ z₂ in c q..d q, partialX₁ G (a q, z₂)) :=
    continuous_moving_integral_univ c.continuous d.continuous
      (hG₁c.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd))
  exact (h1.sub h2).add (hint.smul continuous_const)

private lemma hasDerivAt_vertInt_line {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (a c d : (ℝ × ℝ) →L[ℝ] ℝ) (p₀ v : ℝ × ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z₂ in c (p₀ + t • v)..d (p₀ + t • v), G (a (p₀ + t • v), z₂))
      (vertIntGrad G a c d (p₀ + t₀ • v) v) t₀ := by
  have hGc : Continuous G := hG.continuous
  have hG₁c : Continuous (partialX₁ G) :=
    continuousOn_univ.mp (continuousOn_partialX₁ isOpen_univ hG.contDiffOn)
  have hline : Continuous (fun τ : ℝ ↦ p₀ + τ • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  let F : ℝ × ℝ → ℝ := fun q ↦ G (a (p₀ + q.1 • v), q.2)
  let Ft : ℝ × ℝ → ℝ := fun q ↦ partialX₁ G (a (p₀ + q.1 • v), q.2) * a v
  have hFc : Continuous F := hGc.comp ((a.continuous.comp (hline.comp continuous_fst)).prodMk
    continuous_snd)
  have hFtc : Continuous Ft :=
    (hG₁c.comp ((a.continuous.comp (hline.comp continuous_fst)).prodMk continuous_snd)).mul
      continuous_const
  have hderiv : ∀ z₂ ∈ (univ : Set ℝ), ∀ τ ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun σ ↦ F (σ, z₂)) (Ft (τ, z₂)) univ τ := fun z₂ _ τ _ ↦ by
    have hslice := hasDerivAt_slice_x₁
      ((hG.differentiable one_ne_zero) (a (p₀ + τ • v), z₂))
    exact ((hslice.comp τ (hasDerivAt_clm_line a p₀ v τ)).congr_deriv rfl).hasDerivWithinAt
  have hmov := hasDerivAt_moving_rectIntegral convex_univ convex_univ ⟨0, by simp⟩ (by simp)
    (mem_univ _) (mem_univ _) hFc.continuousOn hFtc.continuousOn hderiv
    (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _)
    (hasDerivAt_clm_line c p₀ v t₀) (hasDerivAt_clm_line d p₀ v t₀)
  have hint : (∫ z₂ in c (p₀ + t₀ • v)..d (p₀ + t₀ • v), Ft (t₀, z₂)) =
      (∫ z₂ in c (p₀ + t₀ • v)..d (p₀ + t₀ • v), partialX₁ G (a (p₀ + t₀ • v), z₂)) * a v :=
    intervalIntegral.integral_mul_const (a v) _
  simpa only [F, vertIntGrad, hint, add_apply, sub_apply, smul_apply, smul_eq_mul] using hmov

private lemma hasFDerivAt_vertInt {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (a c d : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q ↦ ∫ z₂ in c q..d q, G (a q, z₂)) (vertIntGrad G a c d p) p := by
  have hg₁ : Continuous (fun q ↦ vertIntGrad G a c d q (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0)).continuous.comp (continuous_vertIntGrad hG a c d)
  have hg₂ : Continuous (fun q ↦ vertIntGrad G a c d q (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, (1 : ℝ))).continuous.comp (continuous_vertIntGrad hG a c d)
  exact (hasFDerivAt_of_slice_derivs
    (u := fun q ↦ ∫ z₂ in c q..d q, G (a q, z₂))
    (g₁ := fun q ↦ vertIntGrad G a c d q (1, 0))
    (g₂ := fun q ↦ vertIntGrad G a c d q (0, 1))
    (p := p) one_pos
    (fun q _ ↦ by
      have hpt : ∀ t : ℝ, (0, q.2) + t • (1, 0) = (t, q.2) := fun t ↦ by ext <;> simp
      have h1 := hasDerivAt_vertInt_line hG a c d (0, q.2) (1, 0) q.1
      rw [show (0, q.2) + q.1 • (1, 0) = q by ext <;> simp] at h1
      simpa only [hpt] using h1)
    (fun q _ ↦ by
      have hpt : ∀ s : ℝ, (q.1, 0) + s • (0, 1) = (q.1, s) := fun s ↦ by ext <;> simp
      have h2 := hasDerivAt_vertInt_line hG a c d (q.1, 0) (0, 1) q.2
      rw [show (q.1, 0) + q.2 • (0, 1) = q by ext <;> simp] at h2
      simpa only [hpt] using h2)
    hg₁.continuousAt hg₂.continuousAt).congr_fderiv (by ext <;> simp)

private lemma horizIntGrad_eq_swap {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (a b d : (ℝ × ℝ) →L[ℝ] ℝ) (q : ℝ × ℝ) :
    horizIntGrad G a b d q = vertIntGrad (fun x : ℝ × ℝ ↦ G (x.2, x.1)) d a b q := by
  have hG_swap : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ G (x.2, x.1)) :=
    hG.comp (contDiff_snd.prodMk contDiff_fst)
  have hpartial : ∀ y x : ℝ,
      partialX₁ (fun p : ℝ × ℝ ↦ G (p.2, p.1)) (y, x) = partialX₂ G (x, y) := fun y x ↦ by
    rw [partialX₁_eq_deriv ((hG_swap.differentiable one_ne_zero) (y, x)),
      partialX₂_eq_deriv ((hG.differentiable one_ne_zero) (x, y))]
  simp only [horizIntGrad, vertIntGrad]
  congr 2
  exact intervalIntegral.integral_congr fun z₁ _ ↦ (hpartial (d q) z₁).symm

private lemma continuous_horizIntGrad {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (a b d : (ℝ × ℝ) →L[ℝ] ℝ) : Continuous (horizIntGrad G a b d) := by
  have hG_swap : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ G (x.2, x.1)) :=
    hG.comp (contDiff_snd.prodMk contDiff_fst)
  exact (continuous_vertIntGrad hG_swap d a b).congr fun q ↦ (horizIntGrad_eq_swap hG a b d q).symm

private lemma hasFDerivAt_horizInt {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (a b d : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q ↦ ∫ z₁ in a q..b q, G (z₁, d q)) (horizIntGrad G a b d p) p := by
  have hG_swap : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ G (x.2, x.1)) :=
    hG.comp (contDiff_snd.prodMk contDiff_fst)
  rw [horizIntGrad_eq_swap hG a b d p]
  exact hasFDerivAt_vertInt hG_swap d a b p

private def darbouxTermDir (G : ℝ × ℝ → ℝ) (α β : ℝ) (v q : ℝ × ℝ) (i : ℕ) : ℝ :=
  (∫ z₂ in (darbouxP α β q (i + 1)).2..(darbouxP α β q i).2,
      G ((darbouxP α β q i).1, z₂)) * (darbouxP α β v i).1 -
    (∫ z₂ in (darbouxP α β q (i + 1)).2..(darbouxP α β q i).2,
      G ((darbouxP α β q (i + 1)).1, z₂)) * (darbouxP α β v (i + 1)).1 +
    ((∫ z₁ in (darbouxP α β q (i + 1)).1..(darbouxP α β q i).1,
        G (z₁, (darbouxP α β q i).2)) * (darbouxP α β v i).2 -
      (∫ z₁ in (darbouxP α β q (i + 1)).1..(darbouxP α β q i).1,
        G (z₁, (darbouxP α β q (i + 1)).2)) * (darbouxP α β v (i + 1)).2)

private lemma darbouxTermDir_fst_eq (G : ℝ × ℝ → ℝ) (α β : ℝ) (q : ℝ × ℝ) (i : ℕ) :
    darbouxTermDir G α β (1, 0) q i = darbouxTermFstDeriv G α β q i := by
  simp [darbouxTermDir, darbouxTermFstDeriv_apply]

private lemma darbouxTermDir_snd_eq (G : ℝ × ℝ → ℝ) (α β : ℝ) (q : ℝ × ℝ) (i : ℕ) :
    darbouxTermDir G α β (0, 1) q i = darbouxTermSndDeriv G α β q i := by
  simp [darbouxTermDir, darbouxTermSndDeriv_apply]

private def darbouxTermDirGrad (G : ℝ × ℝ → ℝ) (α β : ℝ) (v : ℝ × ℝ) (i : ℕ)
    (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let b := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β i
  let c := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let d := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β i
  b v • vertIntGrad G b c d q - a v • vertIntGrad G a c d q +
    (d v • horizIntGrad G a b d q - c v • horizIntGrad G a b c q)

private lemma continuous_darbouxTermDirGrad {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (α β : ℝ) (v : ℝ × ℝ) (i : ℕ) : Continuous (darbouxTermDirGrad G α β v i) := by
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let b := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β i
  let c := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let d := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β i
  change Continuous (fun q ↦
    b v • vertIntGrad G b c d q - a v • vertIntGrad G a c d q +
      (d v • horizIntGrad G a b d q - c v • horizIntGrad G a b c q))
  exact (((continuous_vertIntGrad hG b c d).const_smul (b v)).sub
    ((continuous_vertIntGrad hG a c d).const_smul (a v))).add
    (((continuous_horizIntGrad hG a b d).const_smul (d v)).sub
      ((continuous_horizIntGrad hG a b c).const_smul (c v)))

private lemma hasFDerivAt_darbouxTermDir {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (α β : ℝ) (v : ℝ × ℝ) (i : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q ↦ darbouxTermDir G α β v q i) (darbouxTermDirGrad G α β v i p) p := by
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let b := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β i
  let c := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let d := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β i
  have h1 : HasFDerivAt (fun q ↦ (∫ z₂ in c q..d q, G (b q, z₂)) * b v)
      (b v • vertIntGrad G b c d p) p :=
    ((hasFDerivAt_vertInt hG b c d p).mul_const (b v)).congr_fderiv (by ext <;> simp)
  have h2 : HasFDerivAt (fun q ↦ (∫ z₂ in c q..d q, G (a q, z₂)) * a v)
      (a v • vertIntGrad G a c d p) p :=
    ((hasFDerivAt_vertInt hG a c d p).mul_const (a v)).congr_fderiv (by ext <;> simp)
  have h3 : HasFDerivAt (fun q ↦ (∫ z₁ in a q..b q, G (z₁, d q)) * d v)
      (d v • horizIntGrad G a b d p) p :=
    ((hasFDerivAt_horizInt hG a b d p).mul_const (d v)).congr_fderiv (by ext <;> simp)
  have h4 : HasFDerivAt (fun q ↦ (∫ z₁ in a q..b q, G (z₁, c q)) * c v)
      (c v • horizIntGrad G a b c p) p :=
    ((hasFDerivAt_horizInt hG a b c p).mul_const (c v)).congr_fderiv (by ext <;> simp)
  have hcomb := HasFDerivAt.fun_add (h1.fun_sub h2) (h3.fun_sub h4)
  have heq : (fun q ↦
        (∫ z₂ in c q..d q, G (b q, z₂)) * b v - (∫ z₂ in c q..d q, G (a q, z₂)) * a v +
          ((∫ z₁ in a q..b q, G (z₁, d q)) * d v - (∫ z₁ in a q..b q, G (z₁, c q)) * c v)) =
      fun q ↦ darbouxTermDir G α β v q i := by
    ext q
    simp only [darbouxTermDir, a, b, c, d, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', darbouxPLin_apply]
  rw [heq] at hcomb
  exact hcomb

private lemma darbouxTermDirGrad_norm_le {G : ℝ × ℝ → ℝ} {α β R M₀ M₁ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hG_bd : ∀ z ∈ darbouxCompact α β R, |G z| ≤ M₀)
    (hG₁_bd : ∀ z ∈ darbouxCompact α β R, |partialX₁ G z| ≤ M₁)
    (hG₂_bd : ∀ z ∈ darbouxCompact α β R, |partialX₂ G z| ≤ M₁)
    {q : ℝ × ℝ} (hq : q ∈ darbouxCompact α β R) (v : ℝ × ℝ) (i : ℕ) :
    ‖darbouxTermDirGrad G α β v i q‖ ≤
      (8 * M₀ + 2 * M₁ * (β + 1) * R) * ‖v‖ * (α * β⁻¹)⁻¹ * (α * β⁻¹) ^ i := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hρ_pos : 0 < α * β⁻¹ := mul_pos hα (inv_pos.mpr hβ)
  have hρ_lt : α * β⁻¹ < 1 := (div_lt_one hβ).mpr (hα1.trans hβ1)
  have hq' := (mem_darbouxCompact_iff α β R q).mp hq
  have hR : 0 ≤ R := hq'.1.trans hq'.2.1
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let b := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L darbouxPLin α β i
  let c := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β (i + 1)
  let d := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L darbouxPLin α β i
  have hop : ∀ k : ℕ, i ≤ k → k ≤ i + 1 →
      ∀ w, ‖darbouxPLin α β k w‖ ≤ (α * β⁻¹) ^ (i / 2) * ‖w‖ := fun k hk hk1 w ↦ by
    rw [darbouxPLin_apply]
    exact (darbouxP_norm_le hα hα1 hβ1 w k).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by omega)) (norm_nonneg w))
  have hb_op : ‖b‖ ≤ (α * β⁻¹) ^ (i / 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hρ_pos.le _) fun w ↦
      (norm_fst_le _).trans (hop i le_rfl (Nat.le_succ i) w)
  have hd_op : ‖d‖ ≤ (α * β⁻¹) ^ (i / 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hρ_pos.le _) fun w ↦
      (norm_snd_le _).trans (hop i le_rfl (Nat.le_succ i) w)
  have ha_op : ‖a‖ ≤ (α * β⁻¹) ^ (i / 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hρ_pos.le _) fun w ↦
      (norm_fst_le _).trans (hop (i + 1) (Nat.le_succ i) le_rfl w)
  have hc_op : ‖c‖ ≤ (α * β⁻¹) ^ (i / 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hρ_pos.le _) fun w ↦
      (norm_snd_le _).trans (hop (i + 1) (Nat.le_succ i) le_rfl w)
  have hqc := darbouxCompact_subset_darbouxCone α β R hq
  have hle1 : a q ≤ b q := by
    simpa [a, b, darbouxPLin_apply] using darbouxP_succ_fst_le hα.le hβ hqc i
  have hle2 : c q ≤ d q := by
    simpa [c, d, darbouxPLin_apply] using darbouxP_succ_snd_le hα.le hβ hqc i
  have hrect := darboux_rect_subset_darbouxCompact hα.le hβ hq i
  have hmem_rect : ∀ {x y : ℝ}, x ∈ Icc (a q) (b q) → y ∈ Icc (c q) (d q) →
      (x, y) ∈ darbouxCompact α β R := fun hx hy ↦
    hrect ⟨by simpa [a, b, darbouxPLin_apply] using hx,
      by simpa [c, d, darbouxPLin_apply] using hy⟩
  have h0 := (mem_darbouxCompact_iff α β R _).mp
    (hmem_rect (left_mem_Icc.mpr hle1) (left_mem_Icc.mpr hle2))
  have h1 := (mem_darbouxCompact_iff α β R _).mp
    (hmem_rect (right_mem_Icc.mpr hle1) (right_mem_Icc.mpr hle2))
  have hlen1 : b q - a q ≤ R := by linarith [h0.1, h1.2.1]
  have hlen2 : d q - c q ≤ β * R := by
    have : 0 ≤ c q := by nlinarith [h0.1, h0.2.2.1]
    nlinarith [h1.2.1, h1.2.2.2]
  have hvert_bd : ∀ {x : (ℝ × ℝ) →L[ℝ] ℝ}, x q ∈ Icc (a q) (b q) →
      ‖x‖ ≤ (α * β⁻¹) ^ (i / 2) →
      ‖vertIntGrad G x c d q‖ ≤ (2 * M₀ + M₁ * β * R) * (α * β⁻¹) ^ (i / 2) := by
    intro x hx hxn
    have hint_bd : |∫ z₂ in c q..d q, partialX₁ G (x q, z₂)| ≤ M₁ * (β * R) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁)
        (f := fun z₂ ↦ partialX₁ G (x q, z₂)) (a := c q) (b := d q) fun z₂ hz₂ ↦ by
          rw [Real.norm_eq_abs]
          exact hG₁_bd _ (hmem_rect hx (uIcc_of_le hle2 ▸ uIoc_subset_uIcc hz₂))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle2)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left hlen2 hM₁)
    calc ‖vertIntGrad G x c d q‖
        ≤ ‖G (x q, d q) • d‖ + ‖G (x q, c q) • c‖ +
            ‖(∫ z₂ in c q..d q, partialX₁ G (x q, z₂)) • x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M₀ * (α * β⁻¹) ^ (i / 2) + M₀ * (α * β⁻¹) ^ (i / 2) +
            (M₁ * (β * R)) * (α * β⁻¹) ^ (i / 2) := by
          simp only [norm_smul, Real.norm_eq_abs]
          exact add_le_add (add_le_add
            (mul_le_mul (hG_bd _ (hmem_rect hx (right_mem_Icc.mpr hle2))) hd_op
              (norm_nonneg _) hM₀)
            (mul_le_mul (hG_bd _ (hmem_rect hx (left_mem_Icc.mpr hle2))) hc_op
              (norm_nonneg _) hM₀))
            (mul_le_mul hint_bd hxn (norm_nonneg _) (by positivity))
      _ = (2 * M₀ + M₁ * β * R) * (α * β⁻¹) ^ (i / 2) := by ring
  have hhoriz_bd : ∀ {y : (ℝ × ℝ) →L[ℝ] ℝ}, y q ∈ Icc (c q) (d q) →
      ‖y‖ ≤ (α * β⁻¹) ^ (i / 2) →
      ‖horizIntGrad G a b y q‖ ≤ (2 * M₀ + M₁ * R) * (α * β⁻¹) ^ (i / 2) := by
    intro y hy hyn
    have hint_bd : |∫ z₁ in a q..b q, partialX₂ G (z₁, y q)| ≤ M₁ * R := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁)
        (f := fun z₁ ↦ partialX₂ G (z₁, y q)) (a := a q) (b := b q) fun z₁ hz₁ ↦ by
          rw [Real.norm_eq_abs]
          exact hG₂_bd _ (hmem_rect (uIcc_of_le hle1 ▸ uIoc_subset_uIcc hz₁) hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left hlen1 hM₁)
    calc ‖horizIntGrad G a b y q‖
        ≤ ‖G (b q, y q) • b‖ + ‖G (a q, y q) • a‖ +
            ‖(∫ z₁ in a q..b q, partialX₂ G (z₁, y q)) • y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M₀ * (α * β⁻¹) ^ (i / 2) + M₀ * (α * β⁻¹) ^ (i / 2) +
            (M₁ * R) * (α * β⁻¹) ^ (i / 2) := by
          simp only [norm_smul, Real.norm_eq_abs]
          exact add_le_add (add_le_add
            (mul_le_mul (hG_bd _ (hmem_rect (right_mem_Icc.mpr hle1) hy)) hb_op
              (norm_nonneg _) hM₀)
            (mul_le_mul (hG_bd _ (hmem_rect (left_mem_Icc.mpr hle1) hy)) ha_op
              (norm_nonneg _) hM₀))
            (mul_le_mul hint_bd hyn (norm_nonneg _) (by positivity))
      _ = (2 * M₀ + M₁ * R) * (α * β⁻¹) ^ (i / 2) := by ring
  have hv_bd : ∀ L : (ℝ × ℝ) →L[ℝ] ℝ, ‖L‖ ≤ (α * β⁻¹) ^ (i / 2) →
      |L v| ≤ (α * β⁻¹) ^ (i / 2) * ‖v‖ := fun L hL ↦
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
  have hpow2 := pow_half_mul_pow_half_le hρ_pos hρ_lt.le i
  have hC_nn : 0 ≤ (8 * M₀ + 2 * M₁ * (β + 1) * R) * ‖v‖ := by positivity
  calc ‖darbouxTermDirGrad G α β v i q‖
      ≤ (‖b v • vertIntGrad G b c d q‖ + ‖a v • vertIntGrad G a c d q‖) +
          (‖d v • horizIntGrad G a b d q‖ + ‖c v • horizIntGrad G a b c q‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
    _ ≤ ((α * β⁻¹) ^ (i / 2) * ‖v‖ * ((2 * M₀ + M₁ * β * R) * (α * β⁻¹) ^ (i / 2)) +
          (α * β⁻¹) ^ (i / 2) * ‖v‖ * ((2 * M₀ + M₁ * β * R) * (α * β⁻¹) ^ (i / 2))) +
          ((α * β⁻¹) ^ (i / 2) * ‖v‖ * ((2 * M₀ + M₁ * R) * (α * β⁻¹) ^ (i / 2)) +
          (α * β⁻¹) ^ (i / 2) * ‖v‖ * ((2 * M₀ + M₁ * R) * (α * β⁻¹) ^ (i / 2))) := by
        simp only [norm_smul, Real.norm_eq_abs]
        exact add_le_add
          (add_le_add
            (mul_le_mul (hv_bd _ hb_op) (hvert_bd (right_mem_Icc.mpr hle1) hb_op)
              (norm_nonneg _) (by positivity))
            (mul_le_mul (hv_bd _ ha_op) (hvert_bd (left_mem_Icc.mpr hle1) ha_op)
              (norm_nonneg _) (by positivity)))
          (add_le_add
            (mul_le_mul (hv_bd _ hd_op) (hhoriz_bd (right_mem_Icc.mpr hle2) hd_op)
              (norm_nonneg _) (by positivity))
            (mul_le_mul (hv_bd _ hc_op) (hhoriz_bd (left_mem_Icc.mpr hle2) hc_op)
              (norm_nonneg _) (by positivity)))
    _ = (8 * M₀ + 2 * M₁ * (β + 1) * R) * ‖v‖ *
          ((α * β⁻¹) ^ (i / 2) * (α * β⁻¹) ^ (i / 2)) := by ring
    _ ≤ (8 * M₀ + 2 * M₁ * (β + 1) * R) * ‖v‖ * ((α * β⁻¹)⁻¹ * (α * β⁻¹) ^ i) :=
        mul_le_mul_of_nonneg_left hpow2 hC_nn
    _ = (8 * M₀ + 2 * M₁ * (β + 1) * R) * ‖v‖ * (α * β⁻¹)⁻¹ * (α * β⁻¹) ^ i := by ring

private lemma compact_abs_bound {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f S) :
    ∃ M ≥ 0, ∀ z ∈ S, |f z| ≤ M := by
  obtain ⟨z₀, _, hz₀⟩ := hS.exists_isMaxOn hne (continuous_abs.comp_continuousOn hf)
  exact ⟨|f z₀|, abs_nonneg _, fun z hz ↦ hz₀ hz⟩

private lemma darbouxOperator_second_deriv_data {G : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hR : 0 ≤ R) (hG : ContDiff ℝ 1 G) :
    ∃ v₁ v₂ w₁ w₂ : ℕ → ℝ,
      Summable v₁ ∧ Summable v₂ ∧ Summable w₁ ∧ Summable w₂ ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        HasFDerivWithinAt (fun x ↦ (-1 : ℝ) ^ i * darbouxRectTerm G α β x i)
          (((-1 : ℝ) ^ i * darbouxTermFstDeriv G α β q i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((-1 : ℝ) ^ i * darbouxTermSndDeriv G α β q i) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (darbouxCompact α β R) q) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        HasFDerivWithinAt (fun x ↦ (-1 : ℝ) ^ i * darbouxTermFstDeriv G α β x i)
          ((-1 : ℝ) ^ i • darbouxTermDirGrad G α β (1, 0) i q) (darbouxCompact α β R) q) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        HasFDerivWithinAt (fun x ↦ (-1 : ℝ) ^ i * darbouxTermSndDeriv G α β x i)
          ((-1 : ℝ) ^ i • darbouxTermDirGrad G α β (0, 1) i q) (darbouxCompact α β R) q) ∧
      (∀ i, ContinuousOn (fun q ↦ (-1 : ℝ) ^ i • darbouxTermDirGrad G α β (1, 0) i q)
        (darbouxCompact α β R)) ∧
      (∀ i, ContinuousOn (fun q ↦ (-1 : ℝ) ^ i • darbouxTermDirGrad G α β (0, 1) i q)
        (darbouxCompact α β R)) ∧
      (∀ q ∈ darbouxCompact α β R,
        Summable fun i ↦ (-1 : ℝ) ^ i * darbouxRectTerm G α β q i) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        ‖(-1 : ℝ) ^ i * darbouxTermFstDeriv G α β q i‖ ≤ v₁ i) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        ‖(-1 : ℝ) ^ i * darbouxTermSndDeriv G α β q i‖ ≤ v₂ i) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        ‖(-1 : ℝ) ^ i • darbouxTermDirGrad G α β (1, 0) i q‖ ≤ w₁ i) ∧
      (∀ i q, q ∈ darbouxCompact α β R →
        ‖(-1 : ℝ) ^ i • darbouxTermDirGrad G α β (0, 1) i q‖ ≤ w₂ i) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α ≤ β := (hα1.trans hβ1).le
  have hρ_pos : 0 < α * β⁻¹ := mul_pos hα (inv_pos.mpr hβ)
  have hρ_lt : α * β⁻¹ < 1 := (div_lt_one hβ).mpr (hα1.trans hβ1)
  have hne : (darbouxCompact α β R).Nonempty :=
    ⟨(0, 0), (mem_darbouxCompact_iff α β R _).mpr ⟨le_rfl, hR, by simp, by simp⟩⟩
  have hcomp : IsCompact (darbouxCompact α β R) := isCompact_darbouxCompact α β R
  obtain ⟨M₀, hM₀, hG_bd⟩ := compact_abs_bound hcomp hne hG.continuous.continuousOn
  obtain ⟨M₁₁, hM₁₁, hG₁_bd⟩ := compact_abs_bound hcomp hne
    ((continuousOn_partialX₁ isOpen_univ hG.contDiffOn).mono (subset_univ _))
  obtain ⟨M₁₂, hM₁₂, hG₂_bd⟩ := compact_abs_bound hcomp hne
    ((continuousOn_partialX₂ isOpen_univ hG.contDiffOn).mono (subset_univ _))
  let M₁ := max M₁₁ M₁₂
  have hM₁ : 0 ≤ M₁ := le_max_of_le_left hM₁₁
  have hG₁_bd' : ∀ z ∈ darbouxCompact α β R, |partialX₁ G z| ≤ M₁ := fun z hz ↦
    (hG₁_bd z hz).trans (le_max_left _ _)
  have hG₂_bd' : ∀ z ∈ darbouxCompact α β R, |partialX₂ G z| ≤ M₁ := fun z hz ↦
    (hG₂_bd z hz).trans (le_max_right _ _)
  have hgeom : Summable (fun i : ℕ ↦ (α * β⁻¹) ^ i) :=
    summable_geometric_of_lt_one hρ_pos.le hρ_lt
  refine ⟨fun i ↦ 2 * M₀ * β * R * (α * β⁻¹) ^ i,
    fun i ↦ 2 * M₀ * β * α⁻¹ * R * (α * β⁻¹) ^ i,
    fun i ↦ (8 * M₀ + 2 * M₁ * (β + 1) * R) * ‖((1 : ℝ), (0 : ℝ))‖ * (α * β⁻¹)⁻¹ *
      (α * β⁻¹) ^ i,
    fun i ↦ (8 * M₀ + 2 * M₁ * (β + 1) * R) * ‖((0 : ℝ), (1 : ℝ))‖ * (α * β⁻¹)⁻¹ *
      (α * β⁻¹) ^ i,
    hgeom.mul_left _, hgeom.mul_left _, hgeom.mul_left _, hgeom.mul_left _,
    fun i q hq ↦ ((hasFDerivWithinAt_darbouxRectTerm hα.le hβ hαβ
        hG.continuous.continuousOn hq i).const_smul ((-1 : ℝ) ^ i)).congr_fderiv
      (by ext <;> simp [smul_eq_mul]),
    fun i q _ ↦ ((hasFDerivAt_darbouxTermDir hG α β (1, 0) i q).hasFDerivWithinAt.const_smul
      ((-1 : ℝ) ^ i)).congr (fun _ _ ↦ by simp [darbouxTermDir_fst_eq])
      (by simp [darbouxTermDir_fst_eq]),
    fun i q _ ↦ ((hasFDerivAt_darbouxTermDir hG α β (0, 1) i q).hasFDerivWithinAt.const_smul
      ((-1 : ℝ) ^ i)).congr (fun _ _ ↦ by simp [darbouxTermDir_snd_eq])
      (by simp [darbouxTermDir_snd_eq]),
    fun i ↦ ((continuous_darbouxTermDirGrad hG α β (1, 0) i).const_smul
      ((-1 : ℝ) ^ i)).continuousOn,
    fun i ↦ ((continuous_darbouxTermDirGrad hG α β (0, 1) i).const_smul
      ((-1 : ℝ) ^ i)).continuousOn,
    fun q hq ↦ Summable.of_norm_bounded (hgeom.mul_left (M₀ * β * R ^ 2)) fun i ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using
        darbouxRectTerm_norm_le hα.le hβ hM₀ hG_bd hq i,
    fun i q hq ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using
        darbouxTermFstDeriv_norm_le hα hβ hαβ hM₀ hG_bd hq i,
    fun i q hq ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using
        darbouxTermSndDeriv_norm_le hα hαβ hM₀ hG_bd hq i,
    fun i q hq ↦ by
      simpa [norm_smul, Real.norm_eq_abs] using
        darbouxTermDirGrad_norm_le hα hα1 hβ1 hM₀ hM₁ hG_bd hG₁_bd' hG₂_bd' hq (1, 0) i,
    fun i q hq ↦ by
      simpa [norm_smul, Real.norm_eq_abs] using
        darbouxTermDirGrad_norm_le hα hα1 hβ1 hM₀ hM₁ hG_bd hG₁_bd' hG₂_bd' hq (0, 1) i⟩

/-- Second-order `C²` regularity of `darbouxOperator F α β` on the closed sector
`darbouxCone α β` whenever `F ∈ C¹(darbouxCone α β)`. -/
theorem contDiffOn_two_darbouxOperator {F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContDiffOn ℝ 1 F (darbouxCone α β)) :
    ContDiffOn ℝ 2 (darbouxOperator F α β) (darbouxCone α β) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α < β := hα1.trans hβ1
  let F_ext := extDarbouxOne α β F
  have hF_ext : ContDiff ℝ 1 F_ext := contDiff_one_extDarbouxOne hαβ hF
  have hF_eq : EqOn F_ext F (darbouxCone α β) := extDarbouxOne_eqOn hαβ F
  intro p hp
  have hp' := (mem_darbouxCone_iff α β p).mp hp
  set S := darbouxCompact α β (p.1 + 1)
  have hR : 0 ≤ p.1 + 1 := by linarith [hp'.1]
  have hpR : 0 < p.1 + 1 := by linarith [hp'.1]
  obtain ⟨v₁, v₂, w₁, w₂, hv₁, hv₂, hw₁, hw₂, hfd, hg₁, hg₂, hc₁, hc₂, hf_sum, hb₁, hb₂,
    hbw₁, hbw₂⟩ := darbouxOperator_second_deriv_data hα hα1 hβ1 hR hF_ext
  have hcS := (convex_contDiffOn_two_tsum (convex_darbouxCompact α β (p.1 + 1))
    (uniqueDiffOn_darbouxCompact hαβ hpR) hv₁ hv₂ hw₁ hw₂
    hfd hg₁ hg₂ hc₁ hc₂ hf_sum hb₁ hb₂ hbw₁ hbw₂).1
  have heq_op : EqOn (darbouxOperator F_ext α β) (darbouxOperator F α β) S := by
    intro q hq
    simp only [darbouxOperator_apply]
    congr 1; ext i
    rw [(darbouxTerms_eqOn_of_eqOn hα.le hβ hF_eq
      (darbouxCompact_subset_darbouxCone α β _ hq) i).1]
  have hpS : p ∈ S := (mem_darbouxCompact_iff α β (p.1 + 1) p).mpr
    ⟨hp'.1, by linarith, hp'.2.1, hp'.2.2⟩
  exact ((hcS.congr fun q hq ↦ (heq_op hq).symm.trans (darbouxOperator_apply F_ext α β q)) p
    hpS).mono_of_mem_nhdsWithin (darbouxCompact_mem_nhdsWithin (by linarith))

end DarbouxRegularity

/-! ### Mixed partial derivative `∂_{x₁} ∂_{x₂} (darbouxOperator F α β) = F` -/

section DarbouxMixedPartial

private lemma hasDerivAt_integral_const_upper {g : ℝ → ℝ} (hg : Continuous g)
    (a c t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z in a..(c * t), g z) (g (c * t₀) * c) t₀ := by
  have h := hasDerivAt_moving_rectIntegral (F := fun q : ℝ × ℝ ↦ g q.2)
    (Ft := fun _ ↦ (0 : ℝ)) convex_univ convex_univ ⟨0, by simp⟩ (by simp) (mem_univ _)
    (mem_univ _) (hg.comp continuous_snd).continuousOn continuousOn_const
    (fun z _ τ _ ↦ by simpa using hasDerivWithinAt_const τ univ (g z))
    (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _)
    (hasDerivAt_const t₀ a)
    (((hasDerivAt_id' t₀).const_mul c).congr_deriv (mul_one c))
  simpa only [intervalIntegral.integral_zero, add_zero, mul_zero, sub_zero] using h

private lemma hasDerivAt_integral_const_lower {g : ℝ → ℝ} (hg : Continuous g) (c b t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z in (c * t)..b, g z) (-(g (c * t₀) * c)) t₀ :=
  (hasDerivAt_integral_const_upper hg b c t₀).fun_neg.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ intervalIntegral.integral_symm _ _)

private lemma hasDerivAt_darbouxTermSndDeriv_fst_slice {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (α β : ℝ) (p : ℝ × ℝ) (i : ℕ) :
    HasDerivAt (fun t ↦ darbouxTermSndDeriv G α β (t, p.2) i)
      ((α * β⁻¹) ^ i * G (darbouxP α β p i) +
        (α * β⁻¹) ^ (i + 1) * G (darbouxP α β p (i + 1))) p.1 := by
  rcases Nat.even_or_odd' i with ⟨n, rfl | rfl⟩
  · have hfun : (fun t ↦ darbouxTermSndDeriv G α β (t, p.2) (2 * n)) = fun t ↦
        -(α * β⁻¹) ^ n * β⁻¹ *
            (∫ z₂ in ((α * β⁻¹) ^ n * α * t)..((α * β⁻¹) ^ n * p.2),
              G ((α * β⁻¹) ^ n * β⁻¹ * p.2, z₂)) +
          (α * β⁻¹) ^ n *
            (∫ z₁ in ((α * β⁻¹) ^ n * β⁻¹ * p.2)..((α * β⁻¹) ^ n * t),
              G (z₁, (α * β⁻¹) ^ n * p.2)) := by
      ext t; rw [darbouxTermSndDeriv_even, darbouxP_even, darbouxP_odd]
    rw [hfun]
    have hd1 := ((hasDerivAt_integral_const_lower
        (g := fun z₂ ↦ G ((α * β⁻¹) ^ n * β⁻¹ * p.2, z₂))
        (hG.comp (continuous_const.prodMk continuous_id)) ((α * β⁻¹) ^ n * α)
        ((α * β⁻¹) ^ n * p.2) p.1).const_mul (-(α * β⁻¹) ^ n * β⁻¹)).congr_deriv
      (g' := (α * β⁻¹) ^ (2 * n + 1) * G (darbouxP α β p (2 * n + 1)))
      (by rw [darbouxP_odd, pow_succ, two_mul, pow_add]; ring)
    have hd2 := ((hasDerivAt_integral_const_upper
        (g := fun z₁ ↦ G (z₁, (α * β⁻¹) ^ n * p.2))
        (hG.comp (continuous_id.prodMk continuous_const)) ((α * β⁻¹) ^ n * β⁻¹ * p.2)
        ((α * β⁻¹) ^ n) p.1).const_mul ((α * β⁻¹) ^ n)).congr_deriv
      (g' := (α * β⁻¹) ^ (2 * n) * G (darbouxP α β p (2 * n)))
      (by rw [darbouxP_even, two_mul, pow_add]; ring)
    exact (hd1.fun_add hd2).congr_deriv (add_comm _ _)
  · have hfun : (fun t ↦ darbouxTermSndDeriv G α β (t, p.2) (2 * n + 1)) = fun t ↦
        (α * β⁻¹) ^ n * β⁻¹ *
            (∫ z₂ in ((α * β⁻¹) ^ (n + 1) * p.2)..((α * β⁻¹) ^ n * α * t),
              G ((α * β⁻¹) ^ n * β⁻¹ * p.2, z₂)) -
          (α * β⁻¹) ^ (n + 1) *
            (∫ z₁ in ((α * β⁻¹) ^ (n + 1) * t)..((α * β⁻¹) ^ n * β⁻¹ * p.2),
              G (z₁, (α * β⁻¹) ^ (n + 1) * p.2)) := by
      ext t; rw [darbouxTermSndDeriv_odd, darbouxP_odd,
        show 2 * n + 2 = 2 * (n + 1) by ring, darbouxP_even]
    rw [hfun]
    have hd1 := ((hasDerivAt_integral_const_upper
        (g := fun z₂ ↦ G ((α * β⁻¹) ^ n * β⁻¹ * p.2, z₂))
        (hG.comp (continuous_const.prodMk continuous_id)) ((α * β⁻¹) ^ (n + 1) * p.2)
        ((α * β⁻¹) ^ n * α) p.1).const_mul ((α * β⁻¹) ^ n * β⁻¹)).congr_deriv
      (g' := (α * β⁻¹) ^ (2 * n + 1) * G (darbouxP α β p (2 * n + 1)))
      (by rw [darbouxP_odd, pow_succ, two_mul, pow_add]; ring)
    have hd2 := ((hasDerivAt_integral_const_lower
        (g := fun z₁ ↦ G (z₁, (α * β⁻¹) ^ (n + 1) * p.2))
        (hG.comp (continuous_id.prodMk continuous_const)) ((α * β⁻¹) ^ (n + 1))
        ((α * β⁻¹) ^ n * β⁻¹ * p.2) p.1).const_mul ((α * β⁻¹) ^ (n + 1))).congr_deriv
      (g' := -((α * β⁻¹) ^ (2 * n + 1 + 1) * G (darbouxP α β p (2 * n + 1 + 1))))
      (by rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, darbouxP_even, two_mul, pow_add]; ring)
    exact (hd1.fun_sub hd2).congr_deriv (by ring)

/-- On `openDarbouxCone α β`, the mixed partial derivative `∂_{x₁} ∂_{x₂} (darbouxOperator F α β)`
equals `F` whenever `F ∈ C¹(darbouxCone α β)`. -/
theorem partialX₁X₂_darbouxOperator {F : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF : ContDiffOn ℝ 1 F (darbouxCone α β))
    {p : ℝ × ℝ} (hp : p ∈ openDarbouxCone α β) :
    partialX₁X₂ (darbouxOperator F α β) p = F p := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α < β := hα1.trans hβ1
  let F_ext := extDarbouxOne α β F
  have hF_ext : ContDiff ℝ 1 F_ext := contDiff_one_extDarbouxOne hαβ hF
  have hF_eq : EqOn F_ext F (darbouxCone α β) := extDarbouxOne_eqOn hαβ F
  have hp' := (mem_openDarbouxCone_iff α β p).mp hp
  set S := darbouxCompact α β (p.1 + 1)
  have hR : 0 ≤ p.1 + 1 := by linarith [hp'.1]
  have hp_int : p ∈ interior S := mem_interior_darbouxCompact hp (by linarith)
  have hp_S : p ∈ S := interior_subset hp_int
  obtain ⟨_, _, _, w₂, _, _, _, hw₂, _, _, hg₂, _, _, _, _, hb₂, _, hbw₂⟩ :=
    darbouxOperator_second_deriv_data hα hα1 hβ1 hR hF_ext
  have hg₂_sum : ∀ q ∈ S, Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * darbouxTermSndDeriv F_ext α β q n :=
    fun q hq ↦ Summable.of_norm_bounded (by assumption) fun n ↦ hb₂ n q hq
  have hfd_S := convex_hasFDerivWithinAt_tsum (convex_darbouxCompact α β (p.1 + 1)) hw₂ hg₂
    hg₂_sum hbw₂ hp_S
  have hfd_at := hfd_S.hasFDerivAt (mem_interior_iff_mem_nhds.mp hp_int)
  have hev_nhds : partialX₂ (darbouxOperator F α β) =ᶠ[𝓝 p]
      fun q ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * darbouxTermSndDeriv F_ext α β q n := by
    have hmem : openDarbouxCone α β ∩ S ∈ 𝓝 p :=
      Filter.inter_mem ((isOpen_openDarbouxCone α β).mem_nhds hp)
        (mem_interior_iff_mem_nhds.mp hp_int)
    refine Filter.eventually_of_mem hmem fun q hq ↦ ?_
    rw [partialX₂_darbouxOperator hα hα1 hβ1 hF.continuousOn hq.1]
    congr 1; ext n
    rw [(darbouxTerms_eqOn_of_eqOn hα.le hβ hF_eq
      (darbouxCompact_subset_darbouxCone α β _ hq.2) n).2.2]
  have hp12 : partialX₁X₂ (darbouxOperator F α β) p =
      (∑' n : ℕ, (-1 : ℝ) ^ n • darbouxTermDirGrad F_ext α β (0, 1) n p) (1, 0) := by
    rw [partialX₁X₂_apply, ← partialX₁_apply, partialX₁_congr_nhds hev_nhds, partialX₁_apply,
      hfd_at.fderiv]
  have hs_grad : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n • darbouxTermDirGrad F_ext α β (0, 1) n p :=
    Summable.of_norm_bounded hw₂ fun n ↦ hbw₂ n p hp_S
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have htsum_ev : (∑' n : ℕ, (-1 : ℝ) ^ n • darbouxTermDirGrad F_ext α β (0, 1) n p) (1, 0) =
      ∑' n : ℕ, ((-1 : ℝ) ^ n • darbouxTermDirGrad F_ext α β (0, 1) n p) (1, 0) :=
    ev.map_tsum hs_grad
  have hs_ev : Summable fun n : ℕ ↦
      ((-1 : ℝ) ^ n • darbouxTermDirGrad F_ext α β (0, 1) n p) (1, 0) :=
    hs_grad.map ev ev.continuous
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (α * β⁻¹) ^ n * F (darbouxP α β p n)
  have hterm_eq : ∀ n : ℕ,
      ((-1 : ℝ) ^ n • darbouxTermDirGrad F_ext α β (0, 1) n p) (1, 0) = a n - a (n + 1) := by
    intro n
    have hslice_grad : HasDerivAt (fun t ↦ darbouxTermSndDeriv F_ext α β (t, p.2) n)
        (darbouxTermDirGrad F_ext α β (0, 1) n p (1, 0)) p.1 := by
      rw [show (fun t ↦ darbouxTermSndDeriv F_ext α β (t, p.2) n) =
          fun t ↦ darbouxTermDir F_ext α β (0, 1) (t, p.2) n from
        funext fun t ↦ (darbouxTermDir_snd_eq _ _ _ _ n).symm]
      exact (hasFDerivAt_darbouxTermDir hF_ext α β (0, 1) n p).comp_hasDerivAt p.1
        (show HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 from
          (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hslice_exact := hasDerivAt_darbouxTermSndDeriv_fst_slice hF_ext.continuous α β p n
    have huniq := hslice_grad.unique hslice_exact
    have hp_cone := openDarbouxCone_subset_darbouxCone α β hp
    have hPn := hF_eq (darbouxP_mem_darbouxCone hα.le hβ hp_cone n)
    have hPn1 := hF_eq (darbouxP_mem_darbouxCone hα.le hβ hp_cone (n + 1))
    simp only [smul_apply, smul_eq_mul, huniq, hPn, hPn1]
    simp only [a, pow_succ]
    ring
  simp_rw [hterm_eq] at htsum_ev hs_ev
  have hlim_sum : Tendsto (fun N : ℕ ↦ a 0 - a N) atTop (𝓝 (∑' n : ℕ, (a n - a (n + 1)))) := by
    simpa only [Finset.sum_range_sub'] using hs_ev.hasSum.tendsto_sum_nat
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have hρ_pos : 0 < α * β⁻¹ := mul_pos hα (inv_pos.mpr hβ)
    have hρ_lt : α * β⁻¹ < 1 := (div_lt_one hβ).mpr hαβ
    have hF_lim : Tendsto (fun n ↦ F (darbouxP α β p n)) atTop (𝓝 (F (0, 0))) :=
      (hF.continuousOn (0, 0) (by simp)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_darbouxP_zero hα hα1 hβ1 p,
          Eventually.of_forall fun n ↦
            darbouxP_mem_darbouxCone hα.le hβ (openDarbouxCone_subset_darbouxCone α β hp) n⟩)
    have hnorm_lim : Tendsto (fun n : ℕ ↦ (α * β⁻¹) ^ n * ‖F (darbouxP α β p n)‖) atTop
        (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul hF_lim.norm
    refine squeeze_zero_norm (fun n ↦ ?_) hnorm_lim
    simp only [a, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_pos hα, abs_of_pos (inv_pos.mpr hβ)]
    exact le_rfl
  rw [hp12, htsum_ev, tendsto_nhds_unique hlim_sum (tendsto_const_nhds.sub ha_lim), sub_zero]
  simp [a]

end DarbouxMixedPartial

/-! ### Classical solution and uniqueness for the linear Darboux problem (Eq. (5.8)) -/

section LinearDarbouxProblem

/-- Existence of a classical `C²` solution to the linear second Darboux problem (Eq. (5.6) with
`λ = 0`, Eq. (5.8)): `u = darbouxOperator f α β` is `C²` on `darbouxCone α β`, satisfies
`∂_{x₁} ∂_{x₂} u = f` on `openDarbouxCone α β`, and vanishes on the boundary rays `x₂ = α x₁` and
`x₂ = β x₁`. -/
theorem darboux_linear_classical_solution {f : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hf : ContDiffOn ℝ 1 f (darbouxCone α β)) :
    ContDiffOn ℝ 2 (darbouxOperator f α β) (darbouxCone α β) ∧
      (∀ x ∈ openDarbouxCone α β, partialX₁X₂ (darbouxOperator f α β) x = f x) ∧
      (∀ x₁ ≥ 0, darbouxOperator f α β (x₁, α * x₁) = 0 ∧
        darbouxOperator f α β (x₁, β * x₁) = 0) :=
  ⟨contDiffOn_two_darbouxOperator hα hα1 hβ1 hf,
    fun _ hx ↦ partialX₁X₂_darbouxOperator hα hα1 hβ1 hf hx,
    fun x₁ _ ↦ ⟨darbouxOperator_boundary_alpha f (zero_lt_one.trans hβ1).ne' x₁,
      darbouxOperator_boundary_beta f (zero_lt_one.trans hβ1).ne' x₁⟩⟩

/-- Uniqueness of classical solutions to the linear second Darboux problem (5.6) (`λ = 0`) on
`darbouxCone α β`, derived from `darboux_integral_representation`. -/
theorem darboux_linear_unique {u₁ u₂ f : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hu₁_cont : ContinuousOn u₁ (darbouxCone α β))
    (hu₁_smooth : ContDiffOn ℝ 2 u₁ (openDarbouxCone α β))
    (hu₂_cont : ContinuousOn u₂ (darbouxCone α β))
    (hu₂_smooth : ContDiffOn ℝ 2 u₂ (openDarbouxCone α β))
    (hpde₁ : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u₁ x = f x)
    (hpde₂ : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u₂ x = f x)
    (hbc₁ : ∀ x₁ > 0, u₁ (x₁, α * x₁) = 0 ∧ u₁ (x₁, β * x₁) = 0)
    (hbc₂ : ∀ x₁ > 0, u₂ (x₁, α * x₁) = 0 ∧ u₂ (x₁, β * x₁) = 0) :
    ∀ x ∈ darbouxCone α β, u₁ x = u₂ x := by
  let v : ℝ × ℝ → ℝ := fun x ↦ u₁ x - u₂ x
  have hv_cont : ContinuousOn v (darbouxCone α β) := hu₁_cont.sub hu₂_cont
  have hv_smooth : ContDiffOn ℝ 2 v (openDarbouxCone α β) := hu₁_smooth.sub hu₂_smooth
  have hΩ : IsOpen (openDarbouxCone α β) := isOpen_openDarbouxCone α β
  have hv_pde : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ v x = (0 : ℝ) := by
    intro x hx
    have hev : partialX₂ v =ᶠ[𝓝 x] fun y ↦ partialX₂ u₁ y - partialX₂ u₂ y :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ partialX₂_sub
        ((hu₁_smooth.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
        ((hu₂_smooth.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
    rw [partialX₁X₂_apply, ← partialX₁_apply, partialX₁_congr_nhds hev, partialX₁_apply,
      ← partialX₁_apply, partialX₁_sub
        (((contDiffOn_partialX₂ hΩ hu₁_smooth).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
          one_ne_zero)
        (((contDiffOn_partialX₂ hΩ hu₂_smooth).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
          one_ne_zero),
      partialX₁_apply, partialX₁_apply, ← partialX₁X₂_apply, ← partialX₁X₂_apply,
      hpde₁ x hx, hpde₂ x hx, sub_self]
  have hv_bc : ∀ x₁ > 0, v (x₁, α * x₁) = 0 ∧ v (x₁, β * x₁) = 0 := fun x₁ hx₁ ↦ by
    simp [v, hbc₁ x₁ hx₁, hbc₂ x₁ hx₁]
  intro x hx
  have hs := darboux_integral_representation (F := fun _ ↦ (0 : ℝ)) hα hα1 hβ1
    hv_cont hv_smooth continuousOn_const hv_pde hv_bc hx
  rw [show (fun i : ℕ ↦ (-1 : ℝ) ^ i * darbouxRectTerm (fun _ ↦ (0 : ℝ)) α β x i) =
      fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [darbouxRectTerm_apply]] at hs
  exact sub_eq_zero.mp (hasSum_zero.unique hs).symm

end LinearDarbouxProblem

end Papers.arxiv_2204_09408

end
