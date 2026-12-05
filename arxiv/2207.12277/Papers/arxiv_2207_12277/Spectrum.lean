module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Abdul Halim, Mohammad El Smaily,
   "Asymptotic regimes of an integro-difference equation with discontinuous kernel",
   arXiv:2207.12277 (v1), https://arxiv.org/abs/2207.12277. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import Mathlib.MeasureTheory.Function.LpOrder
public import Papers.arxiv_2207_12277.Defs

import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Principal Eigenvalue and Spectral Radius Lower Bound (`arXiv:2207.12277v1`)

This module formalizes Theorem A (, Krein–Rutman theorem), Proposition 1, and the spectral
radius lower bound of
Omar Abdul Halim and Mohammad El Smaily, *Asymptotic regimes of an integro-difference equation with
discontinuous kernel* (`arXiv:2207.12277v1`, `paper-Final.tex`,
lines 102–136), together with the pointwise strictly positive bounded eigenfunction representation
of the principal eigenfunction on $\Omega = (-a, a)$.

## Main declarations

- **Nonnegative $L^2$ cone**:
  `Papers.arxiv_2207_12277.nonnegConeL2`, `nonnegConeL2_def`,
  `mem_nonnegConeL2_iff`, `isTotalCone_nonnegConeL2`.
- **Compactness, cone invariance, and spectral radius lower bound**:
  `Papers.arxiv_2207_12277.isCompactOperator_ideLinearOp`,
  `mapsTo_nonneg_ideLinearOp`, `lower_estimate_gelfandRadius_ideLinearOp`,
  `gelfandRadius_ideLinearOp_pos`.
- **Krein–Rutman recall, principal eigenpair, and bounded positive eigenfunction**:
  `Papers.arxiv_2207_12277.krein_rutman_theorem`,
  `Papers.arxiv_2207_12277.proposition_principal_eigen`,
  `exists_pos_bounded_eigenfunction_ideLinearOp`.

## Source correspondence

-  (`paper-Final.tex`, lines 102–112):
  `Papers.arxiv_2207_12277.krein_rutman_theorem`.
- ,
  (`paper-Final.tex`, lines 114–136):
  `Papers.arxiv_2207_12277.nonnegConeL2`,
  `Papers.arxiv_2207_12277.isTotalCone_nonnegConeL2`,
  `Papers.arxiv_2207_12277.isCompactOperator_ideLinearOp`,
  `Papers.arxiv_2207_12277.mapsTo_nonneg_ideLinearOp`,
  `Papers.arxiv_2207_12277.lower_estimate_gelfandRadius_ideLinearOp`,
  `Papers.arxiv_2207_12277.gelfandRadius_ideLinearOp_pos`,
  `Papers.arxiv_2207_12277.proposition_principal_eigen`,
  `Papers.arxiv_2207_12277.exists_pos_bounded_eigenfunction_ideLinearOp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_12277

open Filter MeasureTheory Set
open scoped Topology Papers.arxiv_2207_12277

section Cone

/-- The nonnegative cone $L^2((-a, a))^+$ of a.e. nonnegative functions in
`Lp ℝ 2 (omegaMeasure a)`. -/
def nonnegConeL2 (a : ℝ) : Set (Lp ℝ 2 (omegaMeasure a)) :=
  {u | 0 ≤ u}

/-- Definitional unfolding of `nonnegConeL2`. -/
theorem nonnegConeL2_def (a : ℝ) :
    nonnegConeL2 a = {u : Lp ℝ 2 (omegaMeasure a) | 0 ≤ u} := rfl

@[simp, grind =]
theorem mem_nonnegConeL2_iff {a : ℝ} {u : Lp ℝ 2 (omegaMeasure a)} :
    u ∈ nonnegConeL2 a ↔ 0 ≤ u := Iff.rfl

/-- The nonnegative cone `nonnegConeL2 a` is a total cone in `Lp ℝ 2 (omegaMeasure a)`. -/
theorem isTotalCone_nonnegConeL2 (a : ℝ) : IsTotalCone (nonnegConeL2 a) :=
  isTotalCone_nonneg_of_hasDenseConeSpan (Lp ℝ 2 (omegaMeasure a))

end Cone

section Helpers

private lemma integrable_kernel_mul_lp {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (u : Lp ℝ 2 (omegaMeasure a))
    {x : ℝ} (hx : x ∈ Set.Ioo (-a) a) :
    Integrable (fun y ↦ k x y * u y) (omegaMeasure a) := by
  have hu_int : Integrable (u : ℝ → ℝ) (omegaMeasure a) :=
    (Lp.memLp u).integrable one_le_two
  have hmeas : AEStronglyMeasurable (fun y ↦ k x y * u y) (omegaMeasure a) :=
    (hk.2.1 x hx).mul (Lp.aestronglyMeasurable u)
  refine Integrable.mono' (hu_int.norm.const_mul (max |δ| |Λ|)) hmeas ?_
  filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
  obtain ⟨hlo, hhi⟩ := hk.1 x hx y hy
  have hk_abs : |k x y| ≤ max |δ| |Λ| := abs_le.mpr
    ⟨by linarith [neg_abs_le δ, le_max_left |δ| |Λ|],
     by linarith [le_abs_self Λ, le_max_right |δ| |Λ|]⟩
  calc ‖k x y * u y‖ = |k x y| * ‖u y‖ := by rw [norm_mul, Real.norm_eq_abs]
    _ ≤ max |δ| |Λ| * ‖u y‖ := mul_le_mul_of_nonneg_right hk_abs (norm_nonneg _)

end Helpers

section OperatorProperties

/-- The linearized IDE operator `ideLinearOp a r₀ δ Λ k ha hk` is compact on
`Lp ℝ 2 (omegaMeasure a)`. -/
theorem isCompactOperator_ideLinearOp {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    IsCompactOperator (ideLinearOp a r₀ δ Λ k ha hk) := by
  rw [ideLinearOp_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM _

/-- When `0 ≤ δ` and `0 ≤ r₀`, `ideLinearOp a r₀ δ Λ k ha hk` maps the nonnegative cone
`nonnegConeL2 a` into itself. -/
theorem mapsTo_nonneg_ideLinearOp {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) (hr₀ : 0 ≤ r₀) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    Set.MapsTo (ideLinearOp a r₀ δ Λ k ha hk) (nonnegConeL2 a) (nonnegConeL2 a) := by
  intro u hu
  rw [mem_nonnegConeL2_iff] at hu ⊢
  rw [← Lp.coeFn_nonneg] at hu ⊢
  filter_upwards [coeFn_ideLinearOp a r₀ δ Λ k ha hk u, mem_Ioo_ae_omegaMeasure a]
    with x hx hxdom
  rw [hx]
  refine mul_nonneg hr₀ (integral_nonneg_of_ae ?_)
  filter_upwards [mem_Ioo_ae_omegaMeasure a, hu] with y hy huy
  exact mul_nonneg (hδ.trans (hk.1 x hxdom y hy).1.le) huy

/-- Spectral radius lower bound: `r₀ * δ * (2 * a) ≤ gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)`
whenever `0 < a`, `0 ≤ δ`, and `0 ≤ r₀`. -/
theorem lower_estimate_gelfandRadius_ideLinearOp {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) (hr₀ : 0 ≤ r₀) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    r₀ * δ * (2 * a) ≤ gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) := by
  set T : Lp ℝ 2 (omegaMeasure a) →L[ℝ] Lp ℝ 2 (omegaMeasure a) :=
    ideLinearOp a r₀ δ Λ k ha hk
  set c : ℝ := r₀ * δ * (2 * a)
  set v₁ : Lp ℝ 2 (omegaMeasure a) := Lp.const 2 (omegaMeasure a) (1 : ℝ)
  have hc_nonneg : 0 ≤ c := mul_nonneg (mul_nonneg hr₀ hδ) (by linarith)
  have hv₁_nonneg : 0 ≤ v₁ := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_const 2 (omegaMeasure a) (1 : ℝ)] with x hx
    rw [hx, Function.const_apply]
    exact zero_le_one
  have hT_mono : Monotone T := fun u v huv ↦ by
    rw [← sub_nonneg, ← map_sub]
    exact mem_nonnegConeL2_iff.mp
      (mapsTo_nonneg_ideLinearOp ha hδ hr₀ hk (mem_nonnegConeL2_iff.mpr (sub_nonneg.mpr huv)))
  have hbase : c • v₁ ≤ T v₁ := by
    have hsmul : c • v₁ = Lp.const 2 (omegaMeasure a) c := by
      simpa using ((Lp.constₗ 2 (omegaMeasure a) ℝ).map_smul c (1 : ℝ)).symm
    rw [hsmul, ← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_const 2 (omegaMeasure a) c, coeFn_ideLinearOp a r₀ δ Λ k ha hk v₁,
      mem_Ioo_ae_omegaMeasure a] with x hxc hxT hxdom
    rw [hxc, Function.const_apply, hxT]
    have hint_le : δ * (2 * a) ≤ ∫ y, k x y * v₁ y ∂(omegaMeasure a) := by
      have hconst : ∫ _ : ℝ, δ ∂(omegaMeasure a) = δ * (2 * a) := by
        rw [integral_const, smul_eq_mul, omegaMeasure_real_univ ha.le, mul_comm]
      rw [← hconst]
      refine integral_mono_ae (integrable_const δ) (integrable_kernel_mul_lp hk v₁ hxdom) ?_
      filter_upwards [mem_Ioo_ae_omegaMeasure a, Lp.coeFn_const 2 (omegaMeasure a) (1 : ℝ)]
        with y hydom hy1
      rw [hy1, Function.const_apply, mul_one]
      exact (hk.1 x hxdom y hydom).1.le
    calc c = r₀ * (δ * (2 * a)) := by dsimp [c]; ring
      _ ≤ r₀ * ∫ y, k x y * v₁ y ∂(omegaMeasure a) := mul_le_mul_of_nonneg_left hint_le hr₀
  have hpow_le : ∀ n : ℕ, c ^ n • v₁ ≤ (T ^ n) v₁ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : T (c ^ n • v₁) ≤ T ((T ^ n) v₁) := hT_mono ih
      rw [map_smul, show T ((T ^ n) v₁) = (T ^ (n + 1)) v₁ by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]] at h1
      have h2 : c ^ n • (c • v₁) ≤ c ^ n • T v₁ :=
        smul_le_smul_of_nonneg_left hbase (pow_nonneg hc_nonneg n)
      calc c ^ (n + 1) • v₁ = c ^ n • (c • v₁) := by rw [pow_succ, mul_smul]
        _ ≤ (T ^ (n + 1)) v₁ := h2.trans h1
  have hv₁_norm_pos : 0 < ‖v₁‖ := by
    rw [Lp.norm_const' 2 (omegaMeasure a) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top,
      omegaMeasure_real_univ ha.le]
    have ha2 : 0 < 2 * a := by linarith
    exact mul_pos (by simp) (Real.rpow_pos_of_pos ha2 _)
  have hpow_norm : ∀ n : ℕ, c ^ n ≤ ‖T ^ n‖ := fun n ↦ by
    have hcn_nonneg : 0 ≤ c ^ n • v₁ := smul_nonneg (pow_nonneg hc_nonneg n) hv₁_nonneg
    have hsolid : ‖c ^ n • v₁‖ ≤ ‖(T ^ n) v₁‖ := HasSolidNorm.solid <| by
      rw [abs_of_nonneg hcn_nonneg, abs_of_nonneg (hcn_nonneg.trans (hpow_le n))]
      exact hpow_le n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc_nonneg n)] at hsolid
    exact le_of_mul_le_mul_right (hsolid.trans ((T ^ n).le_opNorm v₁)) hv₁_norm_pos
  refine ge_of_tendsto (tendsto_gelfandRadius T) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hrpow := Real.rpow_le_rpow (pow_nonneg hc_nonneg n) (hpow_norm n)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  rwa [Real.pow_rpow_inv_natCast hc_nonneg hn] at hrpow

/-- Strict positivity of the spectral radius `gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)`
when `0 < a`, `0 < δ`, and `0 < r₀`. -/
theorem gelfandRadius_ideLinearOp_pos {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    0 < gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) :=
  (by positivity : 0 < r₀ * δ * (2 * a)).trans_le
    (lower_estimate_gelfandRadius_ideLinearOp ha hδ.le hr₀.le hk)

end OperatorProperties

section PrincipalEigen

/-- Krein–Rutman theorem (Theorem A, , Deimling Theorem 19.2): a compact positive
linear operator `T` on a real Banach space `E` leaving invariant a total cone `K` (`IsTotalCone K`)
with positive spectral radius `0 < gelfandRadius T` admits a nonzero eigenvector `u ∈ K` for the
principal eigenvalue `gelfandRadius T`. -/
theorem krein_rutman_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsTotalCone K) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hpos : Set.MapsTo T K K) (hr : 0 < gelfandRadius T) :
    ∃ u ∈ K, u ≠ 0 ∧ T u = gelfandRadius T • u :=
  ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius hK hT hpos hr

/-- Principal eigenpair of the linearized operator: whenever `0 < a`, `0 < δ`, `0 < r₀`, and
`IsPiecewiseContinuousKernel a δ Λ k`, `ideLinearOp a r₀ δ Λ k ha hk` on
`Lp ℝ 2 (omegaMeasure a)` is compact, maps `nonnegConeL2 a` into itself, satisfies
`r₀ * δ * (2 * a) ≤ gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)` (so `0 < gelfandRadius ...`),
and admits a nonzero eigenfunction `φ₀ ∈ nonnegConeL2 a` with eigenvalue
`gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)`. -/
theorem proposition_principal_eigen {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    IsCompactOperator (ideLinearOp a r₀ δ Λ k ha hk) ∧
      Set.MapsTo (ideLinearOp a r₀ δ Λ k ha hk) (nonnegConeL2 a) (nonnegConeL2 a) ∧
      r₀ * δ * (2 * a) ≤ gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ∧
      0 < gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ∧
      ∃ φ₀ ∈ nonnegConeL2 a, φ₀ ≠ 0 ∧
        ideLinearOp a r₀ δ Λ k ha hk φ₀ =
          gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) • φ₀ := by
  have hcpt := isCompactOperator_ideLinearOp (r₀ := r₀) ha hk
  have hmaps := mapsTo_nonneg_ideLinearOp ha hδ.le hr₀.le hk
  have hlow := lower_estimate_gelfandRadius_ideLinearOp ha hδ.le hr₀.le hk
  have hpos := gelfandRadius_ideLinearOp_pos ha hδ hr₀ hk
  have hkr := krein_rutman_theorem (isTotalCone_nonnegConeL2 a) hcpt hmaps hpos
  exact ⟨hcpt, hmaps, hlow, hpos, hkr⟩

/-- Under `0 < a`, `0 < δ`, `0 < r₀`, and `IsPiecewiseContinuousKernel a δ Λ k`, there exists a
strictly positive uniformly bounded `L²(omegaMeasure a)` representative `φ : ℝ → ℝ`
(`0 < c ≤ φ x ≤ κ` on `Set.Ioo (-a) a`) satisfying the eigenvalue equation
`gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) * φ x = r₀ * ∫ y, k x y * φ y ∂(omegaMeasure a)`
at every `x ∈ Set.Ioo (-a) a`. -/
theorem exists_pos_bounded_eigenfunction_ideLinearOp {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hr₀ : 0 < r₀) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    ∃ (φ : ℝ → ℝ) (c κ : ℝ), 0 < c ∧ c ≤ κ ∧ MemLp φ 2 (omegaMeasure a) ∧
      (∀ x ∈ Set.Ioo (-a) a, c ≤ φ x ∧ φ x ≤ κ) ∧
      (∀ x ∈ Set.Ioo (-a) a,
        gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) * φ x =
          r₀ * ∫ y, k x y * φ y ∂(omegaMeasure a)) := by
  set T₀ : Lp ℝ 2 (omegaMeasure a) →L[ℝ] Lp ℝ 2 (omegaMeasure a) :=
    ideLinearOp a r₀ δ Λ k ha hk
  set lam : ℝ := gelfandRadius T₀
  obtain ⟨_, _, _, hlam_pos, φ₀, hφ₀_mem, hφ₀_ne, hTφ₀⟩ :=
    proposition_principal_eigen ha hδ hr₀ hk
  change T₀ φ₀ = lam • φ₀ at hTφ₀
  have hφ₀_nonneg : 0 ≤ᵐ[omegaMeasure a] (φ₀ : ℝ → ℝ) :=
    (Lp.coeFn_nonneg φ₀).mpr (mem_nonnegConeL2_iff.mp hφ₀_mem)
  have hφ₀_int : Integrable (φ₀ : ℝ → ℝ) (omegaMeasure a) :=
    (Lp.memLp φ₀).integrable one_le_two
  have hint_pos : 0 < ∫ y, φ₀ y ∂(omegaMeasure a) := by
    have hint_nonneg : 0 ≤ ∫ y, φ₀ y ∂(omegaMeasure a) := integral_nonneg_of_ae hφ₀_nonneg
    refine hint_nonneg.lt_of_ne' fun h0 ↦ hφ₀_ne ?_
    have hae0 : (φ₀ : ℝ → ℝ) =ᵐ[omegaMeasure a] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hφ₀_nonneg hφ₀_int).mp h0
    exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 (omegaMeasure a)).symm)
  let φ : ℝ → ℝ := fun x ↦ (r₀ / lam) * ∫ y, k x y * φ₀ y ∂(omegaMeasure a)
  have hφ_ae : φ =ᵐ[omegaMeasure a] (φ₀ : ℝ → ℝ) := by
    have hcoe := coeFn_ideLinearOp a r₀ δ Λ k ha hk φ₀
    rw [hTφ₀] at hcoe
    filter_upwards [hcoe, Lp.coeFn_smul lam φ₀] with x hx1 hx2
    have hmul : lam * φ₀ x = r₀ * ∫ y, k x y * φ₀ y ∂(omegaMeasure a) := by
      simpa [Pi.smul_apply, smul_eq_mul] using hx2.symm.trans hx1
    dsimp only [φ]
    rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_left₀ _ hlam_pos.ne']
  have hφ_memLp : MemLp φ 2 (omegaMeasure a) :=
    (memLp_congr_ae hφ_ae).mpr (Lp.memLp φ₀)
  have hδ_le_Λ : δ ≤ Λ := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
    obtain ⟨h1, h2⟩ := hk.1 0 h0 0 h0
    exact h1.le.trans h2
  let c : ℝ := (r₀ * δ / lam) * ∫ y, φ₀ y ∂(omegaMeasure a)
  let κ : ℝ := (r₀ * Λ / lam) * ∫ y, φ₀ y ∂(omegaMeasure a)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le_κ : c ≤ κ := by
    dsimp [c, κ]
    have hfac : 0 ≤ (r₀ / lam) * ∫ y, φ₀ y ∂(omegaMeasure a) := by positivity
    calc (r₀ * δ / lam) * ∫ y, φ₀ y ∂(omegaMeasure a)
        = δ * ((r₀ / lam) * ∫ y, φ₀ y ∂(omegaMeasure a)) := by ring
      _ ≤ Λ * ((r₀ / lam) * ∫ y, φ₀ y ∂(omegaMeasure a)) :=
          mul_le_mul_of_nonneg_right hδ_le_Λ hfac
      _ = (r₀ * Λ / lam) * ∫ y, φ₀ y ∂(omegaMeasure a) := by ring
  refine ⟨φ, c, κ, hc_pos, hc_le_κ, hφ_memLp, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · have hmul_nonneg : 0 ≤ r₀ / lam := by positivity
    have hlow_int : δ * ∫ y, φ₀ y ∂(omegaMeasure a) ≤
        ∫ y, k x y * φ₀ y ∂(omegaMeasure a) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hφ₀_int.const_mul δ) (integrable_kernel_mul_lp hk φ₀ hx) ?_
      filter_upwards [mem_Ioo_ae_omegaMeasure a, hφ₀_nonneg] with y hy hy0
      exact mul_le_mul_of_nonneg_right (hk.1 x hx y hy).1.le hy0
    have hup_int : ∫ y, k x y * φ₀ y ∂(omegaMeasure a) ≤
        Λ * ∫ y, φ₀ y ∂(omegaMeasure a) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (integrable_kernel_mul_lp hk φ₀ hx) (hφ₀_int.const_mul Λ) ?_
      filter_upwards [mem_Ioo_ae_omegaMeasure a, hφ₀_nonneg] with y hy hy0
      exact mul_le_mul_of_nonneg_right (hk.1 x hx y hy).2 hy0
    constructor
    · calc c = (r₀ / lam) * (δ * ∫ y, φ₀ y ∂(omegaMeasure a)) := by dsimp [c]; ring
        _ ≤ (r₀ / lam) * ∫ y, k x y * φ₀ y ∂(omegaMeasure a) :=
            mul_le_mul_of_nonneg_left hlow_int hmul_nonneg
    · calc φ x = (r₀ / lam) * ∫ y, k x y * φ₀ y ∂(omegaMeasure a) := rfl
        _ ≤ (r₀ / lam) * (Λ * ∫ y, φ₀ y ∂(omegaMeasure a)) :=
            mul_le_mul_of_nonneg_left hup_int hmul_nonneg
        _ = κ := by dsimp [κ]; ring
  · have hcongr : ∫ y, k x y * φ₀ y ∂(omegaMeasure a) =
        ∫ y, k x y * φ y ∂(omegaMeasure a) :=
      integral_congr_ae (hφ_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
    dsimp only [φ]
    rw [← hcongr, ← mul_assoc, mul_div_cancel₀ _ hlam_pos.ne']

end PrincipalEigen

end Papers.arxiv_2207_12277
