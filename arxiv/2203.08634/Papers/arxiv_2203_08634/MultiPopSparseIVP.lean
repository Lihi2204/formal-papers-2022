module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08634.GeneralNetworks

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Local IVP Well-Posedness, Forward Invariance, and Reduced DAE Solutions for Multi-Population and
Sparse QIF Mean-Field Systems

Formalizes local initial-value existence and uniqueness, multiplicative `ε ≠ 0` ODE equivalences,
`{r > 0, s ≥ 0}` forward invariance, implicit-function local solvability of the reduced
critical-manifold DAE, fast-time rescaling to `IsReducedGeneralQIFSol` (locally on `Set.Ioo` and
globally on `Set.univ` critical-manifold steady states), and non-equilibrium solution witnesses for
Sections 4.2 and 5 of Avitabile, Desroches, and Ermentrout (`arXiv:2203.08634v1`).
-/

namespace Papers.arxiv_2203_08634
open Real Filter Set
open scoped Topology
public section
noncomputable section

/-! ### Shared Autonomous IVP, Scalar Invariance, and Harmonic Oscillator Helpers -/

private lemma existsUnique_shiftedAutonomousODE_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} (hF : ContDiff ℝ 1 F) (τ₀ : ℝ) (x₀ : E) :
    ∃ δ > 0, ∃ x : ℝ → E, x τ₀ = x₀ ∧
      (∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), HasDerivAt x (F (x τ)) τ) ∧
      ∀ x' : ℝ → E, x' τ₀ = x₀ →
        (∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), HasDerivAt x' (F (x' τ)) τ) →
        Set.EqOn x' x (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  obtain ⟨x, hx0, δ, hδ, hx_sol⟩ :=
    (hF.contDiffAt (x := x₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τ₀
  refine ⟨δ, hδ, x, hx0, hx_sol, fun x' hx'0 hsol' ↦ ?_⟩
  exact isPreconnected_Ioo.ode_eqOn_of_contDiffAt (V := fun p : ℝ × E ↦ F p.2)
    (fun _ _ ↦ (hF.comp contDiff_snd).contDiffAt)
    ⟨sub_lt_self τ₀ hδ, lt_add_of_pos_right τ₀ hδ⟩ (hx'0.trans hx0.symm)
    (fun τ hτ ↦ (hsol' τ hτ).hasDerivWithinAt) (fun τ hτ ↦ (hx_sol τ hτ).hasDerivWithinAt)

private lemma scalar_s_nonneg_of_r_nonneg {τ_s ε τ₀ τ₁ T : ℝ} {r s : ℝ → ℝ}
    (hτ : 0 < τ_s) (hε : 0 < ε) (hs₀ : 0 ≤ s τ₀)
    (hds : ∀ τ ∈ Set.Ico τ₀ τ₁, HasDerivAt s (((-s τ + r τ) / τ_s) / ε) τ)
    (hT : T ∈ Set.Ico τ₀ τ₁) (hr_nonneg : ∀ u ∈ Set.Ico τ₀ T, 0 ≤ r u) : 0 ≤ s T := by
  rcases eq_or_lt_of_le hT.1 with rfl | hlt; · exact hs₀
  have hτε : 0 < τ_s * ε := mul_pos hτ hε
  let φ : ℝ → ℝ := fun u ↦ s u * Real.exp (u / (τ_s * ε))
  have hdφ : ∀ u ∈ Set.Icc τ₀ T,
      HasDerivAt φ ((r u / (τ_s * ε)) * Real.exp (u / (τ_s * ε))) u := fun u hu ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / (τ_s * ε)))
        (Real.exp (u / (τ_s * ε)) * (1 / (τ_s * ε))) u := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (u / (τ_s * ε))).comp u ((hasDerivAt_id u).div_const (τ_s * ε))
    convert (hds u ⟨hu.1, hu.2.trans_lt hT.2⟩).mul hexp using 1
    field_simp [hτ.ne', hε.ne']; ring
  have hmono : MonotoneOn φ (Set.Icc τ₀ T) := monotoneOn_of_deriv_nonneg (convex_Icc τ₀ T)
    (fun u hu ↦ (hdφ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hdφ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hdφ u (Ioo_subset_Icc_self hu)).deriv]
      have hru : 0 ≤ r u := hr_nonneg u ⟨hu.1.le, hu.2⟩; positivity
  exact nonneg_of_mul_nonneg_left ((show 0 ≤ φ τ₀ by dsimp only [φ]; positivity).trans
    (hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le)) (Real.exp_pos (T / (τ_s * ε)))

private lemma scalar_r_pos_of_coupled {a b ε τ₀ τ₁ : ℝ} {r v s : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε) (hr₀ : 0 < r τ₀)
    (hdr : ∀ τ ∈ Set.Ico τ₀ τ₁, HasDerivAt r ((a + 2 * r τ * v τ + b * s τ) / ε) τ)
    (hs_of_r : ∀ T ∈ Set.Ico τ₀ τ₁, (∀ u ∈ Set.Ico τ₀ T, 0 ≤ r u) → 0 ≤ s T) :
    ∀ τ ∈ Set.Ico τ₀ τ₁, 0 < r τ := by
  by_contra hnot; push Not at hnot; obtain ⟨τ, hτ, hrτ⟩ := hnot
  let E : Set ℝ := {u ∈ Set.Icc τ₀ τ | r u ≤ 0}
  have hE_bdd : BddBelow E := ⟨τ₀, fun _ hx ↦ hx.1.1⟩
  have hcont_r : ContinuousOn r (Set.Icc τ₀ τ) :=
    fun u hu ↦ (hdr u ⟨hu.1, hu.2.trans_lt hτ.2⟩).continuousAt.continuousWithinAt
  let tstar : ℝ := sInf E
  have htstar_mem : tstar ∈ E := (hcont_r.preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic).csInf_mem ⟨τ, ⟨hτ.1, le_rfl⟩, hrτ⟩ hE_bdd
  have htstar_ico : tstar ∈ Set.Ico τ₀ τ₁ := ⟨htstar_mem.1.1, htstar_mem.1.2.trans_lt hτ.2⟩
  have hτ₀_lt : τ₀ < tstar :=
    lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by linarith [h ▸ htstar_mem.2]
  have hr_before : ∀ u ∈ Set.Ico τ₀ tstar, 0 < r u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact (not_le_of_gt hu.2) (csInf_le hE_bdd ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, hle⟩)
  have hs_tstar : 0 ≤ s tstar := hs_of_r tstar htstar_ico fun u hu ↦ (hr_before u hu).le
  have hr_eq : r tstar = 0 := le_antisymm htstar_mem.2 (ge_of_tendsto
    ((hdr tstar htstar_ico).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ₀_lt) fun u hu ↦ (hr_before u ⟨hu.1.le, hu.2⟩).le))
  have hdr_star := hdr tstar htstar_ico; rw [hr_eq, mul_zero, zero_mul, add_zero] at hdr_star
  have hd_pos : 0 < (a + b * s tstar) / ε := by positivity
  have hd_le : (a + b * s tstar) / ε ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdr_star).mono_left
      (nhdsLT_le_nhdsNE (a := tstar))) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ₀_lt] with u hu
    rw [slope_def_field, hr_eq, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (hr_before u ⟨hu.1.le, hu.2⟩).le (sub_nonpos.mpr hu.2.le)
  linarith

private lemma exists_ne_of_hasDerivAt_ne_zero_Ioo {f : ℝ → ℝ} {δ d : ℝ} (hδ : 0 < δ)
    (hd : HasDerivAt f d 0) (hd0 : d ≠ 0) : ∃ τ ∈ Set.Ioo (-δ) δ, f τ ≠ f 0 := by
  by_contra hconst; push Not at hconst
  exact hd0 (hd.unique ((hasDerivAt_const 0 (f 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) hconst)))

private lemma hasDerivAt_div_iff_exists_mul {f : ℝ → ℝ} {rhs ε τ : ℝ} (hε : ε ≠ 0) :
    HasDerivAt f (rhs / ε) τ ↔ ∃ f' : ℝ, HasDerivAt f f' τ ∧ ε * f' = rhs := by
  refine ⟨fun h ↦ ⟨rhs / ε, h, mul_div_cancel₀ rhs hε⟩, ?_⟩
  rintro ⟨f', hf', hmul⟩
  have hf'_eq : f' = rhs / ε := (eq_div_iff_mul_eq hε).mpr (by simpa [mul_comm] using hmul)
  rwa [hf'_eq] at hf'

/-! ### 1. `p`-Population Coupled Mean-Field System (`IsMultiPopMeanFieldSol`) -/

private abbrev MultiPopState (p : ℕ) := ((Fin p → ℝ) × (Fin p → ℝ) × (Fin p → ℝ)) × (ℝ × ℝ)

private abbrev multiPopVecField {p : ℕ} (k : Fin p) (Δ tildeGamma τ_s ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) (x : MultiPopState p) : MultiPopState p :=
  ((fun i ↦ (Δ i / Real.pi + 2 * x.1.1 i * x.1.2.1 i + tildeGamma i * x.1.2.2 i) * ε⁻¹,
    fun i ↦ ((x.1.2.1 i) ^ 2 - Real.pi ^ 2 * (x.1.1 i) ^ 2 +
      ∑ j : Fin p, tildeJ i j * x.1.2.2 j + (if i = k then x.2.1 else ηBar i)) * ε⁻¹,
    fun i ↦ ((-x.1.2.2 i + x.1.1 i) / τ_s i) * ε⁻¹), (x.2.2, -(x.2.1 - ηBar k)))

private lemma contDiff_multiPopVecField {p : ℕ} (k : Fin p) (Δ tildeGamma τ_s ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    ContDiff ℝ 1 (multiPopVecField k Δ tildeGamma τ_s ηBar tildeJ ε) := by
  have hr : ∀ i, ContDiff ℝ 1 (fun x : MultiPopState p ↦ x.1.1 i) :=
    contDiff_pi.mp (contDiff_fst.comp contDiff_fst)
  have hv : ∀ i, ContDiff ℝ 1 (fun x : MultiPopState p ↦ x.1.2.1 i) :=
    contDiff_pi.mp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hs : ∀ i, ContDiff ℝ 1 (fun x : MultiPopState p ↦ x.1.2.2 i) :=
    contDiff_pi.mp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hK : ContDiff ℝ 1 (fun x : MultiPopState p ↦ x.2.1) := contDiff_fst.comp contDiff_snd
  have hQ : ContDiff ℝ 1 (fun x : MultiPopState p ↦ x.2.2) := contDiff_snd.comp contDiff_snd
  refine ((contDiff_pi.mpr fun i ↦ ((contDiff_const.add ((contDiff_const.mul (hr i)).mul
    (hv i))).add (contDiff_const.mul (hs i))).mul contDiff_const).prodMk
    ((contDiff_pi.mpr fun i ↦ ?_).prodMk (contDiff_pi.mpr fun i ↦
      (((hs i).neg.add (hr i)).div_const (τ_s i)).mul contDiff_const))).prodMk
    (hQ.prodMk (hK.sub contDiff_const).neg)
  have hfor : ContDiff ℝ 1 (fun x : MultiPopState p ↦ if i = k then x.2.1 else ηBar i) := by
    split_ifs; exacts [hK, contDiff_const]
  exact (((((hv i).pow 2).sub (contDiff_const.mul ((hr i).pow 2))).add
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (hs j))).add hfor).mul contDiff_const

private lemma hasDerivAt_multiPopState_iff {p : ℕ}
    {γ : ℝ → MultiPopState p} {y : MultiPopState p} {u : ℝ} :
    HasDerivAt γ y u ↔
      (∀ i : Fin p, HasDerivAt (fun t ↦ (γ t).1.1 i) (y.1.1 i) u ∧
        HasDerivAt (fun t ↦ (γ t).1.2.1 i) (y.1.2.1 i) u ∧
        HasDerivAt (fun t ↦ (γ t).1.2.2 i) (y.1.2.2 i) u) ∧
      HasDerivAt (fun t ↦ (γ t).2.1) y.2.1 u ∧ HasDerivAt (fun t ↦ (γ t).2.2) y.2.2 u := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hdK, hdQ⟩ ↦ ((hasDerivAt_pi.mpr fun i ↦ (hi i).1).prodMk
    ((hasDerivAt_pi.mpr fun i ↦ (hi i).2.1).prodMk
      (hasDerivAt_pi.mpr fun i ↦ (hi i).2.2))).prodMk (hdK.prodMk hdQ)⟩
  have h1 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt u h
  have h2 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt u h
  have h12 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt u h1
  exact ⟨fun i ↦ ⟨hasDerivAt_pi.mp
      ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt u h1) i,
    hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt u h12) i,
    hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt u h12) i⟩,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h2,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h2⟩

/-- Local initial-value existence and uniqueness on `Set.Ioo (τ₀ - δ) (τ₀ + δ)` for the
`p`-population coupled QIF mean-field slow-fast system (`IsMultiPopMeanFieldSol`,
`eq:meanFieldExtppop`). -/
theorem existsUnique_isMultiPopMeanFieldSol_local {p : ℕ} (k : Fin p)
    (Δ tildeGamma τ_s ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (hε : ε ≠ 0) (τ₀ : ℝ) (r₀ v₀ s₀ : Fin p → ℝ) (K₀ Q₀ : ℝ) :
    ∃ δ > 0, ∃ r v s : Fin p → ℝ → ℝ, ∃ K Q : ℝ → ℝ,
      (∀ i, r i τ₀ = r₀ i) ∧ (∀ i, v i τ₀ = v₀ i) ∧ (∀ i, s i τ₀ = s₀ i) ∧
      K τ₀ = K₀ ∧ Q τ₀ = Q₀ ∧
      IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q
        (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      ∀ (r' v' s' : Fin p → ℝ → ℝ) (K' Q' : ℝ → ℝ),
        (∀ i, r' i τ₀ = r₀ i) → (∀ i, v' i τ₀ = v₀ i) → (∀ i, s' i τ₀ = s₀ i) →
        K' τ₀ = K₀ → Q' τ₀ = Q₀ →
        IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r' v' s' K' Q'
          (Set.Ioo (τ₀ - δ) (τ₀ + δ)) →
        (∀ i, Set.EqOn (r' i) (r i) (Set.Ioo (τ₀ - δ) (τ₀ + δ))) ∧
        (∀ i, Set.EqOn (v' i) (v i) (Set.Ioo (τ₀ - δ) (τ₀ + δ))) ∧
        (∀ i, Set.EqOn (s' i) (s i) (Set.Ioo (τ₀ - δ) (τ₀ + δ))) ∧
        Set.EqOn K' K (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  obtain ⟨δ, hδ, x, hx0, hx_sol, huniq⟩ := existsUnique_shiftedAutonomousODE_local
    (contDiff_multiPopVecField k Δ tildeGamma τ_s ηBar tildeJ ε) τ₀ ((r₀, v₀, s₀), (K₀, Q₀))
  refine ⟨δ, hδ, fun i τ ↦ (x τ).1.1 i, fun i τ ↦ (x τ).1.2.1 i, fun i τ ↦ (x τ).1.2.2 i,
    fun τ ↦ (x τ).2.1, fun τ ↦ (x τ).2.2, fun i ↦ by simp [hx0], fun i ↦ by simp [hx0],
    fun i ↦ by simp [hx0], by simp [hx0], by simp [hx0], ?_, ?_⟩
  · rw [isMultiPopMeanFieldSol_iff]; intro τ hτ
    obtain ⟨hi, hdK, hdQ⟩ := hasDerivAt_multiPopState_iff.mp (hx_sol τ hτ)
    exact ⟨fun i ↦ ⟨by convert (hi i).1 using 1; field_simp [hε],
      by convert (hi i).2.1 using 1; field_simp [hε],
      by convert (hi i).2.2 using 1; field_simp [hε]⟩, hdK, hdQ⟩
  · intro r' v' s' K' Q' hr'0 hv'0 hs'0 hK'0 hQ'0 hsol'
    rw [isMultiPopMeanFieldSol_iff] at hsol'
    let x' : ℝ → MultiPopState p := fun τ ↦
      ((fun i ↦ r' i τ, fun i ↦ v' i τ, fun i ↦ s' i τ), (K' τ, Q' τ))
    have heq := huniq x' (by ext i <;> simp [x', hr'0, hv'0, hs'0, hK'0, hQ'0]) fun τ hτ ↦ by
      obtain ⟨hi', hdK', hdQ'⟩ := hsol' τ hτ
      exact hasDerivAt_multiPopState_iff.mpr ⟨fun i ↦
        ⟨by simpa [x', div_eq_mul_inv] using (hi' i).1,
         by simpa [x', div_eq_mul_inv] using (hi' i).2.1,
         by simpa [x', div_eq_mul_inv] using (hi' i).2.2⟩, hdK', hdQ'⟩
    have hval : ∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ),
        (∀ i, r' i τ = (x τ).1.1 i) ∧ (∀ i, v' i τ = (x τ).1.2.1 i) ∧
        (∀ i, s' i τ = (x τ).1.2.2 i) ∧ K' τ = (x τ).2.1 ∧ Q' τ = (x τ).2.2 := fun τ hτ ↦ by
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := by simpa [x', Prod.ext_iff] using heq hτ
      exact ⟨fun i ↦ congrFun h1 i, fun i ↦ congrFun h2 i, fun i ↦ congrFun h3 i, h4, h5⟩
    exact ⟨fun i _ hτ ↦ (hval _ hτ).1 i, fun i _ hτ ↦ (hval _ hτ).2.1 i,
      fun i _ hτ ↦ (hval _ hτ).2.2.1 i, fun _ hτ ↦ (hval _ hτ).2.2.2.1,
      fun _ hτ ↦ (hval _ hτ).2.2.2.2⟩

/-- Forward invariance of `{∀ i, r_i > 0 ∧ s_i ≥ 0}` on `[τ₀, τ₁)` for `IsMultiPopMeanFieldSol`
when `0 < ε`, `∀ i, 0 < Δ i`, `∀ i, 0 ≤ tildeGamma i`, and `∀ i, 0 < τ_s i`. -/
theorem isMultiPopMeanFieldSol_forward_invariant_pos {p : ℕ} {k : Fin p}
    {Δ tildeGamma τ_s ηBar : Fin p → ℝ} {tildeJ : Matrix (Fin p) (Fin p) ℝ}
    {ε τ₀ τ₁ : ℝ} {r v s : Fin p → ℝ → ℝ} {K Q : ℝ → ℝ}
    (hε : 0 < ε) (hΔ : ∀ i, 0 < Δ i) (htg : ∀ i, 0 ≤ tildeGamma i) (hτ : ∀ i, 0 < τ_s i)
    (hr₀ : ∀ i, 0 < r i τ₀) (hs₀ : ∀ i, 0 ≤ s i τ₀)
    (hsol : IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q (Set.Ico τ₀ τ₁)) :
    ∀ τ ∈ Set.Ico τ₀ τ₁, ∀ i : Fin p, 0 < r i τ ∧ 0 ≤ s i τ := by
  rw [isMultiPopMeanFieldSol_iff] at hsol
  have hs_of_r : ∀ (i : Fin p) (T : ℝ), T ∈ Set.Ico τ₀ τ₁ →
      (∀ u ∈ Set.Ico τ₀ T, 0 ≤ r i u) → 0 ≤ s i T := fun i T hT hr_nn ↦
    scalar_s_nonneg_of_r_nonneg (hτ i) hε (hs₀ i) (fun τ hτ' ↦ ((hsol τ hτ').1 i).2.2) hT hr_nn
  have hr_pos : ∀ (i : Fin p) (τ : ℝ), τ ∈ Set.Ico τ₀ τ₁ → 0 < r i τ := fun i ↦
    scalar_r_pos_of_coupled (div_pos (hΔ i) Real.pi_pos) (htg i) hε (hr₀ i)
      (fun τ hτ' ↦ by simpa [add_assoc] using ((hsol τ hτ').1 i).1) (hs_of_r i)
  exact fun τ hτ i ↦ ⟨hr_pos i τ hτ,
    hs_of_r i τ hτ fun u hu ↦ (hr_pos i u ⟨hu.1, hu.2.trans hτ.2⟩).le⟩

/-- Multiplicative form (`ε * r'_i = ...`) of `IsMultiPopMeanFieldSol` (`eq:meanFieldExtppop`,
`ade_excitability.tex`, lines 956–964) for `ε ≠ 0`. -/
theorem isMultiPopMeanFieldSol_iff_mul {p : ℕ} (k : Fin p)
    (Δ tildeGamma τ_s ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (hε : ε ≠ 0) (r v s : Fin p → ℝ → ℝ) (K Q : ℝ → ℝ) (S : Set ℝ) :
    IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q S ↔
      ∀ τ ∈ S,
        (∀ i : Fin p,
          (∃ r' : ℝ, HasDerivAt (r i) r' τ ∧
            ε * r' = Δ i / Real.pi + 2 * r i τ * v i τ + tildeGamma i * s i τ) ∧
          (∃ v' : ℝ, HasDerivAt (v i) v' τ ∧
            ε * v' = (v i τ) ^ 2 - Real.pi ^ 2 * (r i τ) ^ 2 +
              ∑ j : Fin p, tildeJ i j * s j τ + (if i = k then K τ else ηBar i)) ∧
          (∃ s' : ℝ, HasDerivAt (s i) s' τ ∧
            ε * s' = (-s i τ + r i τ) / τ_s i)) ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar k)) τ := by
  simp only [isMultiPopMeanFieldSol_iff, hasDerivAt_div_iff_exists_mul hε]

/-- Combined local IVP existence, uniqueness, and forward invariance of `{∀ i, r_i > 0 ∧ s_i ≥ 0}`
on `[τ₀, τ₀ + δ)` for `IsMultiPopMeanFieldSol` (`eq:meanFieldExtppop`). -/
theorem existsUnique_isMultiPopMeanFieldSol_pos_local {p : ℕ} (k : Fin p)
    (Δ tildeGamma τ_s ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (hε : 0 < ε) (hΔ : ∀ i, 0 < Δ i) (htg : ∀ i, 0 ≤ tildeGamma i)
    (hτ : ∀ i, 0 < τ_s i) (τ₀ : ℝ) (r₀ v₀ s₀ : Fin p → ℝ)
    (hr₀ : ∀ i, 0 < r₀ i) (hs₀ : ∀ i, 0 ≤ s₀ i) (K₀ Q₀ : ℝ) :
    ∃ δ > 0, ∃ r v s : Fin p → ℝ → ℝ, ∃ K Q : ℝ → ℝ,
      (∀ i, r i τ₀ = r₀ i) ∧ (∀ i, v i τ₀ = v₀ i) ∧ (∀ i, s i τ₀ = s₀ i) ∧
      K τ₀ = K₀ ∧ Q τ₀ = Q₀ ∧
      IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q
        (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      (∀ τ ∈ Set.Ico τ₀ (τ₀ + δ), ∀ i : Fin p, 0 < r i τ ∧ 0 ≤ s i τ) ∧
      ∀ (r' v' s' : Fin p → ℝ → ℝ) (K' Q' : ℝ → ℝ),
        (∀ i, r' i τ₀ = r₀ i) → (∀ i, v' i τ₀ = v₀ i) → (∀ i, s' i τ₀ = s₀ i) →
        K' τ₀ = K₀ → Q' τ₀ = Q₀ →
        IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r' v' s' K' Q'
          (Set.Ioo (τ₀ - δ) (τ₀ + δ)) →
        (∀ i, Set.EqOn (r' i) (r i) (Set.Ioo (τ₀ - δ) (τ₀ + δ))) ∧
        (∀ i, Set.EqOn (v' i) (v i) (Set.Ioo (τ₀ - δ) (τ₀ + δ))) ∧
        (∀ i, Set.EqOn (s' i) (s i) (Set.Ioo (τ₀ - δ) (τ₀ + δ))) ∧
        Set.EqOn K' K (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  obtain ⟨δ, hδ, r, v, s, K, Q, hr_init, hv_init, hs_init, hK_init, hQ_init, hsol, huniq⟩ :=
    existsUnique_isMultiPopMeanFieldSol_local k Δ tildeGamma τ_s ηBar tildeJ ε hε.ne'
      τ₀ r₀ v₀ s₀ K₀ Q₀
  have hsol_ico : IsMultiPopMeanFieldSol k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q
      (Set.Ico τ₀ (τ₀ + δ)) :=
    (isMultiPopMeanFieldSol_iff k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q
      (Set.Ico τ₀ (τ₀ + δ))).mpr fun τ hτ' ↦
      (isMultiPopMeanFieldSol_iff k Δ tildeGamma τ_s ηBar tildeJ ε r v s K Q
        (Set.Ioo (τ₀ - δ) (τ₀ + δ))).mp hsol τ ⟨by linarith [hτ'.1], hτ'.2⟩
  exact ⟨δ, hδ, r, v, s, K, Q, hr_init, hv_init, hs_init, hK_init, hQ_init, hsol,
    isMultiPopMeanFieldSol_forward_invariant_pos hε hΔ htg hτ
      (fun i ↦ by rw [hr_init i]; exact hr₀ i) (fun i ↦ by rw [hs_init i]; exact hs₀ i)
      hsol_ico,
    huniq⟩

/-! ### 2. Local Implicit-Function Existence for the `p`-Population Reduced DAE -/

private lemma contDiffAt_multiPopConstraintMap {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) {K₀ : ℝ} {v₀ : Fin p → ℝ}
    (hv₀ : ∀ i : Fin p, 2 * v₀ i + tildeGamma i ≠ 0) :
    ContDiffAt ℝ 1 (fun (x : ℝ × (Fin p → ℝ)) (i : Fin p) ↦
      multiPopPsi k Δ tildeGamma ηBar tildeJ i x.2 + (if i = k then x.1 else 0)) (K₀, v₀) := by
  let U : Set (ℝ × (Fin p → ℝ)) := ⋂ i : Fin p, {x | 2 * x.2 i + tildeGamma i ≠ 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage
    ((continuous_const.mul ((continuous_apply i).comp continuous_snd)).add continuous_const)
  refine (contDiffOn_pi.mpr fun i ↦ ?_).contDiffAt (hU_open.mem_nhds (Set.mem_iInter.mpr hv₀))
  have hvj : ∀ j : Fin p, ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ x.2 j) U := fun j ↦
    ((contDiff_pi.mp (contDiff_snd : ContDiff ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ x.2))) j).contDiffOn
  have hden : ∀ j : Fin p,
      ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ 2 * x.2 j + tildeGamma j) U :=
    fun j ↦ (contDiffOn_const.mul (hvj j)).add contDiffOn_const
  have hden_ne : ∀ j : Fin p, ∀ x ∈ U, 2 * x.2 j + tildeGamma j ≠ 0 :=
    fun j x hx ↦ Set.mem_iInter.mp hx j
  have hsum : ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦
      ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * x.2 j + tildeGamma j))) U := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty =>
      simpa using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ × (Fin p → ℝ) ↦ (0 : ℝ)) U)
    | @insert j s hj ih =>
      simpa [Finset.sum_insert hj] using (contDiffOn_const.div (contDiffOn_const.mul (hden j))
        fun x hx ↦ mul_ne_zero Real.pi_ne_zero (hden_ne j x hx)).add ih
  have hfor : ContDiffOn ℝ 1 (fun x : ℝ × (Fin p → ℝ) ↦ if i = k then x.1 else 0) U := by
    split_ifs; exacts [contDiff_fst.contDiffOn, contDiffOn_const]
  exact (((((hvj i).pow 2).sub (contDiffOn_const.div ((hden i).pow 2)
    fun x hx ↦ pow_ne_zero 2 (hden_ne i x hx))).add contDiffOn_const).sub hsum).add hfor

private lemma hasFDerivAt_multiPopConstraintMap {p : ℕ} (k : Fin p) (Δ tildeGamma ηBar : Fin p → ℝ)
    (tildeJ : Matrix (Fin p) (Fin p) ℝ) {K₀ : ℝ} {v₀ : Fin p → ℝ}
    (hv₀ : ∀ i : Fin p, 2 * v₀ i + tildeGamma i ≠ 0) :
    HasFDerivAt (fun (x : ℝ × (Fin p → ℝ)) (i : Fin p) ↦
        multiPopPsi k Δ tildeGamma ηBar tildeJ i x.2 + (if i = k then x.1 else 0))
      (ContinuousLinearMap.pi fun i ↦
        (if i = k then ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ) else 0) +
        ∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ i j v₀ •
          ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))))
      (K₀, v₀) := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  let pK : (ℝ × (Fin p → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ)
  let pv : Fin p → (ℝ × (Fin p → ℝ)) →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))
  have hdiag : HasFDerivAt (fun x : ℝ × (Fin p → ℝ) ↦ generalMprPsi (Δ i) (tildeGamma i) 0 (x.2 i))
      (generalMprPsiDeriv (Δ i) (tildeGamma i) 0 (v₀ i) • pv i) (K₀, v₀) := by
    simpa [Function.comp_def, pv] using
      (hasDerivAt_generalMprPsi (Δ := Δ i) (tildeJ := 0) (hv₀ i)).comp_hasFDerivAt
        (K₀, v₀) (pv i).hasFDerivAt
  have hoff : HasFDerivAt
      (fun x : ℝ × (Fin p → ℝ) ↦
        ∑ j : Fin p, tildeJ i j * Δ j / (Real.pi * (2 * x.2 j + tildeGamma j)))
      (∑ j : Fin p,
        (-2 * tildeJ i j * Δ j / (Real.pi * (2 * v₀ j + tildeGamma j) ^ 2)) • pv j) (K₀, v₀) := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u + tildeGamma j) 2 (v₀ j) := by
      simpa using ((hasDerivAt_id (v₀ j)).const_mul 2).add_const (tildeGamma j)
    have hinv : HasDerivAt (fun u : ℝ ↦ (tildeJ i j * Δ j / Real.pi) * (2 * u + tildeGamma j)⁻¹)
        (-2 * tildeJ i j * Δ j / (Real.pi * (2 * v₀ j + tildeGamma j) ^ 2)) (v₀ j) := by
      convert (hlin.inv (hv₀ j)).const_mul (tildeJ i j * Δ j / Real.pi) using 1
      field_simp [Real.pi_ne_zero, hv₀ j]
    convert hinv.comp_hasFDerivAt (K₀, v₀) (pv j).hasFDerivAt using 1
    · ext x; simp [pv, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]
  have hfor : HasFDerivAt (fun x : ℝ × (Fin p → ℝ) ↦ if i = k then x.1 else 0)
      (if i = k then pK else 0) (K₀, v₀) := by
    split_ifs; exacts [pK.hasFDerivAt, hasFDerivAt_const _ _]
  convert ((hdiag.add_const (if i = k then (0 : ℝ) else ηBar i)).sub hoff).add hfor using 1
  · ext x; simp [multiPopPsi_apply, generalMprPsi_apply]
  · refine ContinuousLinearMap.ext fun y ↦ ?_
    simp only [add_apply, sub_apply, sum_apply, smul_apply, pv, pK, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      multiPopPsiPartial_apply, generalMprPsiDeriv_apply]
    have hite : (∑ j : Fin p,
        (if j = i then 2 * v₀ i + 4 * (Δ i) ^ 2 / (2 * v₀ i + tildeGamma i) ^ 3 else 0) *
          y.2 j) = (2 * v₀ i + 4 * (Δ i) ^ 2 / (2 * v₀ i + tildeGamma i) ^ 3) * y.2 i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    simp only [add_mul, Finset.sum_add_distrib, hite, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    ring_nf

/-- Local implicit-function existence of solutions to the `p`-population reduced critical-manifold
DAE (`IsMultiPopReducedDAESol`, `eq:RSmeanFieldExtppop`) near any point `(v₀, K₀) ∈ S_0` where
`det (∂_{v_j} Ψ_i(v₀)) ≠ 0`. -/
theorem exists_isMultiPopReducedDAESol_local {p : ℕ} (k : Fin p)
    (Δ tildeGamma ηBar : Fin p → ℝ) (tildeJ : Matrix (Fin p) (Fin p) ℝ)
    (τ₀ : ℝ) (v₀ : Fin p → ℝ) (K₀ Q₀ : ℝ)
    (hcrit : InMultiPopCriticalManifold k Δ tildeGamma ηBar tildeJ v₀ K₀)
    (hdet : IsUnit (Matrix.of fun i j : Fin p ↦
      multiPopPsiPartial Δ tildeGamma tildeJ i j v₀).det) :
    ∃ δ > 0, ∃ v : Fin p → ℝ → ℝ, ∃ K Q : ℝ → ℝ,
      (∀ i, v i τ₀ = v₀ i) ∧ K τ₀ = K₀ ∧ Q τ₀ = Q₀ ∧
      IsMultiPopReducedDAESol k Δ tildeGamma ηBar tildeJ v K Q
        (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  rw [inMultiPopCriticalManifold_iff] at hcrit
  let G : ℝ × (Fin p → ℝ) → (Fin p → ℝ) := fun x i ↦
    multiPopPsi k Δ tildeGamma ηBar tildeJ i x.2 + (if i = k then x.1 else 0)
  let G' : (ℝ × (Fin p → ℝ)) →L[ℝ] (Fin p → ℝ) := ContinuousLinearMap.pi fun i ↦
    (if i = k then ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ) else 0) +
    ∑ j : Fin p, multiPopPsiPartial Δ tildeGamma tildeJ i j v₀ •
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)))
  have hG_strict : HasStrictFDerivAt G G' (K₀, v₀) :=
    (contDiffAt_multiPopConstraintMap k Δ tildeGamma ηBar tildeJ hcrit.1).hasStrictFDerivAt
      (hasFDerivAt_multiPopConstraintMap k Δ tildeGamma ηBar tildeJ hcrit.1) one_ne_zero
  let J_mat : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j : Fin p ↦ multiPopPsiPartial Δ tildeGamma tildeJ i j v₀
  let e : (Fin p → ℝ) ≃L[ℝ] (Fin p → ℝ) :=
    (J_mat.toLinearEquiv (Pi.basisFun ℝ (Fin p)) hdet).toContinuousLinearEquiv
  have hG'_inr : G' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin p → ℝ) =
      (e : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) := by
    ext w i
    have he1 : (e : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) w =
        (J_mat.toLinearEquiv (Pi.basisFun ℝ (Fin p)) hdet) w := rfl
    rw [he1, congrFun (Matrix.toLinearEquiv_basisFun_apply J_mat hdet w) i]
    simp only [G', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.pi_apply, add_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, J_mat, Matrix.of_apply, Matrix.mulVec, dotProduct]
    split_ifs <;> simp
  have hG_inv : (G' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin p → ℝ)).IsInvertible := by
    rw [hG'_inr]; exact ContinuousLinearMap.isInvertible_equiv
  let φ : ℝ → (Fin p → ℝ) := hG_strict.implicitFunctionOfProdDomain hG_inv
  have hφ_K₀ : φ K₀ = v₀ :=
    ((hG_strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hG_inv).self_of_nhds).mp rfl
  have hφ_eq : ∀ᶠ K_val in 𝓝 K₀, G (K_val, φ K_val) = 0 := by
    filter_upwards [hG_strict.eventually_apply_implicitFunctionOfProdDomain hG_inv] with
      K_val hK_val
    rw [hK_val]; ext i; exact hcrit.2 i
  have hφ_ne : ∀ᶠ K_val in 𝓝 K₀, ∀ i : Fin p, 2 * φ K_val i + tildeGamma i ≠ 0 := by
    have hU_open : IsOpen {w : Fin p → ℝ | ∀ i : Fin p, 2 * w i + tildeGamma i ≠ 0} := by
      rw [show {w : Fin p → ℝ | ∀ i : Fin p, 2 * w i + tildeGamma i ≠ 0} =
          ⋂ i : Fin p, {w : Fin p → ℝ | 2 * w i + tildeGamma i ≠ 0} from by ext w; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_ne.preimage ((continuous_const.mul (continuous_apply i)).add continuous_const)
    exact (hG_strict.tendsto_implicitFunctionOfProdDomain hG_inv).eventually
      (hU_open.mem_nhds hcrit.1)
  let K : ℝ → ℝ := fun τ ↦ ηBar k + (K₀ - ηBar k) * Real.cos (τ - τ₀) + Q₀ * Real.sin (τ - τ₀)
  let Q : ℝ → ℝ := fun τ ↦ -(K₀ - ηBar k) * Real.sin (τ - τ₀) + Q₀ * Real.cos (τ - τ₀)
  have hK_τ₀ : K τ₀ = K₀ := by simp [K]
  have hosc : ∀ τ : ℝ, HasDerivAt K (Q τ) τ ∧ HasDerivAt Q (-(K τ - ηBar k)) τ := fun τ ↦ by
    have hs : HasDerivAt (fun u : ℝ ↦ u - τ₀) 1 τ := (hasDerivAt_id τ).sub_const τ₀
    have hc := ((Real.hasDerivAt_cos (τ - τ₀)).comp τ hs).const_mul (K₀ - ηBar k)
    have hsn := ((Real.hasDerivAt_sin (τ - τ₀)).comp τ hs).const_mul Q₀
    have hsn' := ((Real.hasDerivAt_sin (τ - τ₀)).comp τ hs).const_mul (-(K₀ - ηBar k))
    have hc' := ((Real.hasDerivAt_cos (τ - τ₀)).comp τ hs).const_mul Q₀
    refine ⟨(((hasDerivAt_const τ (ηBar k)).add hc).add hsn).congr_deriv (by ring),
      (hsn'.add hc').congr_deriv (by ring)⟩
  have hev_τ : ∀ᶠ τ in 𝓝 τ₀, (∀ i : Fin p, 2 * φ (K τ) i + tildeGamma i ≠ 0) ∧
      ∀ i : Fin p, multiPopPsi k Δ tildeGamma ηBar tildeJ i (φ (K τ)) +
        (if i = k then K τ else 0) = 0 := by
    filter_upwards [(by simpa [hK_τ₀] using (hosc τ₀).1.continuousAt.tendsto :
      Tendsto K (𝓝 τ₀) (𝓝 K₀)).eventually (hφ_ne.and hφ_eq)] with τ ⟨h1, h2⟩
    exact ⟨h1, fun i ↦ congrFun h2 i⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_τ
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨δ, hδ, fun i τ ↦ φ (K τ) i, K, Q, fun i ↦ by simp [hK_τ₀, hφ_K₀], hK_τ₀, by simp [Q], ?_⟩
  rw [isMultiPopReducedDAESol_iff]; intro τ hτ
  obtain ⟨h1, h2⟩ := hball τ hτ; exact ⟨h1, h2, (hosc τ).1, (hosc τ).2⟩

/-! ### 3. Sparse Approximate Mean-Field System (`IsSparseApproxMeanFieldSol`) -/

private abbrev SparseState := ℝ × ℝ × ℝ × ℝ × ℝ

private abbrev sparseVecField (M Δ Δ_γ J τ_s ηBar ε : ℝ) (x : SparseState) : SparseState :=
  ((Δ / Real.pi + 2 * x.1 * x.2.1 + J * Δ_γ * x.2.2.1 / Real.pi) * ε⁻¹,
   (x.2.1 ^ 2 + Real.sqrt M * (x.2.2.2.1 + J * x.2.2.1) - (Real.pi * x.1) ^ 2) * ε⁻¹,
   ((-x.2.2.1 + x.1) / τ_s) * ε⁻¹, x.2.2.2.2, -(x.2.2.2.1 - ηBar))

private lemma contDiff_sparseVecField (M Δ Δ_γ J τ_s ηBar ε : ℝ) :
    ContDiff ℝ 1 (sparseVecField M Δ Δ_γ J τ_s ηBar ε) := by
  have hr : ContDiff ℝ 1 (fun x : SparseState ↦ x.1) := contDiff_fst
  have hv : ContDiff ℝ 1 (fun x : SparseState ↦ x.2.1) := contDiff_fst.comp contDiff_snd
  have hs : ContDiff ℝ 1 (fun x : SparseState ↦ x.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hK : ContDiff ℝ 1 (fun x : SparseState ↦ x.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hQ : ContDiff ℝ 1 (fun x : SparseState ↦ x.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (((contDiff_const.add ((contDiff_const.mul hr).mul hv)).add
    ((contDiff_const.mul hs).div_const Real.pi)).mul contDiff_const).prodMk
    ((((((hv.pow 2).add (contDiff_const.mul (hK.add (contDiff_const.mul hs)))).sub
      ((contDiff_const.mul hr).pow 2))).mul contDiff_const).prodMk
      (((((hs.neg.add hr).div_const τ_s)).mul contDiff_const).prodMk
        (hQ.prodMk (hK.sub contDiff_const).neg)))

private lemma hasDerivAt_sparseState_iff {γ : ℝ → SparseState} {a b c d e u : ℝ} :
    HasDerivAt γ (a, b, c, d, e) u ↔
      HasDerivAt (fun t ↦ (γ t).1) a u ∧ HasDerivAt (fun t ↦ (γ t).2.1) b u ∧
      HasDerivAt (fun t ↦ (γ t).2.2.1) c u ∧ HasDerivAt (fun t ↦ (γ t).2.2.2.1) d u ∧
      HasDerivAt (fun t ↦ (γ t).2.2.2.2) e u := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc, hd, he⟩ ↦ ha.prodMk (hb.prodMk (hc.prodMk (hd.prodMk he)))⟩
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u h
  have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u h2
  have h4 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u h3
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u h,
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u h2,
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u h3,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h4,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h4⟩

/-- Local initial-value existence and uniqueness on `Set.Ioo (τ₀ - δ) (τ₀ + δ)` for the
heuristic sparse approximate mean-field system (`IsSparseApproxMeanFieldSol`,
`eq:approxmeanField`). -/
theorem existsUnique_isSparseApproxMeanFieldSol_local
    (M Δ Δ_γ J τ_s ηBar ε : ℝ) (hε : ε ≠ 0) (τ₀ r₀ v₀ s₀ K₀ Q₀ : ℝ) :
    ∃ δ > 0, ∃ r v s K Q : ℝ → ℝ,
      r τ₀ = r₀ ∧ v τ₀ = v₀ ∧ s τ₀ = s₀ ∧ K τ₀ = K₀ ∧ Q τ₀ = Q₀ ∧
      IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q
        (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      ∀ r' v' s' K' Q' : ℝ → ℝ,
        r' τ₀ = r₀ → v' τ₀ = v₀ → s' τ₀ = s₀ → K' τ₀ = K₀ → Q' τ₀ = Q₀ →
        IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r' v' s' K' Q'
          (Set.Ioo (τ₀ - δ) (τ₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn K' K (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  obtain ⟨δ, hδ, x, hx0, hx_sol, huniq⟩ := existsUnique_shiftedAutonomousODE_local
    (contDiff_sparseVecField M Δ Δ_γ J τ_s ηBar ε) τ₀ (r₀, v₀, s₀, K₀, Q₀)
  refine ⟨δ, hδ, fun τ ↦ (x τ).1, fun τ ↦ (x τ).2.1, fun τ ↦ (x τ).2.2.1,
    fun τ ↦ (x τ).2.2.2.1, fun τ ↦ (x τ).2.2.2.2, by simp [hx0], by simp [hx0], by simp [hx0],
    by simp [hx0], by simp [hx0], ?_, ?_⟩
  · rw [isSparseApproxMeanFieldSol_iff]; intro τ hτ
    obtain ⟨hdr, hdv, hds, hdK, hdQ⟩ := hasDerivAt_sparseState_iff.mp (hx_sol τ hτ)
    exact ⟨by convert hdr using 1; field_simp [hε], by convert hdv using 1; field_simp [hε],
      by convert hds using 1; field_simp [hε], hdK, hdQ⟩
  · intro r' v' s' K' Q' hr'0 hv'0 hs'0 hK'0 hQ'0 hsol'
    rw [isSparseApproxMeanFieldSol_iff] at hsol'
    let x' : ℝ → SparseState := fun τ ↦ (r' τ, v' τ, s' τ, K' τ, Q' τ)
    have heq := huniq x' (by simp [x', hr'0, hv'0, hs'0, hK'0, hQ'0]) fun τ hτ ↦ by
      obtain ⟨hdr', hdv', hds', hdK', hdQ'⟩ := hsol' τ hτ
      exact hasDerivAt_sparseState_iff.mpr
        ⟨by simpa [x', div_eq_mul_inv] using hdr', by simpa [x', div_eq_mul_inv] using hdv',
         by simpa [x', div_eq_mul_inv] using hds', hdK', hdQ'⟩
    have hval : ∀ τ ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), r' τ = (x τ).1 ∧ v' τ = (x τ).2.1 ∧
        s' τ = (x τ).2.2.1 ∧ K' τ = (x τ).2.2.2.1 ∧ Q' τ = (x τ).2.2.2.2 :=
      fun τ hτ ↦ by simpa [x', Prod.ext_iff] using heq hτ
    exact ⟨fun _ hτ ↦ (hval _ hτ).1, fun _ hτ ↦ (hval _ hτ).2.1, fun _ hτ ↦ (hval _ hτ).2.2.1,
      fun _ hτ ↦ (hval _ hτ).2.2.2.1, fun _ hτ ↦ (hval _ hτ).2.2.2.2⟩

/-- Forward invariance of `{r > 0, s ≥ 0}` on `[τ₀, τ₁)` for `IsSparseApproxMeanFieldSol`
when `0 < ε`, `0 < Δ`, `0 ≤ J * Δ_γ`, and `0 < τ_s`. -/
theorem isSparseApproxMeanFieldSol_forward_invariant_pos
    {M Δ Δ_γ J τ_s ηBar ε τ₀ τ₁ : ℝ} {r v s K Q : ℝ → ℝ}
    (hε : 0 < ε) (hΔ : 0 < Δ) (hJΔ : 0 ≤ J * Δ_γ) (hτ : 0 < τ_s)
    (hr₀ : 0 < r τ₀) (hs₀ : 0 ≤ s τ₀)
    (hsol : IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q (Set.Ico τ₀ τ₁)) :
    ∀ τ ∈ Set.Ico τ₀ τ₁, 0 < r τ ∧ 0 ≤ s τ := by
  rw [isSparseApproxMeanFieldSol_iff] at hsol
  have hs_of_r : ∀ T ∈ Set.Ico τ₀ τ₁, (∀ u ∈ Set.Ico τ₀ T, 0 ≤ r u) → 0 ≤ s T :=
    fun T hT hr_nn ↦
      scalar_s_nonneg_of_r_nonneg hτ hε hs₀ (fun τ hτ' ↦ (hsol τ hτ').2.2.1) hT hr_nn
  have hr_pos : ∀ τ ∈ Set.Ico τ₀ τ₁, 0 < r τ :=
    scalar_r_pos_of_coupled (div_pos hΔ Real.pi_pos) (div_nonneg hJΔ Real.pi_pos.le) hε hr₀
      (fun τ hτ' ↦ by convert (hsol τ hτ').1 using 3; ring) hs_of_r
  exact fun τ hτ ↦ ⟨hr_pos τ hτ, hs_of_r τ hτ fun u hu ↦ (hr_pos u ⟨hu.1, hu.2.trans hτ.2⟩).le⟩

/-- Multiplicative form (`ε * r' = ...`) of `IsSparseApproxMeanFieldSol` (`eq:approxmeanField`,
`ade_excitability.tex`, lines 1139–1147) for `ε ≠ 0`. -/
theorem isSparseApproxMeanFieldSol_iff_mul
    (M Δ Δ_γ J τ_s ηBar ε : ℝ) (hε : ε ≠ 0)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) :
    IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q S ↔
      ∀ τ ∈ S,
        (∃ r' : ℝ, HasDerivAt r r' τ ∧
          ε * r' = Δ / Real.pi + 2 * r τ * v τ + J * Δ_γ * s τ / Real.pi) ∧
        (∃ v' : ℝ, HasDerivAt v v' τ ∧
          ε * v' = v τ ^ 2 + Real.sqrt M * (K τ + J * s τ) - (Real.pi * r τ) ^ 2) ∧
        (∃ s' : ℝ, HasDerivAt s s' τ ∧
          ε * s' = (-s τ + r τ) / τ_s) ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar)) τ := by
  simp only [isSparseApproxMeanFieldSol_iff, hasDerivAt_div_iff_exists_mul hε]

/-- Combined local IVP existence, uniqueness, and forward invariance of `{r > 0, s ≥ 0}` on
`[τ₀, τ₀ + δ)` for `IsSparseApproxMeanFieldSol` (`eq:approxmeanField`). -/
theorem existsUnique_isSparseApproxMeanFieldSol_pos_local
    (M Δ Δ_γ J τ_s ηBar ε : ℝ) (hε : 0 < ε) (hΔ : 0 < Δ) (hJΔ : 0 ≤ J * Δ_γ)
    (hτ : 0 < τ_s) (τ₀ r₀ v₀ s₀ K₀ Q₀ : ℝ) (hr₀ : 0 < r₀) (hs₀ : 0 ≤ s₀) :
    ∃ δ > 0, ∃ r v s K Q : ℝ → ℝ,
      r τ₀ = r₀ ∧ v τ₀ = v₀ ∧ s τ₀ = s₀ ∧ K τ₀ = K₀ ∧ Q τ₀ = Q₀ ∧
      IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q
        (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
      (∀ τ ∈ Set.Ico τ₀ (τ₀ + δ), 0 < r τ ∧ 0 ≤ s τ) ∧
      ∀ r' v' s' K' Q' : ℝ → ℝ,
        r' τ₀ = r₀ → v' τ₀ = v₀ → s' τ₀ = s₀ → K' τ₀ = K₀ → Q' τ₀ = Q₀ →
        IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r' v' s' K' Q'
          (Set.Ioo (τ₀ - δ) (τ₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn K' K (Set.Ioo (τ₀ - δ) (τ₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  obtain ⟨δ, hδ, r, v, s, K, Q, hr_init, hv_init, hs_init, hK_init, hQ_init, hsol, huniq⟩ :=
    existsUnique_isSparseApproxMeanFieldSol_local M Δ Δ_γ J τ_s ηBar ε hε.ne'
      τ₀ r₀ v₀ s₀ K₀ Q₀
  have hsol_ico : IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q
      (Set.Ico τ₀ (τ₀ + δ)) :=
    (isSparseApproxMeanFieldSol_iff M Δ Δ_γ J τ_s ηBar ε r v s K Q
      (Set.Ico τ₀ (τ₀ + δ))).mpr fun τ hτ' ↦
      (isSparseApproxMeanFieldSol_iff M Δ Δ_γ J τ_s ηBar ε r v s K Q
        (Set.Ioo (τ₀ - δ) (τ₀ + δ))).mp hsol τ ⟨by linarith [hτ'.1], hτ'.2⟩
  exact ⟨δ, hδ, r, v, s, K, Q, hr_init, hv_init, hs_init, hK_init, hQ_init, hsol,
    isSparseApproxMeanFieldSol_forward_invariant_pos hε hΔ hJΔ hτ
      (by rw [hr_init]; exact hr₀) (by rw [hs_init]; exact hs₀) hsol_ico,
    huniq⟩

/-- Local fast-time rescaling (`τ = ε * t`, `ε ≠ 0`) embedding a local solution of
`eq:approxmeanField` (`IsSparseApproxMeanFieldSol`) on `Set.Ioo (τ₀ - δ) (τ₀ + δ)` with sinusoidal
forcing `K (ε * t) = ηBar + slowForcing A ε t` into `IsReducedGeneralQIFSol` on
`Set.Ioo (τ₀ / ε - δ / |ε|) (τ₀ / ε + δ / |ε|)`. -/
theorem isReducedGeneralQIFSol_of_sparseApprox_Ioo
    {M Δ Δ_γ J τ_s ηBar A ε τ₀ δ : ℝ} (hε : ε ≠ 0)
    {r v s K Q : ℝ → ℝ}
    (h : IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q
      (Set.Ioo (τ₀ - δ) (τ₀ + δ)))
    (hK : ∀ t ∈ Set.Ioo (τ₀ / ε - δ / |ε|) (τ₀ / ε + δ / |ε|),
      K (ε * t) = ηBar + slowForcing A ε t) :
    IsReducedGeneralQIFSol Δ (J * Δ_γ / Real.pi) (Real.sqrt M * J) τ_s
      (Real.sqrt M * ηBar) (Real.sqrt M * A) ε
      (fun t ↦ r (ε * t)) (fun t ↦ v (ε * t)) (fun t ↦ s (ε * t))
      (Set.Ioo (τ₀ / ε - δ / |ε|) (τ₀ / ε + δ / |ε|)) := by
  rw [isReducedGeneralQIFSol_iff]
  rw [isSparseApproxMeanFieldSol_iff] at h
  intro t ht
  have habs_pos : 0 < |ε| := abs_pos.mpr hε
  have habs_lt : |ε * t - τ₀| < δ := by
    have ht_sub : |t - τ₀ / ε| < δ / |ε| :=
      abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc
      |ε * t - τ₀| = |ε * (t - τ₀ / ε)| := by
        congr 1
        field_simp [hε]
      _ = |ε| * |t - τ₀ / ε| := abs_mul ε (t - τ₀ / ε)
      _ < |ε| * (δ / |ε|) := mul_lt_mul_of_pos_left ht_sub habs_pos
      _ = δ := mul_div_cancel₀ δ habs_pos.ne'
  have hmem : ε * t ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ) :=
    ⟨by linarith [(abs_sub_lt_iff.mp habs_lt).2], by linarith [(abs_sub_lt_iff.mp habs_lt).1]⟩
  obtain ⟨hdr, hdv, hds, _, _⟩ := h (ε * t) hmem
  have hlin : HasDerivAt (fun u : ℝ ↦ ε * u) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  refine ⟨?_, ?_, ?_⟩
  · have hr : HasDerivAt (fun u : ℝ ↦ r (ε * u))
        (((Δ / Real.pi + 2 * r (ε * t) * v (ε * t) +
            J * Δ_γ * s (ε * t) / Real.pi) / ε) * ε) t := by
      simpa [Function.comp_def] using hdr.comp t hlin
    convert hr using 1
    field_simp [hε]
  · have hv : HasDerivAt (fun u : ℝ ↦ v (ε * u))
        (((v (ε * t) ^ 2 + Real.sqrt M * (K (ε * t) + J * s (ε * t)) -
            (Real.pi * r (ε * t)) ^ 2) / ε) * ε) t := by
      simpa [Function.comp_def] using hdv.comp t hlin
    convert hv using 1
    rw [hK t ht]
    simp only [slowForcing_apply]
    field_simp [hε]
    ring
  · have hs : HasDerivAt (fun u : ℝ ↦ s (ε * u))
        ((((-s (ε * t) + r (ε * t)) / τ_s) / ε) * ε) t := by
      simpa [Function.comp_def] using hds.comp t hlin
    convert hs using 1
    field_simp [hε]

/-- Global `Set.univ` steady-state instantiation of `isReducedGeneralQIFSol_of_sparseApprox`:
any critical-manifold equilibrium `(r₀, v₀, r₀, ηBar, 0)` of `eq:approxmeanField`
(`ηBar = sparseMprPsi M Δ Δ_γ J v₀`, `τ_s ≠ 0`, `0 < M`, `2 * v₀ + J * Δ_γ / π ≠ 0`)
defines a constant solution of `IsSparseApproxMeanFieldSol` on `Set.univ` with zero
oscillatory forcing (`A = 0`) and hence a global solution of `IsReducedGeneralQIFSol` on
`Set.univ`. -/
theorem exists_isReducedGeneralQIFSol_of_sparseApprox_univ
    (M Δ Δ_γ J τ_s ηBar ε v₀ : ℝ)
    (hε : ε ≠ 0) (hτ : τ_s ≠ 0) (hM : 0 < M)
    (hv₀ : 2 * v₀ + J * Δ_γ / Real.pi ≠ 0)
    (hcrit : ηBar = sparseMprPsi M Δ Δ_γ J v₀) :
    ∃ r v s K Q : ℝ → ℝ,
      (∀ τ : ℝ, r τ = -Δ / (Real.pi * (2 * v₀ + J * Δ_γ / Real.pi))) ∧
      (∀ τ : ℝ, v τ = v₀) ∧
      (∀ τ : ℝ, s τ = -Δ / (Real.pi * (2 * v₀ + J * Δ_γ / Real.pi))) ∧
      (∀ τ : ℝ, K τ = ηBar) ∧
      (∀ τ : ℝ, Q τ = 0) ∧
      IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q Set.univ ∧
      IsReducedGeneralQIFSol Δ (J * Δ_γ / Real.pi) (Real.sqrt M * J) τ_s
        (Real.sqrt M * ηBar) 0 ε
        (fun t ↦ r (ε * t)) (fun t ↦ v (ε * t)) (fun t ↦ s (ε * t)) Set.univ := by
  let r₀ : ℝ := -Δ / (Real.pi * (2 * v₀ + J * Δ_γ / Real.pi))
  obtain ⟨hr_eq, hv_eq, hs_eq⟩ :=
    (sparse_critical_algebraic_iff hτ hM hv₀).mpr ⟨rfl, rfl, sub_eq_zero.mpr hcrit⟩
  let r : ℝ → ℝ := fun _ ↦ r₀
  let v : ℝ → ℝ := fun _ ↦ v₀
  let s : ℝ → ℝ := fun _ ↦ r₀
  let K : ℝ → ℝ := fun _ ↦ ηBar
  let Q : ℝ → ℝ := fun _ ↦ 0
  have hsol : IsSparseApproxMeanFieldSol M Δ Δ_γ J τ_s ηBar ε r v s K Q Set.univ := by
    rw [isSparseApproxMeanFieldSol_iff]
    intro τ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hzero : (Δ / Real.pi + 2 * r τ * v τ + J * Δ_γ * s τ / Real.pi) / ε = 0 := by
        simp only [r, v, s, r₀, hr_eq, zero_div]
      rw [hzero]
      exact hasDerivAt_const τ r₀
    · have hzero : (v τ ^ 2 + Real.sqrt M * (K τ + J * s τ) - (Real.pi * r τ) ^ 2) / ε = 0 := by
        simp only [r, v, s, K, r₀, hv_eq, zero_div]
      rw [hzero]
      exact hasDerivAt_const τ v₀
    · have hzero : ((-s τ + r τ) / τ_s) / ε = 0 := by
        simp only [r, s, r₀, hs_eq, zero_div]
      rw [hzero]
      exact hasDerivAt_const τ r₀
    · simpa [K, Q] using hasDerivAt_const τ ηBar
    · simpa [K, Q] using hasDerivAt_const τ (0 : ℝ)
  have hK : ∀ t : ℝ, K (ε * t) = ηBar + slowForcing 0 ε t := fun t ↦ by
    simp [K, slowForcing_apply]
  have hred := (isReducedGeneralQIFSol_of_sparseApprox hε hM hτ hsol hK).1
  rw [mul_zero] at hred
  exact ⟨r, v, s, K, Q, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    hsol, hred⟩

/-! ### 4. Non-Equilibrium IVP Benchmark Witnesses -/

/-- Explicit non-equilibrium benchmark witness (`p = 2`, `Δ = 1`, `tildeGamma = 0`, `τ_s = 1`,
`ηBar = -5`, `tildeJ = 1`, `ε = 1`) for `IsMultiPopMeanFieldSol` with `{∀ i, r_i > 0 ∧ s_i ≥ 0}`
forward invariance and `(r 0)'(0) = 1 / π > 0`. -/
theorem exists_nonEquilibrium_multiPopMeanFieldSol :
    ∃ δ > 0, ∃ r v s : Fin 2 → ℝ → ℝ, ∃ K Q : ℝ → ℝ,
      (∀ i, r i 0 = 1) ∧ (∀ i, v i 0 = 0) ∧ (∀ i, s i 0 = 0) ∧ K 0 = 1 ∧ Q 0 = 0 ∧
      IsMultiPopMeanFieldSol ⟨0, by decide⟩ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -5)
        1 1 r v s K Q (Set.Ioo (-δ) δ) ∧
      (∀ τ ∈ Set.Ico 0 δ, ∀ i : Fin 2, 0 < r i τ ∧ 0 ≤ s i τ) ∧
      ∃ τ ∈ Set.Ioo (-δ) δ, r ⟨0, by decide⟩ τ ≠ r ⟨0, by decide⟩ 0 := by
  obtain ⟨δ, hδ, r, v, s, K, Q, hr0, hv0, hs0, hK0, hQ0, hsol, -⟩ :=
    existsUnique_isMultiPopMeanFieldSol_local (⟨0, by decide⟩ : Fin 2)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -5) 1 1 one_ne_zero 0
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) 1 0
  rw [zero_sub, zero_add] at hsol
  have hsol_ico : IsMultiPopMeanFieldSol (⟨0, by decide⟩ : Fin 2)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -5) 1 1 r v s K Q (Set.Ico 0 δ) :=
    (isMultiPopMeanFieldSol_iff (⟨0, by decide⟩ : Fin 2)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -5) 1 1 r v s K Q (Set.Ico 0 δ)).mpr
      fun τ hτ ↦
        (isMultiPopMeanFieldSol_iff (⟨0, by decide⟩ : Fin 2)
          (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -5) 1 1 r v s K Q (Set.Ioo (-δ) δ)).mp
          hsol τ ⟨by linarith [hτ.1], hτ.2⟩
  refine ⟨δ, hδ, r, v, s, K, Q, hr0, hv0, hs0, hK0, hQ0, hsol,
    isMultiPopMeanFieldSol_forward_invariant_pos one_pos (fun _ ↦ one_pos) (fun _ ↦ le_rfl)
      (fun _ ↦ one_pos) (fun i ↦ by rw [hr0 i]; exact one_pos) (fun i ↦ by rw [hs0 i])
      hsol_ico, ?_⟩
  have hdr0 := (((isMultiPopMeanFieldSol_iff (⟨0, by decide⟩ : Fin 2)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -5) 1 1 r v s K Q (Set.Ioo (-δ) δ)).mp
    hsol 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1 ⟨0, by decide⟩).1
  rw [hr0, hv0, hs0] at hdr0; simp only [mul_zero, add_zero, div_one] at hdr0
  exact exists_ne_of_hasDerivAt_ne_zero_Ioo hδ hdr0 (one_div_ne_zero Real.pi_ne_zero)

/-- Explicit non-equilibrium benchmark witness (`M = 10`, `Δ = 1`, `Δ_γ = 1`, `J = 1`, `τ_s = 1`,
`ηBar = -5`, `ε = 1`) for `IsSparseApproxMeanFieldSol` with `{r > 0, s ≥ 0}` forward invariance
and `r'(0) = 1 / π > 0`. -/
theorem exists_nonEquilibrium_sparseApproxMeanFieldSol :
    ∃ δ > 0, ∃ r v s K Q : ℝ → ℝ,
      r 0 = 1 ∧ v 0 = 0 ∧ s 0 = 0 ∧ K 0 = 1 ∧ Q 0 = 0 ∧
      IsSparseApproxMeanFieldSol 10 1 1 1 1 (-5) 1 r v s K Q (Set.Ioo (-δ) δ) ∧
      (∀ τ ∈ Set.Ico 0 δ, 0 < r τ ∧ 0 ≤ s τ) ∧
      ∃ τ ∈ Set.Ioo (-δ) δ, r τ ≠ r 0 := by
  obtain ⟨δ, hδ, r, v, s, K, Q, hr0, hv0, hs0, hK0, hQ0, hsol, -⟩ :=
    existsUnique_isSparseApproxMeanFieldSol_local 10 1 1 1 1 (-5) 1 one_ne_zero 0 1 0 0 1 0
  rw [zero_sub, zero_add] at hsol
  refine ⟨δ, hδ, r, v, s, K, Q, hr0, hv0, hs0, hK0, hQ0, hsol,
    isSparseApproxMeanFieldSol_forward_invariant_pos one_pos one_pos (by norm_num) one_pos
      (by rw [hr0]; exact one_pos) (by rw [hs0]) ((isSparseApproxMeanFieldSol_iff ..).mpr
        fun τ hτ ↦ (isSparseApproxMeanFieldSol_iff ..).mp hsol τ ⟨by linarith [hτ.1], hτ.2⟩), ?_⟩
  have hdr0 := ((isSparseApproxMeanFieldSol_iff ..).mp hsol 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1
  rw [hr0, hv0, hs0] at hdr0; simp only [mul_zero, zero_div, add_zero, div_one] at hdr0
  exact exists_ne_of_hasDerivAt_ne_zero_Ioo hδ hdr0 (one_div_ne_zero Real.pi_ne_zero)

/-- Explicit non-equilibrium benchmark witness (`p = 2`, coupled `J̃ 0 1 = J̃ 1 0 = 1`) for
`InMultiPopCriticalManifold` and `IsMultiPopReducedDAESol` starting at
`v₀ = ![2 / (3 * π), -1]` with `Q₀ = 1` and `K'(0) = 1 ≠ 0`. -/
theorem exists_nonEquilibrium_multiPopReducedDAESol :
    let Δ : Fin 2 → ℝ := ![1, 1]
    let tildeGamma : Fin 2 → ℝ := ![0, 0]
    let ηBar : Fin 2 → ℝ := ![-5, 0]
    let tildeJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let v₀ : Fin 2 → ℝ := ![2 / (3 * Real.pi), -1]
    let K₀ : ℝ := -multiPopPsi ⟨0, by decide⟩ Δ tildeGamma ηBar tildeJ 0 v₀
    InMultiPopCriticalManifold ⟨0, by decide⟩ Δ tildeGamma ηBar tildeJ v₀ K₀ ∧
    ∃ δ > 0, ∃ v : Fin 2 → ℝ → ℝ, ∃ K Q : ℝ → ℝ,
      (∀ i, v i 0 = v₀ i) ∧ K 0 = K₀ ∧ Q 0 = 1 ∧
      IsMultiPopReducedDAESol ⟨0, by decide⟩ Δ tildeGamma ηBar tildeJ v K Q
        (Set.Ioo (-δ) δ) ∧
      ∃ τ ∈ Set.Ioo (-δ) δ, K τ ≠ K 0 := by
  intro Δ tildeGamma ηBar tildeJ v₀ K₀
  have hv₀ : ∀ i : Fin 2, 2 * v₀ i + tildeGamma i ≠ 0 := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [v₀, tildeGamma, Matrix.cons_val_zero]
      positivity [Real.pi_pos]
    · simp only [v₀, tildeGamma, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hcrit : InMultiPopCriticalManifold ⟨0, by decide⟩ Δ tildeGamma ηBar tildeJ v₀ K₀ := by
    refine (inMultiPopCriticalManifold_iff ..).mpr ⟨hv₀, ?_⟩
    rw [Fin.forall_fin_two]
    refine ⟨by simp [K₀], ?_⟩
    have hne : (1 : Fin 2) ≠ ⟨0, by decide⟩ := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp only [multiPopPsi_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, ite_self, Δ, tildeGamma, ηBar, tildeJ, v₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [Real.pi_ne_zero]
    ring
  have hdet : IsUnit (Matrix.of fun i j : Fin 2 ↦
      multiPopPsiPartial Δ tildeGamma tildeJ i j v₀).det := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.isValue]
    have h00 : 0 < multiPopPsiPartial Δ tildeGamma tildeJ 0 0 v₀ := by
      simp only [multiPopPsiPartial_apply, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
        Matrix.of_apply, Matrix.cons_val_zero]
      positivity [Real.pi_pos]
    have h11 : multiPopPsiPartial Δ tildeGamma tildeJ 1 1 v₀ < 0 := by
      simp only [multiPopPsiPartial_apply, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have h01 : 0 < multiPopPsiPartial Δ tildeGamma tildeJ 0 1 v₀ := by
      simp only [multiPopPsiPartial_apply, Fin.reduceEq, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      positivity [Real.pi_pos]
    have h10 : 0 < multiPopPsiPartial Δ tildeGamma tildeJ 1 0 v₀ := by
      simp only [multiPopPsiPartial_apply, Fin.reduceEq, ↓reduceIte, Δ, tildeGamma, tildeJ, v₀,
        Matrix.of_apply, Matrix.cons_val_zero]
      positivity [Real.pi_pos]
    have hneg : multiPopPsiPartial Δ tildeGamma tildeJ 0 0 v₀ *
        multiPopPsiPartial Δ tildeGamma tildeJ 1 1 v₀ < 0 := mul_neg_of_pos_of_neg h00 h11
    have hpos : 0 < multiPopPsiPartial Δ tildeGamma tildeJ 0 1 v₀ *
        multiPopPsiPartial Δ tildeGamma tildeJ 1 0 v₀ := mul_pos h01 h10
    exact Ne.isUnit (by linarith)
  obtain ⟨δ, hδ, v, K, Q, hv_init, hK_init, hQ_init, hsol⟩ :=
    exists_isMultiPopReducedDAESol_local ⟨0, by decide⟩ Δ tildeGamma ηBar tildeJ 0 v₀ K₀ 1
      hcrit hdet
  rw [zero_sub, zero_add] at hsol
  refine ⟨hcrit, δ, hδ, v, K, Q, hv_init, hK_init, hQ_init, hsol, ?_⟩
  have hdK0 := ((isMultiPopReducedDAESol_iff ..).mp hsol 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).2.2.1
  rw [hQ_init] at hdK0
  exact exists_ne_of_hasDerivAt_ne_zero_Ioo hδ hdK0 one_ne_zero

end
end
end Papers.arxiv_2203_08634
