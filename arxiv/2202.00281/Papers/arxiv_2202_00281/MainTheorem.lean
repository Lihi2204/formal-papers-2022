/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "The Gradient flow
   equation of Rabinowitz action functional in a symplectization", arXiv:2202.00281,
   https://arxiv.org/abs/2202.00281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00281.PhiMap

/-!
# Proof of the Main Theorem: `Φ` is Inverse to `Ψ` (`Theorem A`)

Formalizes Section 5 and `Theorem A` of Urs Frauenfelder, *"The Gradient flow
equation of Rabinowitz action functional in a symplectization"* (`arXiv:2202.00281`, lines 142–149
and 568–643):

1. **Right inverse (`Section 5, Step 1`)**: `psi_comp_phi` proving `Ψ(Φ(v)) = v` on `ℳ₂` via the
   normalizing constraint `∫₀¹ H(χ_* v) dt = 0` and `Lemma 5`.
2. **Left inverse (`Section 5, Step 2`)**: `phi_comp_psi` proving `Φ(Ψ(u, τ)) = (u, τ)` on `ℳ₁`
   by showing `χ = σ_u - ρ_v` satisfies `∂_s^2 χ = (e^χ - 1)(∫₀¹ H(u) dt + 1)` with
   `lim_{s → ±∞} χ(s) = 0`, forcing `χ = 0` by the maximum/minimum principle.
3. **Bijection (`Theorem A`)**: `theoremAEquiv` and `theorem_A_bijection`.

## Main declarations

* `Papers.arxiv_2202_00281.psi_comp_phi`
* `Papers.arxiv_2202_00281.phi_comp_psi`
* `Papers.arxiv_2202_00281.theoremAEquiv`, `Papers.arxiv_2202_00281.theorem_A_bijection`

## Source correspondence

* Section 1 (`arXiv:2202.00281`, lines 142–149, `Theorem A`): `theoremAEquiv`,
  `theorem_A_bijection`.
* Section 5 (`arXiv:2202.00281`, lines 568–643, `Theorem 2`):
  `psi_comp_phi`, `phi_comp_psi`.

## Formalization Notes

* Section 5 (line 597) repeats the sign slip `-ln (∫₀¹ H(u) dt - 1)` for `σ_u(s)`, which is
  corrected to `-ln (∫₀¹ H(u) dt + 1)` in `shiftAngle`; `Theorem 2` and `Theorem A` hold
  unconditionally on all of `ℳ₁ ↔ ℳ₂` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2202_00281

/-! ### Helper cylinder shift and extremum lemmas -/

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma rShiftCylinder_rShiftCylinder (c₁ c₂ : ℝ → ℝ)
    (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂)
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    rShiftCylinder I c₁ hc₁ (rShiftCylinder I c₂ hc₂ u) =
      rShiftCylinder I (fun s ↦ c₁ s + c₂ s) (hc₁.add hc₂) u :=
  SmoothCylinder.ext (funext fun q ↦ by simp only [rShiftCylinder_apply, rShift_add])

private lemma rShiftCylinder_zero (hc : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)))
    (u : SmoothCylinder (𝓘(ℝ).prod I) (ℝ × M)) :
    rShiftCylinder I (fun _ : ℝ ↦ (0 : ℝ)) hc u = u :=
  SmoothCylinder.ext (funext fun q ↦ by simp only [rShiftCylinder_apply, rShift_zero])

private lemma second_deriv_nonneg_of_isLocalMin' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {s₀ : ℝ}
    (hmin : IsLocalMin f s₀) : 0 ≤ iteratedDeriv 2 f s₀ := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv f s₀ = 0 := hmin.deriv_eq_zero
  have hf2_cont : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨δ, hδ, hneg⟩ := Metric.eventually_nhds_iff.mp
    (hf2_cont.continuousAt.eventually (Iio_mem_nhds hlt))
  obtain ⟨ε, hε, hmin_ball⟩ := Metric.eventually_nhds_iff.mp hmin
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  have hf1_diff : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hf0_diff : Differentiable ℝ f := (hf.of_le one_le_two).differentiable one_ne_zero
  have hderiv_neg : ∀ t ∈ Ioc s₀ (s₀ + r), deriv f t < 0 := fun t ht ↦ by
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (deriv f) ht.1
      hf1_diff.continuous.continuousOn hf1_diff.differentiableOn
    have hc_ball : dist c s₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      linarith [hc.2, ht.2, min_le_left (δ / 2) (ε / 2)]
    have hc_neg : deriv (deriv f) c < 0 := by
      have h2 : deriv (deriv f) c = iteratedDeriv 2 f c := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      exact hneg hc_ball
    rw [hd0, sub_zero] at hceq
    have hmul : deriv f t = deriv (deriv f) c * (t - s₀) :=
      (div_eq_iff (sub_ne_zero.mpr ht.1.ne')).mp hceq.symm
    nlinarith [sub_pos.mpr ht.1]
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f (by linarith : s₀ < s₀ + r)
    hf0_diff.continuous.continuousOn hf0_diff.differentiableOn
  have hc_lt : deriv f c < 0 := hderiv_neg c ⟨hc.1, hc.2.le⟩
  have hle_min : f s₀ ≤ f (s₀ + r) := hmin_ball (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_right (δ / 2) (ε / 2)])
  have hmul : f (s₀ + r) - f s₀ = deriv f c * ((s₀ + r) - s₀) :=
    (div_eq_iff (by linarith : (s₀ + r) - s₀ ≠ 0)).mp hceq.symm
  nlinarith

private lemma second_deriv_nonpos_of_isLocalMax' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {s₀ : ℝ}
    (hmax : IsLocalMax f s₀) : iteratedDeriv 2 f s₀ ≤ 0 := by
  have hmin : IsLocalMin (fun x ↦ -f x) s₀ := hmax.neg
  have h2 : iteratedDeriv 2 (fun x ↦ -f x) s₀ = -iteratedDeriv 2 f s₀ :=
    iteratedDeriv_neg 2 f s₀
  have hnn := second_deriv_nonneg_of_isLocalMin' hf.neg hmin
  linarith

private lemma exists_global_min_of_tendsto_zero' {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    {s₁ : ℝ} (hs₁ : f s₁ < 0) :
    ∃ s₀ : ℝ, f s₀ < 0 ∧ ∀ x : ℝ, f s₀ ≤ f x := by
  have hpos : 0 < -f s₁ / 2 := by linarith
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 hpos))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 hpos))
  let R : ℝ := max (max (|s₁| + 1) R₁) (-R₂ + 1)
  have hs₁_mem : s₁ ∈ Icc (-R) R := by
    rw [mem_Icc, ← abs_le]
    have h1 : |s₁| ≤ |s₁| + 1 := by linarith
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨s₁, hs₁_mem⟩ hf.continuousOn
  have hs₀_le : f s₀ ≤ f s₁ := hs₀_min hs₁_mem
  have hfs₀_lt : f s₀ < 0 := hs₀_le.trans_lt hs₁
  refine ⟨s₀, hfs₀_lt, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact hs₀_min hx
  · have habs : R < |x| := not_le.mp (fun hle ↦ hx (mem_Icc.mpr (abs_le.mp hle)))
    rcases le_abs.mp habs.le with hge | hle
    · have hb := hR₁ x (((le_max_right _ _).trans (le_max_left _ _)).trans hge)
      rw [Real.dist_eq, sub_zero, abs_lt] at hb
      linarith [hs₀_le, hb.1]
    · have hb := hR₂ x (by linarith [le_max_right (max (|s₁| + 1) R₁) (-R₂ + 1)])
      rw [Real.dist_eq, sub_zero, abs_lt] at hb
      linarith [hs₀_le, hb.1]

private lemma exists_global_max_of_tendsto_zero' {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    {s₁ : ℝ} (hs₁ : 0 < f s₁) :
    ∃ s₀ : ℝ, 0 < f s₀ ∧ ∀ x : ℝ, f x ≤ f s₀ := by
  have htop' : Tendsto (fun x ↦ -f x) atTop (𝓝 0) := by simpa using htop.neg
  have hbot' : Tendsto (fun x ↦ -f x) atBot (𝓝 0) := by simpa using hbot.neg
  obtain ⟨s₀, hneg, hmin⟩ := exists_global_min_of_tendsto_zero' hf.neg htop' hbot'
    (by dsimp; linarith)
  exact ⟨s₀, by dsimp at hneg; linarith, fun x ↦ by have hx := hmin x; dsimp at hx; linarith⟩

end Helpers

/-! ### Section 5: Mutual inverses `Ψ ∘ Φ = id` and `Φ ∘ Ψ = id` -/

section MainProof

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Section 5, Step 1**: `Ψ ∘ Φ = id` on `ℳ₂`, i.e., `Φ` is right inverse
to `Ψ`. -/
theorem psi_comp_phi
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (v : ModuliSpace2 I α J) :
    psiMap I hα hJ (phiMap I α hα hJ v) = v := by
  let x := phiMap I α hα hJ v
  let ρ := phiRadius I α hα hJ v
  let χ : ℝ → ℝ := fun s ↦ shiftAngle I x.u s + (-ρ s)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (contDiff_shiftAngle x.u).add (contDiff_phiRadius I α hα hJ v).neg
  have hpsi_cyl : psiCylinder I x.u = rShiftCylinder I χ hχ_cd v.v :=
    SmoothCylinder.ext (funext fun q ↦ by
      rw [psiCylinder_def, rShiftCylinder_apply, rShiftCylinder_apply]
      have hxu : x.u q = rShift (-ρ q.1) (v.v q) := by
        rw [phiMap_u, phiCylinder_def, rShiftCylinder_apply]
      rw [hxu, ← rShift_add])
  have hχ_zero : ∀ s : ℝ, χ s = 0 := fun s ↦ by
    have h0 : ((rShiftCylinder I χ hχ_cd v.v).slice s).meanValue symplectizationHam = 0 := by
      rw [← hpsi_cyl, psiCylinder_def]
      exact meanValue_symplectizationHam_shiftAngle x.u s
    rw [meanValue_symplectizationHam_rShift, v.isSol.mean_zero s, zero_add, mul_one,
      sub_eq_zero, Real.exp_eq_one_iff] at h0
    exact h0
  have hσ_eq_ρ : shiftAngle I x.u = ρ := funext fun s ↦ by
    have h := hχ_zero s
    dsimp only [χ] at h
    linarith
  have hv_eq : (psiMap I hα hJ x).v = v.v := by
    rw [psiMap_v, hpsi_cyl]
    have h0fun : χ = fun _ : ℝ ↦ (0 : ℝ) := funext hχ_zero
    have hshift0 : rShiftCylinder I χ hχ_cd v.v =
        rShiftCylinder I (fun _ : ℝ ↦ (0 : ℝ)) contDiff_const v.v :=
      SmoothCylinder.ext (funext fun q ↦ by simp only [rShiftCylinder_apply, h0fun])
    rw [hshift0]
    exact rShiftCylinder_zero contDiff_const v.v
  have hτ_eq : (psiMap I hα hJ x).τ = v.τ := by
    funext s
    rw [psiMap_τ, psiMultiplier_def, hσ_eq_ρ, phiMap_τ, phiMultiplier_def,
      add_sub_cancel_right, lagrangeMultiplier_eq_area hα hJ v.isSol s]
  exact ModuliSpace2.ext hv_eq hτ_eq

/-- **Section 5, Step 2**: `Φ ∘ Ψ = id` on `ℳ₁`, i.e., `Φ` is left inverse
to `Ψ`. -/
theorem phi_comp_psi
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J)
    (x : ModuliSpace1 I α J) :
    phiMap I α hα hJ (psiMap I hα hJ x) = x := by
  let v := psiMap I hα hJ x
  let ρ := phiRadius I α hα hJ v
  let y := phiMap I α hα hJ v
  let χ : ℝ → ℝ := fun s ↦ shiftAngle I x.u s - ρ s
  have hσ_cd : ContDiff ℝ ∞ (shiftAngle I x.u) := contDiff_shiftAngle x.u
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_phiRadius I α hα hJ v
  have hχ_cd : ContDiff ℝ ∞ χ := hσ_cd.sub hρ_cd
  have hy_u : y.u = rShiftCylinder I χ hχ_cd x.u :=
    SmoothCylinder.ext (funext fun q ↦ by
      rw [phiMap_u, phiCylinder_def, rShiftCylinder_apply, rShiftCylinder_apply]
      have hvq : v.v q = rShift (shiftAngle I x.u q.1) (x.u q) := by
        rw [psiMap_v, psiCylinder_def, rShiftCylinder_apply]
      rw [hvq, ← rShift_add]
      congr 1
      dsimp only [χ]
      ring)
  have hy_τ : y.τ = fun s ↦ x.τ s - deriv χ s := by
    funext s
    rw [phiMap_τ, phiMultiplier_def, ← lagrangeMultiplier_eq_area hα hJ v.isSol s,
      psiMap_τ, psiMultiplier_def]
    have hdχ : deriv χ s = deriv (shiftAngle I x.u) s - deriv ρ s :=
      ((hσ_cd.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt.sub
        (hρ_cd.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt).deriv
    rw [hdχ]
    ring
  -- Second-order ODE `∂_s^2 χ = (e^χ - 1)(∫₀¹ H(u) dt + 1)`
  have hχ_ode : ∀ s : ℝ, iteratedDeriv 2 χ s =
      (Real.exp (χ s) - 1) * ((x.u.slice s).meanValue symplectizationHam + 1) := by
    intro s
    have hdχ_eq : deriv χ = fun σ : ℝ ↦ x.τ σ - y.τ σ := funext fun σ ↦ by
      rw [congrFun hy_τ σ]
      ring
    have hd_x : HasDerivAt x.τ (-((x.u.slice s).meanValue symplectizationHam)) s := by
      have h :=
        ((x.isSol.smooth_tau.contDiffAt (x := s)).differentiableAt
          (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt
      have heq := x.isSol.mean_eq s
      rwa [show deriv x.τ s = -((x.u.slice s).meanValue symplectizationHam) by linarith] at h
    have hd_y : HasDerivAt y.τ (-((y.u.slice s).meanValue symplectizationHam)) s := by
      have h :=
        ((y.isSol.smooth_tau.contDiffAt (x := s)).differentiableAt
          (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt
      have heq := y.isSol.mean_eq s
      rwa [show deriv y.τ s = -((y.u.slice s).meanValue symplectizationHam) by linarith] at h
    have h2 : iteratedDeriv 2 χ s =
        -((x.u.slice s).meanValue symplectizationHam) -
          (-((y.u.slice s).meanValue symplectizationHam)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdχ_eq]
      exact (hd_x.sub hd_y).deriv
    rw [h2, hy_u, meanValue_symplectizationHam_rShift]
    ring
  -- Asymptotic decay `lim_{s → ±∞} χ(s) = 0`
  have hχ_top : Tendsto χ atTop (𝓝 0) := by
    simpa [χ] using (tendsto_shiftAngle_atTop hα hJ x.isSol x.finiteEnergy).sub
      (tendsto_phiRadius_atTop hα hJ v)
  have hχ_bot : Tendsto χ atBot (𝓝 0) := by
    simpa [χ] using (tendsto_shiftAngle_atBot hα hJ x.isSol x.finiteEnergy).sub
      (tendsto_phiRadius_atBot hα hJ v)
  have hχ_c2 : ContDiff ℝ 2 χ := hχ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hχ_zero : ∀ s : ℝ, χ s = 0 := by
    intro s
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨s₀, hs₀_neg, hmin_all⟩ := exists_global_min_of_tendsto_zero' hχ_cd.continuous
        hχ_top hχ_bot hlt
      have h2_nn := second_deriv_nonneg_of_isLocalMin' hχ_c2 (Filter.Eventually.of_forall hmin_all)
      have hode := hχ_ode s₀
      have hexp : Real.exp (χ s₀) < 1 := Real.exp_lt_one_iff.mpr hs₀_neg
      have hpos := meanValue_symplectizationHam_add_one_pos (x.u.slice s₀)
      nlinarith
    · obtain ⟨s₀, hs₀_pos, hmax_all⟩ := exists_global_max_of_tendsto_zero' hχ_cd.continuous
        hχ_top hχ_bot hgt
      have h2_np := second_deriv_nonpos_of_isLocalMax' hχ_c2 (Filter.Eventually.of_forall hmax_all)
      have hode := hχ_ode s₀
      have hexp : 1 < Real.exp (χ s₀) := Real.one_lt_exp_iff.mpr hs₀_pos
      have hpos := meanValue_symplectizationHam_add_one_pos (x.u.slice s₀)
      nlinarith
  have hy_u_eq : y.u = x.u := by
    rw [hy_u]
    have h0fun : χ = fun _ : ℝ ↦ (0 : ℝ) := funext hχ_zero
    have hshift0 : rShiftCylinder I χ hχ_cd x.u =
        rShiftCylinder I (fun _ : ℝ ↦ (0 : ℝ)) contDiff_const x.u :=
      SmoothCylinder.ext (funext fun q ↦ by simp only [rShiftCylinder_apply, h0fun])
    rw [hshift0]
    exact rShiftCylinder_zero contDiff_const x.u
  have hy_τ_eq : y.τ = x.τ := by
    rw [hy_τ]
    funext s
    have h0fun : χ = fun _ : ℝ ↦ (0 : ℝ) := funext hχ_zero
    rw [h0fun, deriv_const, sub_zero]
  exact ModuliSpace1.ext hy_u_eq hy_τ_eq

/-- **Theorem A (`arXiv:2202.00281`, equivalence)**: `Ψ : ℳ₁ → ℳ₂` and `Φ : ℳ₂ → ℳ₁` are
mutually inverse bijections between `ModuliSpace1 I α J` and `ModuliSpace2 I α J`. -/
def theoremAEquiv
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J) :
    ModuliSpace1 I α J ≃ ModuliSpace2 I α J where
  toFun := psiMap I hα hJ
  invFun := phiMap I α hα hJ
  left_inv := phi_comp_psi hα hJ
  right_inv := psi_comp_phi hα hJ

/-- **Theorem A (`arXiv:2202.00281`, bijectivity)**: `Ψ : ℳ₁ → ℳ₂` is a bijection from
`ModuliSpace1 I α J` onto `ModuliSpace2 I α J`. -/
theorem theorem_A_bijection
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ℝ → SmoothAlmostComplexStructure (𝓘(ℝ).prod I) (ℝ × M)}
    (hJ : IsSFTLikeFamily I α hα J) :
    Function.Bijective (psiMap I hα hJ) :=
  (theoremAEquiv hα hJ).bijective

end MainProof

/-- Unconditional non-vacuity witness showing that `ModuliSpace1`, `ModuliSpace2`, and the
`Theorem A` equivalence `theoremAEquiv` are nonempty on `(ℝ³, α_std, stdSFTLikeFamily)`. -/
private example :
    Nonempty (ModuliSpace1 𝓘(ℝ, ℝ × ℝ × ℝ) standardContactForm stdSFTLikeFamily) ∧
      Nonempty (ModuliSpace2 𝓘(ℝ, ℝ × ℝ × ℝ) standardContactForm stdSFTLikeFamily) := by
  let u₀ : SmoothCylinder (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (ℝ × (ℝ × ℝ × ℝ)) :=
    { toFun := fun _ ↦ (0, (0, 0, 0))
      smooth := contMDiff_const
      periodic := fun _ _ ↦ rfl }
  have hds : ∀ p, u₀.ds p = 0 := fun p ↦ by
    rw [SmoothCylinder.ds_def]
    change (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      (fun _ ↦ ((0, (0, 0, 0)) : ℝ × (ℝ × ℝ × ℝ))) p) (1, 0) = 0
    rw [mfderiv_const]
    rfl
  have hdt : ∀ p, u₀.dt p = 0 := fun p ↦ by
    rw [SmoothCylinder.dt_def]
    change (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      (fun _ ↦ ((0, (0, 0, 0)) : ℝ × (ℝ × ℝ × ℝ))) p) (0, 1) = 0
    rw [mfderiv_const]
    rfl
  have hmean : ∀ s : ℝ, (u₀.slice s).meanValue symplectizationHam = 0 := fun s ↦ by
    rw [SmoothLoop.meanValue_def]
    simp [u₀, SmoothCylinder.slice_apply, symplectizationHam_def]
  have hpde : ∀ s t : ℝ, u₀.ds (s, t) + stdSFTLikeFamily t (u₀ (s, t))
      (u₀.dt (s, t) - (0 : ℝ) • symplectizationHamField 𝓘(ℝ, ℝ × ℝ × ℝ)
        standardContactForm (u₀ (s, t))) = 0 := fun s t ↦ by
    rw [hds, hdt, zero_smul, sub_zero]
    simp
  have henergy : Integrable (symplectizationSliceEnergy 𝓘(ℝ, ℝ × ℝ × ℝ)
      standardContactForm stdSFTLikeFamily u₀) volume := by
    have hzero : symplectizationSliceEnergy 𝓘(ℝ, ℝ × ℝ × ℝ)
        standardContactForm stdSFTLikeFamily u₀ = fun _ ↦ 0 := funext fun s ↦ by
      rw [symplectizationSliceEnergy_def]
      simp [hds]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume
  refine ⟨⟨⟨u₀, fun _ ↦ 0, ⟨contDiff_const, hpde, fun s ↦ by simp [hmean s]⟩,
    ⟨henergy, ?_⟩⟩⟩, ⟨⟨u₀, fun _ ↦ 0, ⟨contDiff_const, hpde, hmean⟩, ⟨henergy⟩⟩⟩⟩
  simp

attribute [nolint defsWithUnderscore]
  theoremAEquiv

end Papers.arxiv_2202_00281
