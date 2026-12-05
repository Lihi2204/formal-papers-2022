module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.AsymptoticMass
public import Papers.arxiv_2206_09095.ConeProfile
public import Papers.arxiv_2206_09095.RadialHessian
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Existence, Uniqueness, and Threshold Theorems for Exterior Radial Solutions

Combines the implicit eigenvalue slice profile `g(γ)` (`ConeProfile`), radial Hessian eigenvalue
reduction (`RadialHessian`), separable ODE profile existence and uniqueness (`RadialOde` and
`RadialOdeBounds`), and asymptotic mass functional `μ(α)` (`AsymptoticMass`) to establish
Lemma 2.4 and Theorem 1.3 of `arXiv:2206.09095`.

## Main declarations

- `Papers.arxiv_2206_09095.isRadialProfileGenerator_sliceProfile`: packages the cone slice
  properties of `g = sliceProfile n Γ f` on `(γ₀, ∞)` into `IsRadialProfileGenerator`.
- `Papers.arxiv_2206_09095.radialOdeProfile_lower_threshold`: proves `W(1, γ₀) = γ₀` and
  `W(r, γ₀) > γ₀` for `r > 1`, identifying `sup_{r ≥ 1} W_r⁻¹(γ₀) = γ₀`.
- `Papers.arxiv_2206_09095.exists_exteriorRadialSolution_with_slope_iff`: characterization of
  admissible initial radial derivatives `u'(1) = α` via `γ₀ ≤ α` (Lemma 2.4).
- `Papers.arxiv_2206_09095.existsUnique_exteriorRadialSolution_iff`: necessary and sufficient
  threshold condition `c ∈ [c₀, +∞)` with `c₀ = μ(γ₀) + b - c_*/2` for existence and uniqueness
  of exterior radial solutions with prescribed quadratic asymptotics (Theorem 1.3).

## Source correspondence

- `main.tex`: Lemma 2.4 (`\label{lemma2}`, lines 221–261) and
  Theorem 1.3 (`\label{thmns1}`, lines 128–132 and 263–268).
-/

public section

namespace Papers.arxiv_2206_09095

open Filter MeasureTheory
open scoped Topology

/-- The implicit slice profile `g = sliceProfile n Γ f` satisfies all structural properties of
`IsRadialProfileGenerator` on `(sliceThreshold n Γ f, ∞)` (Lemmas 2.1 and 2.2). -/
theorem isRadialProfileGenerator_sliceProfile {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {cStar : ℝ}
    (hf : IsEllipticHessianOperator n Γ f) (hnd : NonDegenerateCone n Γ)
    (hc : HasUnitDiagonalValue n Γ f cStar) :
    IsRadialProfileGenerator n (sliceProfile n Γ f) (sliceThreshold n Γ f) cStar :=
  ⟨sliceThreshold_nonneg hf hnd,
   sliceThreshold_lt_cStar hn hf hnd hc,
   contDiffOn_sliceProfile hn hf hnd hc,
   sliceProfile_cStar hn hf hnd hc,
   fun _ hγ ↦ deriv_sliceProfile_neg hn hf hnd hc hγ,
   deriv_sliceProfile_cStar hn hf hnd hc,
   convexOn_sliceProfile hn hf hnd hc,
   fun _ hγ ↦ sliceProfile_gt_one_sub_n_mul hn hf hnd hc hγ,
   tendsto_sliceProfile_atTop_nhdsGT hn hf hnd hc⟩

/-- At the lower threshold `α = γ₀`, the radial ODE profile satisfies `W(1, γ₀) = γ₀` and
`W(r, γ₀) > γ₀` for all `r > 1`, so `sup_{r ≥ 1} W_r⁻¹(γ₀) = γ₀`. -/
theorem radialOdeProfile_lower_threshold {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {cStar : ℝ}
    (hf : IsEllipticHessianOperator n Γ f) (hnd : NonDegenerateCone n Γ)
    (hc : HasUnitDiagonalValue n Γ f cStar) :
    let γ₀ : ℝ := sliceThreshold n Γ f
    let g : ℝ → ℝ := sliceProfile n Γ f
    radialOdeProfile g γ₀ cStar γ₀ 1 = γ₀ ∧
      ∀ r : ℝ, 1 < r → γ₀ < radialOdeProfile g γ₀ cStar γ₀ r := by
  intro γ₀ g
  have hg := isRadialProfileGenerator_sliceProfile hn hf hnd hc
  have hsol := isRadialOdeSol_radialOdeProfile hg le_rfl
  exact ⟨hsol.2.1, fun r hr ↦ (hsol.2.2 r hr).1⟩

/-- Lemma 2.4: there exists an admissible radial solution `u ∈ Φ` of
`\eqref{ns1}`–`\eqref{ns2}` with initial radial slope `u'(1) = α` if and only if
`γ₀ ≤ α` (where `γ₀ = sup_{r ≥ 1} W_r⁻¹(γ₀)`). -/
theorem exists_exteriorRadialSolution_with_slope_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {cStar : ℝ}
    (hf : IsEllipticHessianOperator n Γ f) (hnd : NonDegenerateCone n Γ)
    (hc : HasUnitDiagonalValue n Γ f cStar) (b α : ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsExteriorRadialSolution n Γ f b u ∧
      derivWithin (fun r : ℝ ↦ u (r • EuclideanSpace.single ⟨0, by omega⟩ 1)) (Set.Ici 1) 1 = α) ↔
      sliceThreshold n Γ f ≤ α := by
  set γ₀ : ℝ := sliceThreshold n Γ f
  set g : ℝ → ℝ := sliceProfile n Γ f
  have hg := isRadialProfileGenerator_sliceProfile hn hf hnd hc
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  constructor
  · rintro ⟨u, hu, hslope⟩
    obtain ⟨α', W, hα', hW, hu_int⟩ := ode_of_exteriorRadialSolution hn hf
      (fun β γ hmem hf1 ↦ sliceProfile_unique hn hf hnd hc hmem hf1) hu
    have hcongr : Set.EqOn (fun r : ℝ ↦ u (r • e₀))
        (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W s) (Set.Ici 1) := by
      intro r hr
      dsimp only
      have hnorm : ‖r • e₀‖ = r := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by linarith [show (1 : ℝ) ≤ r from hr])]
      have h1 : 1 ≤ ‖r • e₀‖ := by rwa [hnorm]
      rw [hu_int (r • e₀) h1, hnorm]
    have hderiv_eq : derivWithin (fun r : ℝ ↦ u (r • e₀)) (Set.Ici 1) 1 =
        derivWithin (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W s) (Set.Ici 1) 1 :=
      derivWithin_congr hcongr (hcongr (Set.mem_Ici.mpr le_rfl))
    let W_ext : ℝ → ℝ := fun s ↦ W (max 1 s)
    have hW_ext_cont : Continuous W_ext :=
      hW.1.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 1 s
    have hint_cont : Continuous (fun s : ℝ ↦ s * W_ext s) := continuous_id.mul hW_ext_cont
    have hftc : HasDerivAt (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W_ext s) (1 * W_ext 1) 1 := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hint_cont.intervalIntegrable 1 1)
        hint_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hint_cont.continuousAt).const_add b
    have hcongr2 : Set.EqOn (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W s)
        (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W_ext s) (Set.Ici 1) := by
      intro r hr
      simp only [add_right_inj]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr] at hs
      simp [W_ext, max_eq_right hs.1]
    have hderiv_at1 :
        derivWithin (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W s) (Set.Ici 1) 1 = α' := by
      rw [derivWithin_congr hcongr2 (hcongr2 (Set.mem_Ici.mpr le_rfl)),
        hftc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 1 (Set.mem_Ici.mpr le_rfl))]
      simp [W_ext, hW.2.1]
    have hα_eq : α' = α := by
      rw [← hderiv_at1, ← hderiv_eq]
      exact hslope
    rwa [← hα_eq]
  · intro hα
    set W : ℝ → ℝ := radialOdeProfile g γ₀ cStar α
    have hW : IsRadialOdeSol g γ₀ α W := isRadialOdeSol_radialOdeProfile hg hα
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ b + ∫ s in (1 : ℝ)..‖x‖, s * W s
    have hu : IsExteriorRadialSolution n Γ f b u :=
      exteriorRadialSolution_of_ode hf
        (fun γ hγ ↦ oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ)
        (fun γ hγ ↦ f_oneAndConst_sliceProfile hn hf hnd hc hγ)
        hg.2.2.1.continuousOn hW
    let W_ext : ℝ → ℝ := fun s ↦ W (max 1 s)
    have hW_ext_cont : Continuous W_ext :=
      hW.1.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 1 s
    have hint_cont : Continuous (fun s : ℝ ↦ s * W_ext s) := continuous_id.mul hW_ext_cont
    have hftc : HasDerivAt (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W_ext s) (1 * W_ext 1) 1 := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hint_cont.intervalIntegrable 1 1)
        hint_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hint_cont.continuousAt).const_add b
    have hcongr : Set.EqOn (fun r : ℝ ↦ u (r • e₀))
        (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W_ext s) (Set.Ici 1) := by
      intro r hr
      have hnorm : ‖r • e₀‖ = r := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by linarith [show (1 : ℝ) ≤ r from hr])]
      simp only [u, hnorm, add_right_inj]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr] at hs
      simp [W_ext, max_eq_right hs.1]
    refine ⟨u, hu, ?_⟩
    rw [derivWithin_congr hcongr (hcongr (Set.mem_Ici.mpr le_rfl)),
      hftc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 1 (Set.mem_Ici.mpr le_rfl))]
    simp [W_ext, hW.2.1]

/-- Theorem 1.3 (`\label{thmns1}`, main theorem): for `n ≥ 3` and a non-degenerate elliptic
Hessian operator `(f, Γ)` with `f(c_*, …, c_*) = 1`, there exists an admissible radial solution
`u ∈ Φ` of `\eqref{ns1}`–`\eqref{ns2}` satisfying `u(x) = (c_*/2)|x|² + c + O(|x|^{2-n})` — and
this solution is unique on `ℝⁿ \ B₁(0)` — if and only if `c ∈ [c₀, +∞)`, where
`c₀ = μ(γ₀) + b - c_*/2` and `γ₀ = sliceThreshold n Γ f ∈ [0, c_*)`. -/
theorem existsUnique_exteriorRadialSolution_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {cStar : ℝ}
    (hf : IsEllipticHessianOperator n Γ f) (hnd : NonDegenerateCone n Γ)
    (hc : HasUnitDiagonalValue n Γ f cStar) (b c : ℝ) :
    let γ₀ : ℝ := sliceThreshold n Γ f
    let g : ℝ → ℝ := sliceProfile n Γ f
    let c₀ : ℝ := asympMass cStar (radialOdeProfile g γ₀ cStar γ₀) + b - cStar / 2
    ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        IsExteriorRadialSolution n Γ f b u ∧ HasQuadraticAsymptotics n cStar c u) ∧
      (∀ u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ,
        IsExteriorRadialSolution n Γ f b u₁ → HasQuadraticAsymptotics n cStar c u₁ →
        IsExteriorRadialSolution n Γ f b u₂ → HasQuadraticAsymptotics n cStar c u₂ →
        Set.EqOn u₁ u₂ (Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) ↔
      c ∈ Set.Ici c₀ := by
  intro γ₀ g c₀
  have hn2 : 2 ≤ n := by omega
  have hg := isRadialProfileGenerator_sliceProfile hn2 hf hnd hc
  have hev_cob : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in Bornology.cobounded _, 1 ≤ ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  constructor
  · rintro ⟨⟨u, hu, hasymp⟩, _⟩
    obtain ⟨α, W, hα, hW, hu_int⟩ := ode_of_exteriorRadialSolution hn2 hf
      (fun β γ hmem hf1 ↦ sliceProfile_unique hn2 hf hnd hc hmem hf1) hu
    have hW_eq : ∀ s : ℝ, 1 ≤ s → W s = radialOdeProfile g γ₀ cStar α s := fun s hs ↦
      isRadialOdeSol_unique hg hα hW (isRadialOdeSol_radialOdeProfile hg hα) hs
    let u_prof : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ b + ∫ s in (1 : ℝ)..‖x‖, s * radialOdeProfile g γ₀ cStar α s
    have hu_eq_prof : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → u x = u_prof x := by
      intro x hx1
      rw [hu_int x hx1]
      simp only [u_prof, add_right_inj]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hx1] at hs
      rw [hW_eq s hs.1]
    have hasymp_prof : HasQuadraticAsymptotics n cStar c u_prof := by
      refine hasymp.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [hev_cob] with x hx1
      rw [hu_eq_prof x hx1]
    have hc_eq : c = asympMass cStar (radialOdeProfile g γ₀ cStar α) + b - cStar / 2 :=
      eq_of_hasQuadraticAsymptotics_of_ode hn hg hα b c hasymp_prof
    have hmono := (strictMonoOn_asympMass hn hg).monotoneOn
      (Set.mem_Ici.mpr le_rfl) hα hα
    change c₀ ≤ c
    dsimp only [c₀]
    linarith
  · intro hc_mem
    change c₀ ≤ c at hc_mem
    have hc_sub : asympMass cStar (radialOdeProfile g γ₀ cStar γ₀) ≤ c - b + cStar / 2 := by
      dsimp only [c₀] at hc_mem
      linarith
    have himg : c - b + cStar / 2 ∈
        (fun α ↦ asympMass cStar (radialOdeProfile g γ₀ cStar α)) '' Set.Ici γ₀ := by
      rw [range_asympMass_Ici hn hg]
      exact hc_sub
    obtain ⟨α, hα, hμα⟩ := himg
    have hc_val : asympMass cStar (radialOdeProfile g γ₀ cStar α) + b - cStar / 2 = c := by
      linarith
    set W : ℝ → ℝ := radialOdeProfile g γ₀ cStar α
    have hW := isRadialOdeSol_radialOdeProfile hg hα
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ b + ∫ s in (1 : ℝ)..‖x‖, s * W s
    have hu : IsExteriorRadialSolution n Γ f b u :=
      exteriorRadialSolution_of_ode hf
        (fun γ hγ ↦ oneAndConst_sliceProfile_mem_cone hn2 hf hnd hc hγ)
        (fun γ hγ ↦ f_oneAndConst_sliceProfile hn2 hf hnd hc hγ)
        hg.2.2.1.continuousOn hW
    have hasymp : HasQuadraticAsymptotics n cStar c u := by
      have h0 := hasQuadraticAsymptotics_of_ode hn hg hα b
      have h1 : asympMass cStar (radialOdeProfile (sliceProfile n Γ f)
          (sliceThreshold n Γ f) cStar α) + b - cStar / 2 = c := hc_val
      rw [h1] at h0
      exact h0
    refine ⟨⟨u, hu, hasymp⟩, ?_⟩
    intro u₁ u₂ hu₁ hasymp₁ hu₂ hasymp₂ x hx
    have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨α₁, W₁, hα₁, hW₁, hu₁_int⟩ := ode_of_exteriorRadialSolution hn2 hf
      (fun β γ hmem hf1 ↦ sliceProfile_unique hn2 hf hnd hc hmem hf1) hu₁
    obtain ⟨α₂, W₂, hα₂, hW₂, hu₂_int⟩ := ode_of_exteriorRadialSolution hn2 hf
      (fun β γ hmem hf1 ↦ sliceProfile_unique hn2 hf hnd hc hmem hf1) hu₂
    have hW₁_eq : ∀ s : ℝ, 1 ≤ s → W₁ s = radialOdeProfile g γ₀ cStar α₁ s := fun s hs ↦
      isRadialOdeSol_unique hg hα₁ hW₁ (isRadialOdeSol_radialOdeProfile hg hα₁) hs
    have hW₂_eq : ∀ s : ℝ, 1 ≤ s → W₂ s = radialOdeProfile g γ₀ cStar α₂ s := fun s hs ↦
      isRadialOdeSol_unique hg hα₂ hW₂ (isRadialOdeSol_radialOdeProfile hg hα₂) hs
    have hasymp₁' : HasQuadraticAsymptotics n cStar c
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          b + ∫ s in (1 : ℝ)..‖y‖, s * radialOdeProfile g γ₀ cStar α₁ s) := by
      refine hasymp₁.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [hev_cob] with y hy1
      rw [hu₁_int y hy1]
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hy1] at hs
      rw [hW₁_eq s hs.1]
    have hasymp₂' : HasQuadraticAsymptotics n cStar c
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          b + ∫ s in (1 : ℝ)..‖y‖, s * radialOdeProfile g γ₀ cStar α₂ s) := by
      refine hasymp₂.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [hev_cob] with y hy1
      rw [hu₂_int y hy1]
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hy1] at hs
      rw [hW₂_eq s hs.1]
    have hc₁ := eq_of_hasQuadraticAsymptotics_of_ode hn hg hα₁ b c hasymp₁'
    have hc₂ := eq_of_hasQuadraticAsymptotics_of_ode hn hg hα₂ b c hasymp₂'
    have hμ_eq : asympMass cStar (radialOdeProfile g γ₀ cStar α₁) =
        asympMass cStar (radialOdeProfile g γ₀ cStar α₂) := by linarith
    have hα_eq : α₁ = α₂ := (strictMonoOn_asympMass hn hg).injOn hα₁ hα₂ hμ_eq
    rw [hu₁_int x hx1, hu₂_int x hx1]
    simp only [add_right_inj]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hx1] at hs
    rw [hW₁_eq s hs.1, hW₂_eq s hs.1, hα_eq]

end Papers.arxiv_2206_09095
