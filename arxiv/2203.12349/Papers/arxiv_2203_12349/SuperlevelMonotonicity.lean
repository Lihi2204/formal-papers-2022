module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12349.SuperlevelMeasure

import PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Inequality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Papers.arxiv_2203_12349.RegularLevelCurves
import TauCeti.Analysis.Calculus.Sard.VanishingDerivative
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Analysis.Green.FiniteSum
import TauCeti.Analysis.Green.Orientation

/-!
# Monotonicity of Hyperbolic Superlevel Measures (Section 2)

Formalizes the remainder of Section 2 of Aleksei Kulikov, *Functionals with extrema at reproducing
kernels* (`arXiv:2203.12349`), proving Theorem 2.1 (`\label{monotone}`):

1. **Topological winding identity on regular level curves**: for a compact regular level set
   $L_t = \bigcup_i \gamma_i([0, T_i])$ of $u(z) = |f(z)|^a (1 - |z|^2)^b$, the total winding
   number $\sum_i \mathrm{Ind}_{\gamma_i}(w)$ equals $\mathbf{1}_{A_t}(w)$ for every $w \notin L_t$,
   so Green's theorem evaluates
   $\sum_i \int_0^{T_i} \|\nabla u(\gamma_i(s))\|\,ds = 4\pi b t \mu(t)$
   and every point of $A_t$ lies inside at least one Jordan component $\gamma_i$.
2. **Differential inequality and Theorem 2.1 (`\label{monotone}`)**: combining the weighted
   coarea bound (`ae_hyp_levelIntegral_le_ofReal_neg_deriv`), Cauchy--Schwarz, Green's identity,
   and the sharp curvature-`-4π` Poincaré isoperimetric inequality
   (`Complex.poincare_isoperimetric_disc_of_subset_iUnion`) yields `(1 + μ(t)) / (b * t) ≤ -μ'(t)`
   a.e. on `(0, t₀)`, which integrates to `antitoneOn_monotoneFunc` and
   `antitoneOn_monotoneFunc_Ioc` for `monotoneFunc f a b t = t^(1/b) * (μ(t) + 1)`.
3. **Constant-function equality (`main.tex:263, 308`)**: `hypDistFun_const_one` and
   `monotoneFunc_const_one_eq_one`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

* `monotoneFunc`, `monotoneFunc_def`
* `antitoneOn_monotoneFunc`, `antitoneOn_monotoneFunc_Ioc`
* `hypDistFun_const_one`, `monotoneFunc_const_one_eq_one`

## Source correspondence

* `main.tex` (`arXiv:2203.12349`), Section 2 (lines 257--308):
  - Lines 258--261 (`\label{monotone}`): `monotoneFunc`, `antitoneOn_monotoneFunc`,
    `antitoneOn_monotoneFunc_Ioc`.
  - Lines 277--304 (`\eqref{CS}`, `\eqref{by parts}`, `\eqref{diff}`): Cauchy--Schwarz, Green's
    identity, Poincaré isoperimetric assembly, and monotonicity integration.
  - Lines 263 and 308: `hypDistFun_const_one`, `monotoneFunc_const_one_eq_one`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

namespace Papers.arxiv_2203_12349

/-! ### 1. Winding Identity on Regular Level Curves -/

section WindingIdentity

private lemma windingNumber_eq_of_continuousOn_segment {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : AbsolutelyContinuousOnInterval γ 0 T) (hclosed : γ 0 = γ T)
    {p : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d) (hcont : ContinuousOn p (Icc c d))
    (havoid : ∀ s ∈ Icc c d, p s ∉ γ '' Icc 0 T) :
    TauCeti.Contour.windingNumber γ 0 T (p d) = TauCeti.Contour.windingNumber γ 0 T (p c) := by
  have hsub : p '' Icc c d ⊆ (γ '' uIcc 0 T)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hmem
    rw [uIcc_of_le hT.le] at hmem
    exact havoid s hs hmem
  have hconn := (isPreconnected_Icc.image p hcont).subset_connectedComponentIn
    ⟨c, left_mem_Icc.mpr hcd, rfl⟩ hsub
  exact hγ.windingNumber_eq_of_mem_connectedComponentIn hclosed
    (hconn ⟨d, right_mem_Icc.mpr hcd, rfl⟩)

private lemma exists_shifted_curve_of_mem {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hcd : ContDiff ℝ ∞ γ) (hclosed : γ 0 = γ T) (hper : Function.Periodic γ T)
    (hinj : InjOn γ (Ico 0 T)) {z : ℂ} (hz : z ∈ γ '' Icc 0 T) :
    ∃ (δ : ℝ → ℂ) (s₀ : ℝ),
      ContDiff ℝ ∞ δ ∧ δ 0 = δ T ∧ InjOn δ (Ico 0 T) ∧ δ '' Icc 0 T = γ '' Icc 0 T ∧
      s₀ ∈ Ioo 0 T ∧ δ s₀ = z ∧ deriv δ s₀ = deriv γ (Classical.choose hz) ∧
      (∀ w ∉ γ '' Icc 0 T,
        TauCeti.Contour.windingNumber δ 0 T w = TauCeti.Contour.windingNumber γ 0 T w) := by
  let s_orig := Classical.choose hz
  have hs_mem : s_orig ∈ Icc 0 T := (Classical.choose_spec hz).1
  have hs_eq : γ s_orig = z := (Classical.choose_spec hz).2
  have hper_deriv : ∀ x : ℝ, deriv γ (x + T) = deriv γ x := fun x ↦ by
    have hline : HasDerivAt (fun y : ℝ ↦ y + T) 1 x := by
      simpa using (hasDerivAt_id x).add_const T
    have hc : HasDerivAt (γ ∘ fun y : ℝ ↦ y + T) (deriv γ (x + T)) x :=
      (((hcd.differentiable (by simp) (x + T)).hasDerivAt).scomp
        (g₁ := γ) (h := fun y : ℝ ↦ y + T) x hline).congr_deriv (one_smul _ _)
    have hfun : γ ∘ (fun y : ℝ ↦ y + T) = γ := funext hper
    rw [hfun] at hc
    exact hc.deriv.symm
  by_cases hend : s_orig = 0 ∨ s_orig = T
  · let δ : ℝ → ℂ := fun s ↦ γ (s + T / 2)
    have hδ_cd : ContDiff ℝ ∞ δ := hcd.comp (contDiff_id.add contDiff_const)
    have hδ_closed : δ 0 = δ T := by
      dsimp [δ]; rw [zero_add, add_comm T (T / 2)]; exact (hper (T / 2)).symm
    have hδ_inj : InjOn δ (Ico 0 T) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have hsub1 : ∀ s ∈ Ico 0 T,
          (if s < T / 2 then s + T / 2 else s - T / 2) ∈ Ico 0 T ∧
            γ (if s < T / 2 then s + T / 2 else s - T / 2) = δ s := fun s hs ↦ by
        split_ifs with hslt
        · exact ⟨⟨by linarith [hs.1], by linarith⟩, rfl⟩
        · have hsge : T / 2 ≤ s := le_of_not_gt hslt
          refine ⟨⟨by linarith, by linarith [hs.2]⟩, ?_⟩
          have heqp : (s - T / 2) + T = s + T / 2 := by ring
          dsimp [δ]; rw [← heqp]; exact (hper (s - T / 2)).symm
      obtain ⟨h1_mem, h1_eq⟩ := hsub1 s₁ hs₁
      obtain ⟨h2_mem, h2_eq⟩ := hsub1 s₂ hs₂
      have heq' := hinj h1_mem h2_mem (h1_eq.trans (heq.trans h2_eq.symm))
      split_ifs at heq' with h1 h2 <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
    have hδ_img : δ '' Icc 0 T = γ '' Icc 0 T := by
      ext w; constructor
      · rintro ⟨s, hs, rfl⟩
        by_cases hle : s ≤ T / 2
        · exact ⟨s + T / 2, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
        · have heqp : (s - T / 2) + T = s + T / 2 := by ring
          refine ⟨s - T / 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
          dsimp [δ]; rw [← heqp]; exact (hper (s - T / 2)).symm
      · rintro ⟨s, hs, rfl⟩
        by_cases hge : T / 2 ≤ s
        · exact ⟨s - T / 2, ⟨by linarith, by linarith [hs.2]⟩, by dsimp [δ]; ring_nf⟩
        · have hlt : s < T / 2 := lt_of_not_ge hge
          refine ⟨s + T / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          dsimp [δ]; rw [show (s + T / 2) + T / 2 = s + T by ring]; exact hper s
    have hδ_val : δ (T / 2) = z := by
      dsimp [δ]; rw [add_halves]
      rcases hend with h0 | hT_end
      · rw [← hclosed, ← h0, hs_eq]
      · rw [← hT_end, hs_eq]
    have hder_eq : deriv δ (T / 2) = deriv γ s_orig := by
      have hd_shift : HasDerivAt δ (deriv γ (T / 2 + T / 2)) (T / 2) := by
        have hline : HasDerivAt (fun y : ℝ ↦ y + T / 2) 1 (T / 2) := by
          simpa using (hasDerivAt_id (T / 2)).add_const (T / 2)
        exact (((hcd.differentiable (by simp) (T / 2 + T / 2)).hasDerivAt).scomp
          (g₁ := γ) (h := fun y : ℝ ↦ y + T / 2) (T / 2) hline).congr_deriv (one_smul _ _)
      rw [hd_shift.deriv, add_halves]
      rcases hend with h0 | hT_end
      · rw [h0]; simpa using hper_deriv 0
      · rw [hT_end]
    have hwind : ∀ w ∉ γ '' Icc 0 T,
        TauCeti.Contour.windingNumber δ 0 T w = TauCeti.Contour.windingNumber γ 0 T w := by
      intro w hw
      have hw_δ : w ∉ δ '' uIcc 0 T := by rwa [uIcc_of_le hT.le, hδ_img]
      have hw_γ : w ∉ γ '' uIcc 0 T := by rwa [uIcc_of_le hT.le]
      have hac_δ :=
        ((hδ_cd.contDiffOn (s := uIcc 0 T)).of_le (by simp)).absolutelyContinuousOnInterval
      have hac_γ :=
        ((hcd.contDiffOn (s := uIcc 0 T)).of_le (by simp)).absolutelyContinuousOnInterval
      rw [hac_δ.windingNumber_eq_integral hw_δ, hac_γ.windingNumber_eq_integral hw_γ]
      congr 1
      have hderiv_δ : ∀ s : ℝ, deriv δ s = deriv γ (s + T / 2) := fun s ↦ by
        have hline : HasDerivAt (fun y : ℝ ↦ y + T / 2) 1 s := by
          simpa using (hasDerivAt_id s).add_const (T / 2)
        have hc : HasDerivAt (γ ∘ fun y : ℝ ↦ y + T / 2) (deriv γ (s + T / 2)) s :=
          (((hcd.differentiable (by simp) (s + T / 2)).hasDerivAt).scomp
            (g₁ := γ) (h := fun y : ℝ ↦ y + T / 2) s hline).congr_deriv (one_smul _ _)
        exact hc.deriv
      have hcomp_int :
          ∫ s in (0 : ℝ)..T, (δ s - w)⁻¹ * deriv δ s =
            ∫ s in (0 + T / 2)..(T + T / 2), (γ s - w)⁻¹ * deriv γ s := by
        simp_rw [hderiv_δ]
        exact intervalIntegral.integral_comp_add_right
          (fun s ↦ (γ s - w)⁻¹ * deriv γ s) (T / 2)
      have hper_int : Function.Periodic (fun s : ℝ ↦ (γ s - w)⁻¹ * deriv γ s) T := fun s ↦ by
        dsimp only; rw [hper s, hper_deriv s]
      rw [hcomp_int, zero_add, add_comm T (T / 2)]
      exact (hper_int.intervalIntegral_add_eq (T / 2) 0).trans (by simp)
    exact ⟨δ, T / 2, hδ_cd, hδ_closed, hδ_inj, hδ_img, ⟨half_pos hT, half_lt_self hT⟩,
      hδ_val, hder_eq, hwind⟩
  · push Not at hend
    exact ⟨γ, s_orig, hcd, hclosed, hinj, rfl,
      ⟨lt_of_le_of_ne hs_mem.1 hend.1.symm, lt_of_le_of_ne hs_mem.2 hend.2⟩,
      hs_eq, rfl, fun _ _ ↦ rfl⟩

private lemma exists_regular_nhd_matching_winding {u : ℂ → ℝ} {U A L : Set ℂ} {t : ℝ}
    {n : ℕ} {T : Fin n → ℝ} {γ : Fin n → ℝ → ℂ}
    (hU_open : IsOpen U) (hu_cd : ContDiffOn ℝ ∞ u U)
    (hT_pos : ∀ i, 0 < T i) (hγ_cd : ∀ i, ContDiff ℝ ∞ (γ i))
    (hγ_closed : ∀ i, γ i 0 = γ i (T i)) (hγ_per : ∀ i, Function.Periodic (γ i) (T i))
    (hγ_inj : ∀ i, InjOn (γ i) (Ico 0 (T i)))
    (hγ_speed : ∀ i s, ‖deriv (γ i) s‖ = 1)
    (hγ_norm : ∀ i s, fderiv ℝ u (γ i s) (-Complex.I * deriv (γ i) s) = -‖fderiv ℝ u (γ i s)‖)
    (hγ_mem : ∀ i s, γ i s ∈ U ∧ u (γ i s) = t)
    (hreg : ∀ z ∈ U, u z = t → fderiv ℝ u z ≠ 0)
    (hdisj : Pairwise fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j)))
    (hL_eq : L = {z ∈ U | u z = t})
    (hL_union : L = ⋃ i, γ i '' Icc 0 (T i))
    (hA_eq : A = {z ∈ U | t < u z})
    {z : ℂ} (hz : z ∈ L) :
    ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧
      ∀ w₁ ∈ W ∩ Lᶜ, ∀ w₂ ∈ W ∩ Lᶜ,
        ((∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w₁) -
          A.indicator (fun _ ↦ (1 : ℂ)) w₁) =
        ((∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w₂) -
          A.indicator (fun _ ↦ (1 : ℂ)) w₂) := by
  have hzU0 : z ∈ ⋃ i, γ i '' Icc 0 (T i) := hL_union ▸ hz
  rw [mem_iUnion] at hzU0
  obtain ⟨i₀, hzi₀⟩ := hzU0
  obtain ⟨δ, s₀, hδ_cd, hδ_closed, hδ_inj, hδ_img, hs₀, hδs₀, hder_eq, hwind_eq⟩ :=
    exists_shifted_curve_of_mem (hT_pos i₀) (hγ_cd i₀) (hγ_closed i₀) (hγ_per i₀) (hγ_inj i₀) hzi₀
  have hs_orig_eq : γ i₀ (Classical.choose hzi₀) = z := (Classical.choose_spec hzi₀).2
  have hzU : z ∈ U := hs_orig_eq ▸ (hγ_mem i₀ (Classical.choose hzi₀)).1
  have hzt : u z = t := hs_orig_eq ▸ (hγ_mem i₀ (Classical.choose hzi₀)).2
  have hreg_z : fderiv ℝ u z ≠ 0 := hreg z hzU hzt
  let v : ℂ := deriv δ s₀
  have hv_norm : ‖v‖ = 1 := by dsimp [v]; rw [hder_eq]; exact hγ_speed i₀ _
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  have hderiv_pos : 0 < fderiv ℝ u z (Complex.I * v) := by
    have hneg_v : fderiv ℝ u z (-Complex.I * v) = -‖fderiv ℝ u z‖ := by
      have h1 := hγ_norm i₀ (Classical.choose hzi₀)
      rwa [← hder_eq, hs_orig_eq] at h1
    rw [show Complex.I * v = -(-Complex.I * v) by ring, map_neg, hneg_v, neg_neg]
    exact norm_pos_iff.mpr hreg_z
  have hu_cont_fd : ContinuousOn (fun w ↦ fderiv ℝ u w (Complex.I * v)) U :=
    (hu_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).clm_apply continuousOn_const
  have hnhds_pos : {w ∈ U | 0 < fderiv ℝ u w (Complex.I * v)} ∈ 𝓝 z :=
    (hu_cont_fd.isOpen_inter_preimage hU_open isOpen_Ioi).mem_nhds ⟨hzU, hderiv_pos⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds_pos
  let d₀ : ℝ := r / 4
  have hd₀_pos : 0 < d₀ := by positivity
  let Φ : ℝ → ℝ → ℂ := fun x y ↦ z + x • v + y • (Complex.I * v)
  let φ : ℝ → ℝ → ℝ := fun x y ↦ u (Φ x y) - t
  have hΦ_in_U : ∀ x y : ℝ, |x| < 2 * d₀ → |y| < 2 * d₀ →
      Φ x y ∈ U ∧ 0 < fderiv ℝ u (Φ x y) (Complex.I * v) := fun x y hx hy ↦ by
    have hdist : dist (Φ x y) z < r := by
      rw [dist_eq_norm, show Φ x y - z = x • v + y • (Complex.I * v) by dsimp [Φ]; abel]
      calc ‖x • v + y • (Complex.I * v)‖
          ≤ ‖x • v‖ + ‖y • (Complex.I * v)‖ := norm_add_le _ _
        _ = |x| + |y| := by
            simp only [norm_smul, norm_mul, Real.norm_eq_abs, hv_norm, Complex.norm_I, mul_one]
        _ < 2 * d₀ + 2 * d₀ := add_lt_add hx hy
        _ = r := by dsimp [d₀]; ring
    exact hr_sub hdist
  have hu_diff : DifferentiableOn ℝ u U := hu_cd.differentiableOn (by simp)
  have hφ_mono : ∀ x : ℝ, |x| < 2 * d₀ →
      StrictMonoOn (φ x) (Icc (-d₀) d₀) := fun x hx ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-d₀) d₀) ?_ ?_
    · intro y hy
      have hy2 : |y| < 2 * d₀ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hU_pt := (hΦ_in_U x y hx hy2).1
      have hu_at := ((hu_diff _ hU_pt).differentiableAt (hU_open.mem_nhds hU_pt)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ Φ x s) (Complex.I * v) y := by
        simpa [Φ] using ((hasDerivAt_id y).smul_const (Complex.I * v)).const_add (z + x • v)
      exact ((hu_at.comp_hasDerivAt y hline).sub_const t).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy2 : |y| < 2 * d₀ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hpt := hΦ_in_U x y hx hy2
      have hu_at := ((hu_diff _ hpt.1).differentiableAt (hU_open.mem_nhds hpt.1)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ Φ x s) (Complex.I * v) y := by
        simpa [Φ] using ((hasDerivAt_id y).smul_const (Complex.I * v)).const_add (z + x • v)
      have hderiv_φ : HasDerivAt (φ x) (fderiv ℝ u (Φ x y) (Complex.I * v)) y := by
        simpa [φ] using (hu_at.comp_hasDerivAt y hline).sub_const t
      rw [hderiv_φ.deriv]
      exact hpt.2
  have hφ0_pos : 0 < φ 0 d₀ := by
    have h0 : φ 0 0 = 0 := by dsimp [φ, Φ]; simp [hzt]
    have hlt := hφ_mono 0 (by simp [hd₀_pos]) ⟨by linarith, hd₀_pos.le⟩ ⟨by linarith, le_rfl⟩
      hd₀_pos
    linarith
  have hφ0_neg : φ 0 (-d₀) < 0 := by
    have h0 : φ 0 0 = 0 := by dsimp [φ, Φ]; simp [hzt]
    have hlt := hφ_mono 0 (by simp [hd₀_pos]) ⟨le_rfl, by linarith⟩ ⟨by linarith, hd₀_pos.le⟩
      (by linarith)
    linarith
  have hφ_cont_top : ContinuousAt (fun x : ℝ ↦ φ x d₀) 0 := by
    have hpt := (hΦ_in_U 0 d₀ (by simp [hd₀_pos]) (by rw [abs_of_pos hd₀_pos]; linarith)).1
    have hc_u : ContinuousAt (fun x : ℝ ↦ u (Φ x d₀)) 0 :=
      ContinuousAt.comp (x := 0) ((hu_cd.continuousOn _ hpt).continuousAt (hU_open.mem_nhds hpt))
        (by fun_prop : Continuous fun x : ℝ ↦ Φ x d₀).continuousAt
    exact hc_u.sub continuousAt_const
  have hφ_cont_bot : ContinuousAt (fun x : ℝ ↦ φ x (-d₀)) 0 := by
    have hpt := (hΦ_in_U 0 (-d₀) (by simp [hd₀_pos])
      (by rw [abs_neg, abs_of_pos hd₀_pos]; linarith)).1
    have hc_u : ContinuousAt (fun x : ℝ ↦ u (Φ x (-d₀))) 0 :=
      ContinuousAt.comp (x := 0) ((hu_cd.continuousOn _ hpt).continuousAt (hU_open.mem_nhds hpt))
        (by fun_prop : Continuous fun x : ℝ ↦ Φ x (-d₀)).continuousAt
    exact hc_u.sub continuousAt_const
  obtain ⟨d₁, hd₁_pos, hd₁_prop⟩ := Metric.mem_nhds_iff.mp
    ((hφ_cont_top.eventually (Ioi_mem_nhds hφ0_pos)).and
      (hφ_cont_bot.eventually (Iio_mem_nhds hφ0_neg)))
  let x₀ : ℝ := min d₀ (d₁ / 2)
  have hx₀_pos : 0 < x₀ := lt_min hd₀_pos (half_pos hd₁_pos)
  have hx₀_top : ∀ x : ℝ, |x| < x₀ → 0 < φ x d₀ := fun x hx ↦
    (hd₁_prop (by
      simpa [Real.dist_eq] using
        hx.trans_le ((min_le_right _ _).trans (half_lt_self hd₁_pos).le))).1
  have hx₀_bot : ∀ x : ℝ, |x| < x₀ → φ x (-d₀) < 0 := fun x hx ↦
    (hd₁_prop (by
      simpa [Real.dist_eq] using
        hx.trans_le ((min_le_right _ _).trans (half_lt_self hd₁_pos).le))).2
  let W : Set ℂ := {w : ℂ | |((w - z) / v).re| < x₀ ∧ |((w - z) / v).im| < d₀}
  have hW_open : IsOpen W := by
    have heq : W = (fun w : ℂ ↦ ((w - z) / v).re) ⁻¹' Ioo (-x₀) x₀ ∩
        (fun w : ℂ ↦ ((w - z) / v).im) ⁻¹' Ioo (-d₀) d₀ := by
      ext w; simp [W, abs_lt]
    rw [heq]
    exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hzW : z ∈ W := by simp [W, hx₀_pos, hd₀_pos]
  have hΦ_eq : ∀ w : ℂ, Φ ((w - z) / v).re ((w - z) / v).im = w := fun w ↦ by
    have hreim : ((((w - z) / v).re : ℂ) + (((w - z) / v).im : ℂ) * Complex.I) = (w - z) / v :=
      Complex.re_add_im _
    calc Φ ((w - z) / v).re ((w - z) / v).im
        = z + (((w - z) / v).re : ℂ) * v + (((w - z) / v).im : ℂ) * (Complex.I * v) := by
            simp [Φ, Complex.real_smul]
      _ = z + ((((w - z) / v).re : ℂ) + (((w - z) / v).im : ℂ) * Complex.I) * v := by ring
      _ = z + ((w - z) / v) * v := by rw [hreim]
      _ = w := by rw [div_mul_cancel₀ _ hv_ne, add_sub_cancel]
  have hγ_ac : ∀ i, AbsolutelyContinuousOnInterval (γ i) 0 (T i) := fun i ↦
    ((hγ_cd i).contDiffOn (s := uIcc 0 (T i))).of_le (by simp) |>.absolutelyContinuousOnInterval
  have hL_of_U : ∀ {ξ : ℂ}, ξ ∈ U → u ξ ≠ t → ξ ∉ L := fun hξU hξne hξL ↦ by
    rw [hL_eq] at hξL; exact hξne hξL.2
  have h_not_γ : ∀ {i} {ξ : ℂ}, ξ ∉ L → ξ ∉ γ i '' Icc 0 (T i) := fun {i} _ hL hmem ↦
    hL (hL_union ▸ mem_iUnion.mpr ⟨i, hmem⟩)
  let valTop : ℂ := ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ 0 d₀)
  let valBot : ℂ := ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ 0 (-d₀))
  have htop_eq_bot_add : valTop = valBot + 1 := by
    have hj_eq : ∀ j ≠ i₀,
        TauCeti.Contour.windingNumber (γ j) 0 (T j) (Φ 0 d₀) =
          TauCeti.Contour.windingNumber (γ j) 0 (T j) (Φ 0 (-d₀)) := fun j hj ↦ by
      refine windingNumber_eq_of_continuousOn_segment (hT_pos j) (hγ_ac j) (hγ_closed j)
        (by linarith : -d₀ ≤ d₀) (by fun_prop : Continuous fun s : ℝ ↦ Φ 0 s).continuousOn ?_
      intro s hs hmem
      rcases eq_or_ne s 0 with rfl | hs_ne
      · have h0 : Φ 0 0 = z := by dsimp [Φ]; simp
        rw [h0] at hmem
        have hz_mem_i₀ : z ∈ γ i₀ '' Icc 0 (T i₀) := by
          rw [← hδ_img]; exact ⟨s₀, Ioo_subset_Icc_self hs₀, hδs₀⟩
        exact (hdisj hj).le_bot ⟨hmem, hz_mem_i₀⟩
      · have hs_U := (hΦ_in_U 0 s (by simp [hd₀_pos])
          (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1
        have hne_t : u (Φ 0 s) ≠ t := by
          have h0 : φ 0 0 = 0 := by dsimp [φ, Φ]; simp [hzt]
          rcases lt_or_gt_of_ne hs_ne with hlt | hgt
          · have : φ 0 s < φ 0 0 :=
              hφ_mono 0 (by simp [hd₀_pos]) hs ⟨by linarith, hd₀_pos.le⟩ hlt
            dsimp [φ] at this; linarith
          · have : φ 0 0 < φ 0 s :=
              hφ_mono 0 (by simp [hd₀_pos]) ⟨by linarith, hd₀_pos.le⟩ hs hgt
            dsimp [φ] at this; linarith
        exact h_not_γ (hL_of_U hs_U hne_t) hmem
    have hδ_ac : AbsolutelyContinuousOnInterval δ 0 (T i₀) :=
      ((hδ_cd.contDiffOn (s := uIcc 0 (T i₀))).of_le (by simp)).absolutelyContinuousOnInterval
    have hev_jump := hδ_ac.eventually_windingNumber_add_I_mul_eq_add_one (hT_pos i₀) hδ_closed
      hδ_inj hs₀ ((hδ_cd.differentiable (by simp) s₀).hasDerivAt) hv_ne
    have hpos_const : ∀ h ∈ Ioo 0 d₀,
        TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 h) =
          TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 d₀) := fun h hh ↦ by
      refine (windingNumber_eq_of_continuousOn_segment (hT_pos i₀) (hγ_ac i₀) (hγ_closed i₀)
        hh.2.le (by fun_prop : Continuous fun s : ℝ ↦ Φ 0 s).continuousOn ?_).symm
      intro s hs hmem
      have hs_U := (hΦ_in_U 0 s (by simp [hd₀_pos])
        (abs_lt.mpr ⟨by linarith [hs.1, hh.1], by linarith [hs.2]⟩)).1
      have hgt : 0 < φ 0 s := by
        have h0 : φ 0 0 = 0 := by dsimp [φ, Φ]; simp [hzt]
        have hlt := hφ_mono 0 (by simp [hd₀_pos]) ⟨by linarith, hd₀_pos.le⟩
          ⟨by linarith [hh.1, hs.1], hs.2⟩ (lt_of_lt_of_le hh.1 hs.1)
        linarith
      exact h_not_γ (hL_of_U hs_U (by dsimp [φ] at hgt; linarith)) hmem
    have hneg_const : ∀ h ∈ Ioo 0 d₀,
        TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 (-h)) =
          TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 (-d₀)) := fun h hh ↦ by
      refine windingNumber_eq_of_continuousOn_segment (hT_pos i₀) (hγ_ac i₀) (hγ_closed i₀)
        (by linarith [hh.2] : -d₀ ≤ -h)
        (by fun_prop : Continuous fun s : ℝ ↦ Φ 0 s).continuousOn ?_
      intro s hs hmem
      have hs_U := (hΦ_in_U 0 s (by simp [hd₀_pos])
        (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2, hh.1]⟩)).1
      have hlt : φ 0 s < 0 := by
        have h0 : φ 0 0 = 0 := by dsimp [φ, Φ]; simp [hzt]
        have hlt' := hφ_mono 0 (by simp [hd₀_pos]) ⟨hs.1, by linarith [hh.1, hs.2]⟩
          ⟨by linarith, hd₀_pos.le⟩ (by linarith [hh.1, hs.2])
        linarith
      exact h_not_γ (hL_of_U hs_U (by dsimp [φ] at hlt; linarith)) hmem
    obtain ⟨ε, hε_pos, hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_jump
    let h_pick : ℝ := min (ε / 2) (d₀ / 2)
    have hh_pos : 0 < h_pick := lt_min (half_pos hε_pos) (half_pos hd₀_pos)
    have hh_lt : h_pick < d₀ := (min_le_right _ _).trans_lt (half_lt_self hd₀_pos)
    obtain ⟨hp_avoid, hm_avoid, hj_eq_jump⟩ :=
      hε ⟨hh_pos, (min_le_left _ _).trans_lt (half_lt_self hε_pos)⟩
    have hp_not_γ : z + h_pick • (Complex.I * v) ∉ γ i₀ '' Icc 0 (T i₀) := by
      rwa [← hδ_img, ← uIcc_of_le (hT_pos i₀).le, ← hδs₀]
    have hm_not_γ : z - h_pick • (Complex.I * v) ∉ γ i₀ '' Icc 0 (T i₀) := by
      rwa [← hδ_img, ← uIcc_of_le (hT_pos i₀).le, ← hδs₀]
    have hi₀_eq :
        TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 d₀) =
          TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 (-d₀)) + 1 := by
      rw [← hpos_const h_pick ⟨hh_pos, hh_lt⟩, ← hneg_const h_pick ⟨hh_pos, hh_lt⟩]
      have hΦ_p : Φ 0 h_pick = z + h_pick • (Complex.I * v) := by dsimp [Φ]; simp
      have hΦ_m : Φ 0 (-h_pick) = z - h_pick • (Complex.I * v) := by
        dsimp [Φ]; simp [sub_eq_add_neg]
      rw [hΦ_p, hΦ_m, ← hwind_eq _ hp_not_γ, ← hwind_eq _ hm_not_γ, ← hδs₀]
      exact hj_eq_jump
    have hsplit_top : valTop = TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 d₀) +
        ∑ j ∈ Finset.univ.erase i₀, TauCeti.Contour.windingNumber (γ j) 0 (T j) (Φ 0 d₀) := by
      dsimp [valTop]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hsplit_bot : valBot = TauCeti.Contour.windingNumber (γ i₀) 0 (T i₀) (Φ 0 (-d₀)) +
        ∑ j ∈ Finset.univ.erase i₀, TauCeti.Contour.windingNumber (γ j) 0 (T j) (Φ 0 (-d₀)) := by
      dsimp [valBot]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [hsplit_top, hsplit_bot, hi₀_eq]
    have hsum_er :
        ∑ j ∈ Finset.univ.erase i₀, TauCeti.Contour.windingNumber (γ j) 0 (T j) (Φ 0 d₀) =
          ∑ j ∈ Finset.univ.erase i₀, TauCeti.Contour.windingNumber (γ j) 0 (T j) (Φ 0 (-d₀)) :=
      Finset.sum_congr rfl fun j hj ↦ hj_eq j (Finset.ne_of_mem_erase hj)
    rw [hsum_er]; ring
  have hval : ∀ w ∈ W ∩ Lᶜ,
      ((∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w) -
        A.indicator (fun _ ↦ (1 : ℂ)) w) = valBot := fun w ⟨hwW, hwL⟩ ↦ by
    set x := ((w - z) / v).re
    set y := ((w - z) / v).im
    have hw_xy : Φ x y = w := hΦ_eq w
    have hx_lt : |x| < x₀ := hwW.1
    have hy_lt : |y| < d₀ := hwW.2
    have hx2 : |x| < 2 * d₀ := by linarith [min_le_left d₀ (d₁ / 2)]
    have hy2 : |y| < 2 * d₀ := by linarith
    have hwU : w ∈ U := hw_xy ▸ (hΦ_in_U x y hx2 hy2).1
    have hw_ne_t : u w ≠ t := fun hwt ↦ hwL (hL_eq ▸ ⟨hwU, hwt⟩)
    by_cases hwA : w ∈ A
    · have hφ_pos : 0 < φ x y := by
        dsimp [φ]; rw [hw_xy, hA_eq] at *; linarith [hwA.2]
      have hseg_sum :
          ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w = valTop := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvert : TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ x d₀) =
            TauCeti.Contour.windingNumber (γ i) 0 (T i) w := by
          rw [← hw_xy]
          refine windingNumber_eq_of_continuousOn_segment (hT_pos i) (hγ_ac i) (hγ_closed i)
            (abs_lt.mp hy_lt).2.le (by fun_prop : Continuous fun s : ℝ ↦ Φ x s).continuousOn ?_
          intro s hs hmem
          have hs_U := (hΦ_in_U x s hx2
            (abs_lt.mpr ⟨by linarith [(abs_lt.mp hy_lt).1, hs.1], by linarith [hs.2]⟩)).1
          have hgt : 0 < φ x s := hφ_pos.trans_le ((hφ_mono x hx2).monotoneOn
            ⟨(abs_lt.mp hy_lt).1.le, (abs_lt.mp hy_lt).2.le⟩
            ⟨(abs_lt.mp hy_lt).1.le.trans hs.1, hs.2⟩ hs.1)
          exact h_not_γ (hL_of_U hs_U (by dsimp [φ] at hgt; linarith)) hmem
        have hhoriz : TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ x d₀) =
            TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ 0 d₀) := by
          have hav : ∀ ξ ∈ Icc (min x 0) (max x 0), Φ ξ d₀ ∉ γ i '' Icc 0 (T i) := by
            intro ξ hξ hmem
            have hξ_lt : |ξ| < x₀ := by
              rw [abs_lt] at hx_lt ⊢
              rcases le_total x 0 with hle | hge
              · rw [min_eq_left hle, max_eq_right hle] at hξ
                exact ⟨hx_lt.1.trans_le hξ.1, hξ.2.trans_lt hx₀_pos⟩
              · rw [min_eq_right hge, max_eq_left hge] at hξ
                exact ⟨(neg_lt_zero.mpr hx₀_pos).trans_le hξ.1, hξ.2.trans_lt hx_lt.2⟩
            have hξ2 : |ξ| < 2 * d₀ := by linarith [min_le_left d₀ (d₁ / 2)]
            have hξ_U := (hΦ_in_U ξ d₀ hξ2 (by rw [abs_of_pos hd₀_pos]; linarith)).1
            have hgt : 0 < φ ξ d₀ := hx₀_top ξ hξ_lt
            exact h_not_γ (hL_of_U hξ_U (by dsimp [φ] at hgt; linarith)) hmem
          have hseg := windingNumber_eq_of_continuousOn_segment (hT_pos i) (hγ_ac i) (hγ_closed i)
            (min_le_max : min x 0 ≤ max x 0)
            (by fun_prop : Continuous fun ξ : ℝ ↦ Φ ξ d₀).continuousOn hav
          rcases le_total x 0 with hle | hge
          · simpa [min_eq_left hle, max_eq_right hle] using hseg.symm
          · simpa [min_eq_right hge, max_eq_left hge] using hseg
        rw [← hvert, hhoriz]
      rw [hseg_sum, indicator_of_mem hwA, htop_eq_bot_add]; ring
    · have hlt_t : u w < t := by
        rw [hA_eq] at hwA; exact lt_of_le_of_ne (not_lt.mp fun hgt ↦ hwA ⟨hwU, hgt⟩) hw_ne_t
      have hφ_neg : φ x y < 0 := by dsimp [φ]; rw [hw_xy]; linarith
      have hseg_sum :
          ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w = valBot := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvert : TauCeti.Contour.windingNumber (γ i) 0 (T i) w =
            TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ x (-d₀)) := by
          rw [← hw_xy]
          refine windingNumber_eq_of_continuousOn_segment (hT_pos i) (hγ_ac i) (hγ_closed i)
            (abs_lt.mp hy_lt).1.le (by fun_prop : Continuous fun s : ℝ ↦ Φ x s).continuousOn ?_
          intro s hs hmem
          have hs_U := (hΦ_in_U x s hx2
            (abs_lt.mpr ⟨by linarith [hs.1], by linarith [(abs_lt.mp hy_lt).2, hs.2]⟩)).1
          have hlt : φ x s < 0 := ((hφ_mono x hx2).monotoneOn
            ⟨hs.1, hs.2.trans (abs_lt.mp hy_lt).2.le⟩
            ⟨(abs_lt.mp hy_lt).1.le, (abs_lt.mp hy_lt).2.le⟩ hs.2).trans_lt hφ_neg
          exact h_not_γ (hL_of_U hs_U (by dsimp [φ] at hlt; linarith)) hmem
        have hhoriz : TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ x (-d₀)) =
            TauCeti.Contour.windingNumber (γ i) 0 (T i) (Φ 0 (-d₀)) := by
          have hav : ∀ ξ ∈ Icc (min x 0) (max x 0), Φ ξ (-d₀) ∉ γ i '' Icc 0 (T i) := by
            intro ξ hξ hmem
            have hξ_lt : |ξ| < x₀ := by
              rw [abs_lt] at hx_lt ⊢
              rcases le_total x 0 with hle | hge
              · rw [min_eq_left hle, max_eq_right hle] at hξ
                exact ⟨hx_lt.1.trans_le hξ.1, hξ.2.trans_lt hx₀_pos⟩
              · rw [min_eq_right hge, max_eq_left hge] at hξ
                exact ⟨(neg_lt_zero.mpr hx₀_pos).trans_le hξ.1, hξ.2.trans_lt hx_lt.2⟩
            have hξ2 : |ξ| < 2 * d₀ := by linarith [min_le_left d₀ (d₁ / 2)]
            have hξ_U := (hΦ_in_U ξ (-d₀) hξ2 (by rw [abs_neg, abs_of_pos hd₀_pos]; linarith)).1
            have hlt : φ ξ (-d₀) < 0 := hx₀_bot ξ hξ_lt
            exact h_not_γ (hL_of_U hξ_U (by dsimp [φ] at hlt; linarith)) hmem
          have hseg := windingNumber_eq_of_continuousOn_segment (hT_pos i) (hγ_ac i) (hγ_closed i)
            (min_le_max : min x 0 ≤ max x 0)
            (by fun_prop : Continuous fun ξ : ℝ ↦ Φ ξ (-d₀)).continuousOn hav
          rcases le_total x 0 with hle | hge
          · simpa [min_eq_left hle, max_eq_right hle] using hseg.symm
          · simpa [min_eq_right hge, max_eq_left hge] using hseg
        rw [hvert, hhoriz]
      rw [hseg_sum, indicator_of_notMem hwA, sub_zero]
  exact ⟨W, hW_open, hzW, fun w₁ hw₁ w₂ hw₂ ↦ (hval w₁ hw₁).trans (hval w₂ hw₂).symm⟩

private lemma sum_windingNumber_eq_indicator {f : ℂ → ℂ} {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (ht : 0 < t)
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε)
    {n : ℕ} {T : Fin n → ℝ} {γ : Fin n → ℝ → ℂ}
    (hT_pos : ∀ i, 0 < T i) (hγ_cd : ∀ i, ContDiff ℝ ∞ (γ i))
    (hγ_closed : ∀ i, γ i 0 = γ i (T i)) (hγ_per : ∀ i, Function.Periodic (γ i) (T i))
    (hγ_inj : ∀ i, InjOn (γ i) (Ico 0 (T i)))
    (hγ_speed : ∀ i s, ‖deriv (γ i) s‖ = 1)
    (hγ_norm : ∀ i s,
      fderiv ℝ (superlevelWeight f a b) (γ i s) (-Complex.I * deriv (γ i) s) =
        -‖fderiv ℝ (superlevelWeight f a b) (γ i s)‖)
    (hγ_mem : ∀ i s,
      γ i s ∈ {z ∈ ball (0 : ℂ) 1 | t / 2 < superlevelWeight f a b z} ∧
        superlevelWeight f a b (γ i s) = t)
    (hdisj : Pairwise fun i j ↦ Disjoint (γ i '' Icc 0 (T i)) (γ j '' Icc 0 (T j)))
    (hL_union : {z ∈ ball (0 : ℂ) 1 | t / 2 < superlevelWeight f a b z ∧
      superlevelWeight f a b z = t} = ⋃ i, γ i '' Icc 0 (T i))
    (hreg : ∀ z ∈ {z ∈ ball (0 : ℂ) 1 | t / 2 < superlevelWeight f a b z},
      superlevelWeight f a b z = t → fderiv ℝ (superlevelWeight f a b) z ≠ 0) :
    ∀ w ∉ {z ∈ ball (0 : ℂ) 1 | superlevelWeight f a b z = t},
      ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w =
        (superlevelSet f a b t).indicator (fun _ ↦ (1 : ℂ)) w := by
  let u := superlevelWeight f a b
  let U : Set ℂ := {z ∈ ball (0 : ℂ) 1 | t / 2 < u z}
  let L : Set ℂ := {z ∈ ball (0 : ℂ) 1 | u z = t}
  let A : Set ℂ := superlevelSet f a b t
  have hU_open : IsOpen U := isOpen_ball_inter_gt ha hf
  have hu_cd : ContDiffOn ℝ ∞ u U := contDiffOn_superlevelWeight_of_pos ha (half_pos ht) hf
  have hL_eqU : L = {z ∈ U | u z = t} := by
    ext z; simp only [L, U, mem_ofPred_eq, and_assoc]; constructor
    · rintro ⟨hzb, hzt⟩; exact ⟨hzb, by rw [hzt]; exact half_lt_self ht, hzt⟩
    · rintro ⟨hzb, _, hzt⟩; exact ⟨hzb, hzt⟩
  have hL_eqUnion : L = ⋃ i, γ i '' Icc 0 (T i) := by
    rw [hL_eqU, ← hL_union]; ext z; simp [U, u, and_assoc]
  have hA_eqU : A = {z ∈ U | t < u z} := by
    ext z; simp only [A, superlevelSet_def, U, mem_ofPred_eq, and_assoc]; constructor
    · rintro ⟨hzb, hzt⟩; exact ⟨hzb, (half_lt_self ht).trans hzt, hzt⟩
    · rintro ⟨hzb, _, hzt⟩; exact ⟨hzb, hzt⟩
  have hL_vol : volume L = 0 := volume_levelSet_eq_zero ha hb hf ht hdecay
  have hL_closed : IsClosed L := (isCompact_levelSet_of_decay ha hb.le hf ht hdecay).isClosed
  have hA_open : IsOpen A := isOpen_superlevelSet ha hb.le hf t
  have hLA_open : IsOpen (Lᶜ \ A) := by
    have hge : Lᶜ \ A = {z ∈ ball (0 : ℂ) 1 | t ≤ u z}ᶜ := by
      ext z; simp only [Set.mem_sdiff, mem_compl_iff, mem_ofPred_eq, L, A, superlevelSet_def, u]
      constructor
      · rintro ⟨h1, h2⟩ ⟨hzb, hle⟩
        rcases hle.eq_or_lt with h | h
        · exact h1 ⟨hzb, h.symm⟩
        · exact h2 ⟨hzb, h⟩
      · intro h; exact ⟨fun hz ↦ h ⟨hz.1, hz.2.ge⟩, fun hz ↦ h ⟨hz.1, hz.2.le⟩⟩
    rw [hge]
    exact (isCompact_ge_levelSet_of_decay ha hb.le hf ht hdecay).isClosed.isOpen_compl
  have hγ_ac : ∀ i, AbsolutelyContinuousOnInterval (γ i) 0 (T i) := fun i ↦
    ((hγ_cd i).contDiffOn (s := uIcc 0 (T i))).of_le (by simp) |>.absolutelyContinuousOnInterval
  let W_tot : ℂ → ℂ := fun w ↦
    (∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w) - A.indicator (fun _ ↦ (1 : ℂ)) w
  let S₀ : Set ℂ := {z : ℂ | ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V ∩ Lᶜ, W_tot w = 0}
  have hS₀_open : IsOpen S₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨V, hV_open, hzV, hV_val⟩
    exact mem_of_superset (hV_open.mem_nhds hzV) fun w hw ↦ ⟨V, hV_open, hw, hV_val⟩
  have hS₀_closed : IsClosed S₀ := by
    rw [← closure_subset_iff_isClosed]
    intro z hz_clos
    by_cases hzL : z ∈ L
    · obtain ⟨V, hV_open, hzV, hV_const⟩ := exists_regular_nhd_matching_winding
        hU_open hu_cd hT_pos hγ_cd hγ_closed hγ_per hγ_inj hγ_speed hγ_norm hγ_mem hreg
        hdisj hL_eqU hL_eqUnion hA_eqU hzL
      obtain ⟨y, hyV, ⟨Vy, hVy_open, hyVy, hVy_zero⟩⟩ :=
        mem_closure_iff.mp hz_clos V hV_open hzV
      have hne_open : IsOpen (V ∩ Vy) := hV_open.inter hVy_open
      have hpos_vol : 0 < volume (V ∩ Vy) := hne_open.measure_pos volume ⟨y, hyV, hyVy⟩
      have hnot_sub : ¬ (V ∩ Vy ⊆ L) := fun hsub ↦
        hpos_vol.ne' (measure_mono_null hsub hL_vol)
      obtain ⟨x, ⟨hxV, hxVy⟩, hxL⟩ := not_subset.mp hnot_sub
      refine ⟨V, hV_open, hzV, fun w hw ↦ ?_⟩
      exact (hV_const w hw x ⟨hxV, hxL⟩).trans (hVy_zero x ⟨hxVy, hxL⟩)
    · have hev_sum : ∀ᶠ w in 𝓝 z,
          ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w =
            ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) z := by
        have hev_i : ∀ i, ∀ᶠ w in 𝓝 z,
            TauCeti.Contour.windingNumber (γ i) 0 (T i) w =
              TauCeti.Contour.windingNumber (γ i) 0 (T i) z := fun i ↦ by
          have hz_not_i : z ∉ γ i '' uIcc 0 (T i) := fun h ↦ by
            rw [uIcc_of_le (hT_pos i).le] at h
            exact hzL (hL_eqUnion ▸ mem_iUnion.mpr ⟨i, h⟩)
          have hlc := (hγ_ac i).isLocallyConstant_windingNumber (hγ_closed i)
          have hK_open : IsOpen (γ i '' uIcc 0 (T i))ᶜ :=
            (isCompact_uIcc.image_of_continuousOn (hγ_ac i).continuousOn).isClosed.isOpen_compl
          obtain ⟨O, hO_open, hzO, hO_eq⟩ := hlc.exists_open ⟨z, hz_not_i⟩
          have hO_ℂ : IsOpen (Subtype.val '' O) := hK_open.isOpenMap_subtype_val O hO_open
          filter_upwards [hO_ℂ.mem_nhds ⟨⟨z, hz_not_i⟩, hzO, rfl⟩] with w hw
          rcases hw with ⟨⟨w', hw'⟩, hwO, rfl⟩
          exact hO_eq ⟨w', hw'⟩ hwO
        filter_upwards [eventually_all.mpr hev_i] with w hw
        exact Finset.sum_congr rfl fun i _ ↦ hw i
      have hev_ind : ∀ᶠ w in 𝓝 z,
          A.indicator (fun _ ↦ (1 : ℂ)) w = A.indicator (fun _ ↦ (1 : ℂ)) z := by
        by_cases hzA : z ∈ A
        · filter_upwards [hA_open.mem_nhds hzA] with w hw
          rw [indicator_of_mem hw, indicator_of_mem hzA]
        · filter_upwards [hLA_open.mem_nhds ⟨hzL, hzA⟩] with w hw
          rw [indicator_of_notMem hw.2, indicator_of_notMem hzA]
      have hev_eq : ∀ᶠ w in 𝓝 z, W_tot w = W_tot z := by
        filter_upwards [hev_sum, hev_ind] with w h1 h2; dsimp [W_tot]; rw [h1, h2]
      obtain ⟨V, hV_sub, hV_open, hzV⟩ :=
        _root_.mem_nhds_iff.mp (hev_eq.and (hL_closed.isOpen_compl.mem_nhds hzL))
      obtain ⟨y, hyV, ⟨Vy, _, hyVy, hVy_zero⟩⟩ := mem_closure_iff.mp hz_clos V hV_open hzV
      have hy_zero : W_tot y = 0 := hVy_zero y ⟨hyVy, (hV_sub hyV).2⟩
      have hz_zero : W_tot z = 0 := (hV_sub hyV).1.symm.trans hy_zero
      refine ⟨V, hV_open, hzV, fun w hw ↦ (hV_sub hw.1).1.trans hz_zero⟩
  have h2_mem : (2 : ℂ) ∈ S₀ := by
    refine ⟨(closedBall (0 : ℂ) 1)ᶜ, isClosed_closedBall.isOpen_compl, ?_, ?_⟩
    · simp [mem_compl_iff, mem_closedBall]
    · intro w ⟨hw_out, _⟩
      have hwA : w ∉ A := fun hwA ↦
        hw_out (ball_subset_closedBall hwA.1)
      have hsum0 : ∑ i, TauCeti.Contour.windingNumber (γ i) 0 (T i) w = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        refine (hγ_ac i).windingNumber_eq_zero_of_notMem_filledHull (hγ_closed i) ?_
        intro hw_hull
        have hsub_cb : γ i '' uIcc 0 (T i) ⊆ closedBall (0 : ℂ) 1 := by
          rintro _ ⟨s, _, rfl⟩
          exact ball_subset_closedBall (hγ_mem i s).1.1
        have hfilled_sub :
            TauCeti.filledHull (γ i '' uIcc 0 (T i)) ⊆ closedBall (0 : ℂ) 1 :=
          (TauCeti.filledHull_subset_closedConvexHull
              (⟨γ i 0, ⟨0, left_mem_uIcc, rfl⟩⟩ : (γ i '' uIcc 0 (T i)).Nonempty)).trans
            (closedConvexHull_min hsub_cb (convex_closedBall 0 1) isClosed_closedBall)
        exact hw_out (hfilled_sub hw_hull)
      dsimp [W_tot]; rw [hsum0, indicator_of_notMem hwA, sub_zero]
  have hS₀_univ : S₀ = univ := IsClopen.eq_univ ⟨hS₀_closed, hS₀_open⟩ ⟨2, h2_mem⟩
  intro w hwL
  have hwS₀ : w ∈ S₀ := hS₀_univ ▸ mem_univ w
  obtain ⟨V, _, hwV, hV_zero⟩ := hwS₀
  exact sub_eq_zero.mp (hV_zero w ⟨hwV, hwL⟩)

end WindingIdentity

/-! ### 2. Cauchy--Schwarz, Differential Inequality, and Theorem 2.1 (`\label{monotone}`) -/

section Monotonicity

private lemma sq_sum_integral_sqrt_mul_le {n : ℕ} {T : Fin n → ℝ} (hT : ∀ i, 0 ≤ T i)
    {g h : Fin n → ℝ → ℝ}
    (hg_cont : ∀ i, ContinuousOn (g i) (Icc 0 (T i)))
    (hh_cont : ∀ i, ContinuousOn (h i) (Icc 0 (T i)))
    (hg_nn : ∀ i, ∀ s ∈ Icc 0 (T i), 0 ≤ g i s)
    (hh_nn : ∀ i, ∀ s ∈ Icc 0 (T i), 0 ≤ h i s)
    (hB_pos : 0 < ∑ i, ∫ s in (0 : ℝ)..(T i), h i s) :
    (∑ i, ∫ s in (0 : ℝ)..(T i), Real.sqrt (g i s * h i s)) ^ 2 ≤
      (∑ i, ∫ s in (0 : ℝ)..(T i), g i s) * (∑ i, ∫ s in (0 : ℝ)..(T i), h i s) := by
  let A₀ : ℝ := ∑ i, ∫ s in (0 : ℝ)..(T i), g i s
  let B : ℝ := ∑ i, ∫ s in (0 : ℝ)..(T i), h i s
  let C : ℝ := ∑ i, ∫ s in (0 : ℝ)..(T i), Real.sqrt (g i s * h i s)
  have hint_g : ∀ i, IntervalIntegrable (g i) volume 0 (T i) := fun i ↦
    (hg_cont i).intervalIntegrable_of_Icc (hT i)
  have hint_h : ∀ i, IntervalIntegrable (h i) volume 0 (T i) := fun i ↦
    (hh_cont i).intervalIntegrable_of_Icc (hT i)
  have hint_s : ∀ i, IntervalIntegrable (fun s ↦ Real.sqrt (g i s * h i s)) volume 0 (T i) :=
    fun i ↦ (((hg_cont i).mul (hh_cont i)).sqrt).intervalIntegrable_of_Icc (hT i)
  have hterm_nn : ∀ i, 0 ≤
      B ^ 2 * (∫ s in (0 : ℝ)..(T i), g i s) -
      2 * B * C * (∫ s in (0 : ℝ)..(T i), Real.sqrt (g i s * h i s)) +
      C ^ 2 * (∫ s in (0 : ℝ)..(T i), h i s) := fun i ↦ by
    let q : ℝ → ℝ := fun s ↦ (B * Real.sqrt (g i s) - C * Real.sqrt (h i s)) ^ 2
    have hq_nn : 0 ≤ ∫ s in (0 : ℝ)..(T i), q s :=
      intervalIntegral.integral_nonneg (hT i) fun s _ ↦ sq_nonneg _
    have hq_eq : ∀ s ∈ Icc 0 (T i), q s =
        B ^ 2 * g i s - 2 * B * C * Real.sqrt (g i s * h i s) + C ^ 2 * h i s := fun s hs ↦ by
      dsimp [q]
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (hg_nn i s hs), Real.sq_sqrt (hh_nn i s hs),
        Real.sqrt_mul (hg_nn i s hs)]
      ring
    have hq_int : ∫ s in (0 : ℝ)..(T i), q s =
        ∫ s in (0 : ℝ)..(T i),
          (B ^ 2 * g i s - 2 * B * C * Real.sqrt (g i s * h i s) + C ^ 2 * h i s) :=
      intervalIntegral.integral_congr fun s hs ↦ hq_eq s (by rwa [uIcc_of_le (hT i)] at hs)
    rw [hq_int, intervalIntegral.integral_add
        (((hint_g i).const_mul _).sub ((hint_s i).const_mul _)) ((hint_h i).const_mul _),
      intervalIntegral.integral_sub ((hint_g i).const_mul _) ((hint_s i).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hq_nn
    exact hq_nn
  have hsum_nn : 0 ≤ B ^ 2 * A₀ - 2 * B * C ^ 2 + C ^ 2 * B := by
    have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm_nn i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    change 0 ≤ B ^ 2 * A₀ - 2 * B * C * C + C ^ 2 * B at hs
    linarith
  have hfac : B * (B * A₀ - C ^ 2) = B ^ 2 * A₀ - 2 * B * C ^ 2 + C ^ 2 * B := by ring
  rw [← hfac] at hsum_nn
  have hnonneg : 0 ≤ B * A₀ - C ^ 2 := nonneg_of_mul_nonneg_right hsum_nn hB_pos
  change C ^ 2 ≤ A₀ * B
  linarith

private lemma ae_deriv_hypDistFun_ineq {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 (sSup (superlevelWeight f a b '' ball (0 : ℂ) 1)) →
      (1 + hypDistFun f a b t) / (b * t) ≤ -deriv (hypDistFun f a b) t := by
  let u := superlevelWeight f a b
  let t₀ := sSup (u '' ball (0 : ℂ) 1)
  let U₀ : Set ℂ := {z ∈ ball (0 : ℂ) 1 | 0 < u z}
  let h : ℂ → ℝ := (ball (0 : ℂ) 1).indicator u
  have hsard : volume (u '' {z ∈ U₀ | fderiv ℝ u z = 0}) = 0 := by
    refine TauCeti.addHaar_image_eq_zero_of_fderiv_eq_zero volume (n := ∞) (k := 2)
      (fun z hz ↦ ?_) (by simp) ?_ (fun _ hz ↦ hz.2)
    · have hU₀z : z ∈ U₀ := hz.1
      have hopen : IsOpen {w ∈ ball (0 : ℂ) 1 | u z / 2 < u w} :=
        isOpen_ball_inter_gt ha hf
      exact (contDiffOn_superlevelWeight_of_pos ha (half_pos hU₀z.2) hf z
        ⟨hU₀z.1, half_lt_self hU₀z.2⟩).contDiffAt
        (hopen.mem_nhds ⟨hU₀z.1, half_lt_self hU₀z.2⟩)
    · rw [Complex.finrank_real_complex, Module.finrank_self ℝ]
  have hreg_ae : ∀ᵐ t : ℝ, t ∉ u '' {z ∈ U₀ | fderiv ℝ u z = 0} := by
    rw [ae_iff]; convert hsard using 2; ext t; simp [and_assoc]
  have hfin : ∀ s, 0 < s → hypMeasure {z | s < h z} ≠ ⊤ := fun s hs ↦ by
    have heq : {z | s < h z} = superlevelSet f a b s := by
      rw [superlevelSet_def]
      ext z; simp only [mem_ofPred_eq]; dsimp only [h, u]
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, not_lt.mpr hs.le]
    rw [heq]
    exact hypMeasure_superlevelSet_ne_top_of_decay hs hdecay
  have hcoarea := ae_hyp_levelIntegral_le_ofReal_neg_deriv hfin
  filter_upwards [hreg_ae, hcoarea] with t ht_reg ht_coarea ⟨ht_pos, ht_lt⟩
  have ht_co := ht_coarea ht_pos
  have hU_open : IsOpen {z ∈ ball (0 : ℂ) 1 | t / 2 < u z} := isOpen_ball_inter_gt ha hf
  have hu_cd := contDiffOn_superlevelWeight_of_pos (b := b) ha (half_pos ht_pos) hf
  have hL_cpt : IsCompact {z ∈ {z ∈ ball (0 : ℂ) 1 | t / 2 < u z} | u z = t} := by
    have heq : {z ∈ {z ∈ ball (0 : ℂ) 1 | t / 2 < u z} | u z = t} =
        {z ∈ ball (0 : ℂ) 1 | u z = t} := by
      ext z; simp only [mem_ofPred_eq, and_assoc]; constructor
      · rintro ⟨hzb, _, hzt⟩; exact ⟨hzb, hzt⟩
      · rintro ⟨hzb, hzt⟩; exact ⟨hzb, by rw [hzt]; exact half_lt_self ht_pos, hzt⟩
    rw [heq]
    exact isCompact_levelSet_of_decay ha hb.le hf ht_pos hdecay
  have hreg_t : ∀ z ∈ {z ∈ ball (0 : ℂ) 1 | t / 2 < u z}, u z = t → fderiv ℝ u z ≠ 0 :=
    fun z hz hzt hfd ↦ ht_reg ⟨z, ⟨⟨hz.1, hzt ▸ ht_pos⟩, hfd⟩, hzt⟩
  obtain ⟨n, T, γ, hT_pos, hγ_cd, hγ_closed, hγ_per, hγ_inj, hγ_speed, _, hγ_norm, hγ_mem,
      hdisj, hL_union, _, hL_int⟩ :=
    exists_regularLevel_curvesOn hU_open hu_cd hL_cpt hreg_t
  have hwind := sum_windingNumber_eq_indicator ha hb hf ht_pos hdecay hT_pos hγ_cd hγ_closed
    hγ_per hγ_inj hγ_speed hγ_norm hγ_mem hdisj
    (by rw [← hL_union]; ext z; simp [u, and_assoc]) hreg_t
  -- (a) Lower bound on `μ(t)` and Poincaré isoperimetric inequality
  have hμ_pos : 0 < hypDistFun f a b t :=
    hypDistFun_pos_of_lt_sSup ha hb.le hf hdecay ht_pos ht_lt
  have hγ_ac : ∀ i, AbsolutelyContinuousOnInterval (γ i) 0 (T i) := fun i ↦
    ((hγ_cd i).contDiffOn (s := uIcc 0 (T i))).of_le (by simp) |>.absolutelyContinuousOnInterval
  have hA_sub : superlevelSet f a b t ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)),
      TauCeti.filledHull (γ i '' uIcc 0 (T i)) \ (γ i '' uIcc 0 (T i)) := by
    intro w hw
    have hw_not_L : w ∉ {z ∈ ball (0 : ℂ) 1 | u z = t} := fun hwL ↦ hw.2.ne' hwL.2
    have hsum1 := hwind w hw_not_L
    rw [indicator_of_mem hw] at hsum1
    have hex : ∃ i : Fin n, TauCeti.Contour.windingNumber (γ i) 0 (T i) w ≠ 0 := by
      by_contra! hall
      simp [hall] at hsum1
    obtain ⟨i, hi⟩ := hex
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_, ?_⟩
    · by_contra hnot
      exact hi ((hγ_ac i).windingNumber_eq_zero_of_notMem_filledHull (hγ_closed i) hnot)
    · intro hmem
      rw [uIcc_of_le (hT_pos i).le] at hmem
      obtain ⟨s, _, rfl⟩ := hmem
      exact hw_not_L ⟨(hγ_mem i s).1.1, (hγ_mem i s).2⟩
  have hisop := Complex.poincare_isoperimetric_disc_of_subset_iUnion Finset.univ (κ := 4 * Real.pi)
    (by positivity) (fun i _ ↦ hT_pos i) (fun i _ ↦ hγ_ac i) (fun i _ ↦ hγ_closed i)
    (fun i _ ↦ hγ_inj i) (fun i _ s _ ↦ (hγ_mem i s).1.1) hA_sub
  let L_h : ℝ := ∑ i : Fin n, Complex.poincareLength (4 * Real.pi) (γ i) 0 (T i)
  have hisop' :
      4 * Real.pi * hypDistFun f a b t + 4 * Real.pi * hypDistFun f a b t ^ 2 ≤ L_h ^ 2 := by
    simpa [hypDistFun_def, superlevelSet_def, hypMeasure_def, measureReal_def, L_h] using hisop
  have hLh_eq : L_h =
      ∑ i : Fin n, ∫ s in (0 : ℝ)..(T i),
        Real.sqrt (1 / (Real.pi * (1 - ‖γ i s‖ ^ 2) ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.poincareLength_eq_intervalIntegral (4 * Real.pi) (γ i) (hT_pos i).le]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h1s : 0 < 1 - ‖γ i s‖ ^ 2 := by
      nlinarith [_root_.norm_nonneg (γ i s), mem_ball_zero_iff.mp (hγ_mem i s).1.1]
    have h4pi : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    rw [hγ_speed i s, mul_one, h4pi, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq h1s.le]
    field_simp
  -- (b) Coarea bound: `I₁ ≤ -deriv μ t`
  have hderiv_nonneg : 0 ≤ -deriv (hypDistFun f a b) t := by
    by_cases hdiff : DifferentiableAt ℝ (hypDistFun f a b) t
    · have hanti := antitoneOn_hypDistFun hdecay
      have hm : MonotoneOn (-hypDistFun f a b) (Ioi 0) := hanti.neg
      have hdw := hm.derivWithin_nonneg (x := t)
      rw [derivWithin_of_isOpen isOpen_Ioi ht_pos] at hdw
      simpa using hdw
    · rw [deriv_zero_of_not_differentiableAt hdiff, neg_zero]
  have hfderiv_h_eq : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ h z = fderiv ℝ u z := fun z hz ↦ by
    have hev : h =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ; exact indicator_of_mem hζ u
    exact hev.fderiv_eq
  have hfib_eq : {z | fderiv ℝ h z ≠ 0} ∩ h ⁻¹' {t} =
      {z ∈ {z ∈ ball (0 : ℂ) 1 | t / 2 < u z} | u z = t} := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hfd, hhz⟩
      have hzb : z ∈ ball (0 : ℂ) 1 := by
        by_contra hnot
        have : h z = 0 := indicator_of_notMem hnot u
        linarith
      have huz : u z = t := by dsimp [h] at hhz; rwa [indicator_of_mem hzb u] at hhz
      exact ⟨⟨hzb, by rw [huz]; exact half_lt_self ht_pos⟩, huz⟩
    · rintro ⟨⟨hzb, ht2⟩, huz⟩
      refine ⟨?_, ?_⟩
      · rw [hfderiv_h_eq z hzb]; exact hreg_t z ⟨hzb, ht2⟩ huz
      · dsimp [h]; rw [indicator_of_mem hzb u, huz]
  have hderiv_μ_eq : deriv (fun s ↦ hypMeasure.real {z | s < h z}) t =
      deriv (hypDistFun f a b) t := by
    have hev : (fun s ↦ hypMeasure.real {z | s < h z}) =ᶠ[𝓝 t] hypDistFun f a b := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
      rw [hypDistFun_def, superlevelSet_def]
      congr 1; ext z; simp only [mem_ofPred_eq]; dsimp only [h, u]
      by_cases hzb : z ∈ ball (0 : ℂ) 1
      · simp [hzb]
      · simp [hzb, not_lt.mpr (le_of_lt hs)]
    exact hev.deriv_eq
  let g₁ : Fin n → ℝ → ℝ := fun i s ↦
    (Real.pi * (1 - ‖γ i s‖ ^ 2) ^ 2)⁻¹ * ‖fderiv ℝ u (γ i s)‖⁻¹
  have hg₁_cont : ∀ i, ContinuousOn (g₁ i) (Icc 0 (T i)) := fun i ↦ by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.inv₀ (continuousOn_const.mul ((continuousOn_const.sub
        ((hγ_cd i).continuous.continuousOn.norm.pow 2)).pow 2)) fun s _ ↦ ?_
      have h1s : 0 < 1 - ‖γ i s‖ ^ 2 := by
        nlinarith [_root_.norm_nonneg (γ i s), mem_ball_zero_iff.mp (hγ_mem i s).1.1]
      exact mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 2 h1s.ne')
    · refine ContinuousOn.inv₀ ?_ fun s _ ↦ ?_
      · exact ((hu_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).comp
          (hγ_cd i).continuous.continuousOn fun s _ ↦ (hγ_mem i s).1).norm
      · exact norm_ne_zero_iff.mpr (hreg_t (γ i s) (hγ_mem i s).1 (hγ_mem i s).2)
  have hg₁_nn : ∀ i, ∀ s ∈ Icc 0 (T i), 0 ≤ g₁ i s := fun i s _ ↦ by
    have h1s : 0 < 1 - ‖γ i s‖ ^ 2 := by
      nlinarith [_root_.norm_nonneg (γ i s), mem_ball_zero_iff.mp (hγ_mem i s).1.1]
    dsimp [g₁]; positivity
  let I₁ : ℝ := ∑ i : Fin n, ∫ s in (0 : ℝ)..(T i), g₁ i s
  have hI₁_le : I₁ ≤ -deriv (hypDistFun f a b) t := by
    rw [hfib_eq, hderiv_μ_eq] at ht_co
    have hlhs :
        (∫⁻ z in {z ∈ {z ∈ ball (0 : ℂ) 1 | t / 2 < u z} | u z = t},
          ((ball (0 : ℂ) 1).indicator
            fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))) z *
            ‖fderiv ℝ h z‖ₑ⁻¹ ∂μHE[1]) = ENNReal.ofReal I₁ := by
      rw [hL_int]
      have hterm : ∀ i : Fin n,
          ∫⁻ s in Icc 0 (T i),
            ((ball (0 : ℂ) 1).indicator
              fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))) (γ i s) *
              ‖fderiv ℝ h (γ i s)‖ₑ⁻¹ =
            ENNReal.ofReal (∫ s in (0 : ℝ)..(T i), g₁ i s) := fun i ↦ by
        have hcongr : ∀ s ∈ Icc 0 (T i),
            ((ball (0 : ℂ) 1).indicator
              fun ζ ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖ζ‖ ^ 2) ^ 2))) (γ i s) *
              ‖fderiv ℝ h (γ i s)‖ₑ⁻¹ = ENNReal.ofReal (g₁ i s) := fun s hs ↦ by
          have hzb := (hγ_mem i s).1.1
          rw [indicator_of_mem hzb, hfderiv_h_eq (γ i s) hzb,
            show ‖fderiv ℝ u (γ i s)‖ₑ = ENNReal.ofReal ‖fderiv ℝ u (γ i s)‖ from
              (ofReal_norm _).symm,
            ← ENNReal.ofReal_inv_of_pos
              (norm_pos_iff.mpr (hreg_t (γ i s) (hγ_mem i s).1 (hγ_mem i s).2)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp [g₁]
        rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
        have hint : IntegrableOn (g₁ i) (Icc 0 (T i)) := (hg₁_cont i).integrableOn_Icc
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (hg₁_nn i))),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hT_pos i).le]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          intervalIntegral.integral_nonneg (hT_pos i).le fun s hs ↦ hg₁_nn i s hs]
    rw [hlhs, ENNReal.ofReal_le_ofReal_iff hderiv_nonneg] at ht_co
    exact ht_co
  -- (c) Green's theorem: `I₂ = 4 * π * b * t * μ(t)`
  let g₂ : Fin n → ℝ → ℝ := fun i s ↦ ‖fderiv ℝ u (γ i s)‖
  have hg₂_cont : ∀ i, ContinuousOn (g₂ i) (Icc 0 (T i)) := fun i ↦
    ((hu_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).comp
      (hγ_cd i).continuous.continuousOn fun s _ ↦ (hγ_mem i s).1).norm
  have hg₂_nn : ∀ i, ∀ s ∈ Icc 0 (T i), 0 ≤ g₂ i s := fun _ _ _ ↦ _root_.norm_nonneg _
  let I₂ : ℝ := ∑ i : Fin n, ∫ s in (0 : ℝ)..(T i), g₂ i s
  have hI₂_eq : I₂ = 4 * Real.pi * b * t * hypDistFun f a b t := by
    let w : ℂ → ℝ := fun ζ ↦ Real.log (u ζ)
    let X : ℂ → ℝ := fun ζ ↦ fderiv ℝ w ζ 1
    let Y : ℂ → ℝ := fun ζ ↦ fderiv ℝ w ζ Complex.I
    let U := {z ∈ ball (0 : ℂ) 1 | t / 2 < u z}
    have hP_cd : ContDiffOn ℝ 1 (-Y) U := by
      refine ContDiffOn.neg fun z hz ↦ ?_
      have hw_cd := contDiffAt_log_superlevelWeight ha (half_pos ht_pos) hf hz
      exact ((hw_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).contDiffWithinAt
    have hQ_cd : ContDiffOn ℝ 1 X U := fun z hz ↦ by
      have hw_cd := contDiffAt_log_superlevelWeight ha (half_pos ht_pos) hf hz
      exact ((hw_cd.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).contDiffWithinAt
    have hindex : ∀ z ∉ U,
        ∑ i : Fin n, ((1 : ℤ) : ℂ) * TauCeti.Contour.windingNumber (γ i) 0 (T i) z = 0 :=
      fun z hzU ↦ by
        have hzL : z ∉ {ζ ∈ ball (0 : ℂ) 1 | u ζ = t} := fun hmem ↦
          hzU ⟨hmem.1, by rw [hmem.2]; exact half_lt_self ht_pos⟩
        have hzA : z ∉ superlevelSet f a b t := fun hmem ↦
          hzU ⟨hmem.1, (half_lt_self ht_pos).trans hmem.2⟩
        have hsum_w := hwind z hzL
        rw [indicator_of_notMem hzA] at hsum_w
        simpa [one_mul] using hsum_w
    obtain ⟨_, hgreen_int, hgreen_eq⟩ := TauCeti.Green.green_ac_winding_sum
      (s := Finset.univ) (γ := γ) (a := fun _ ↦ 0) (b := T) (w := fun _ ↦ (1 : ℤ))
      (fun i _ ↦ hT_pos i) (fun i _ ↦ hγ_ac i) (fun i _ ↦ hγ_closed i) hU_open
      (fun i _ ↦ by rintro _ ⟨s, _, rfl⟩; exact (hγ_mem i s).1)
      hP_cd hQ_cd hindex
    have hu_diff : DifferentiableOn ℝ u U := hu_cd.differentiableOn (by simp)
    have hcirc : ∀ i s,
        (-t) * TauCeti.Green.circulationFun (-Y) X (γ i) s = g₂ i s := fun i s ↦ by
      change (-t) * TauCeti.Green.circulationFun (fun z ↦ -Y z) X (γ i) s = g₂ i s
      rw [TauCeti.Green.circulationFun_flux_eq_inner]
      have hinner : ∀ z v : ℂ, ⟪(⟨X z, Y z⟩ : ℂ), v⟫_ℝ = fderiv ℝ w z v := fun z v ↦ by
        have hv_eq : v = v.re • (1 : ℂ) + v.im • Complex.I := by
          simp [Complex.real_smul]
        nth_rw 2 [hv_eq]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.inner]
        simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re]
        dsimp [X, Y]; ring
      rw [hinner]
      have hu_at := ((hu_diff _ (hγ_mem i s).1).differentiableAt
        (hU_open.mem_nhds (hγ_mem i s).1)).hasFDerivAt
      have hu_eq : u (γ i s) = t := (hγ_mem i s).2
      have hlog_at := (hu_at.log (by rw [hu_eq]; exact ht_pos.ne')).fderiv
      change fderiv ℝ w (γ i s) = (u (γ i s))⁻¹ • fderiv ℝ u (γ i s) at hlog_at
      have hγ_norm_u : fderiv ℝ u (γ i s) (-Complex.I * deriv (γ i) s) =
          -‖fderiv ℝ u (γ i s)‖ := hγ_norm i s
      rw [hlog_at, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hu_eq, hγ_norm_u]
      dsimp [g₂]; field_simp [ht_pos.ne']
    have hL_vol : volume {z ∈ ball (0 : ℂ) 1 | u z = t} = 0 :=
      volume_levelSet_eq_zero ha hb hf ht_pos hdecay
    have hL_null_U : volume.restrict U {z ∈ ball (0 : ℂ) 1 | u z = t} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq hL_vol) bot_le
    have hcurl_ae : ∀ᵐ z ∂(volume.restrict U),
        (∑ i : Fin n, ((1 : ℤ) : ℝ) * TauCeti.Green.windingWeight (γ i) 0 (T i) z) *
            TauCeti.Green.curl (-Y) X z =
          (superlevelSet f a b t).indicator (fun z ↦ -4 * b / (1 - ‖z‖ ^ 2) ^ 2) z := by
      have hnotL : ∀ᵐ z ∂(volume.restrict U),
          z ∉ {ζ ∈ ball (0 : ℂ) 1 | u ζ = t} := by
        rw [ae_iff]; exact measure_mono_null (fun z hz ↦ by simpa using hz) hL_null_U
      filter_upwards [ae_restrict_mem hU_open.measurableSet, hnotL] with z hzU hzL
      have hsum_ww :
          ∑ i : Fin n, ((1 : ℤ) : ℝ) * TauCeti.Green.windingWeight (γ i) 0 (T i) z =
            (superlevelSet f a b t).indicator (fun _ ↦ (1 : ℝ)) z := by
        have hre : ∀ i, TauCeti.Green.windingWeight (γ i) 0 (T i) z =
            (TauCeti.Contour.windingNumber (γ i) 0 (T i) z).re := fun i ↦ by
          refine TauCeti.Green.windingWeight_eq_of_notMem fun hmem ↦ hzL ?_
          rw [uIcc_of_le (hT_pos i).le] at hmem
          obtain ⟨s, _, rfl⟩ := hmem
          exact ⟨(hγ_mem i s).1.1, (hγ_mem i s).2⟩
        simp_rw [Int.cast_one, one_mul, hre, ← Complex.re_sum, hwind z hzL]
        by_cases hzA : z ∈ superlevelSet f a b t
        · simp [indicator_of_mem hzA]
        · simp [indicator_of_notMem hzA]
      rw [hsum_ww, curl_neg_grad_log_superlevelWeight ha (half_pos ht_pos) hf hzU]
      by_cases hzA : z ∈ superlevelSet f a b t
      · rw [indicator_of_mem hzA, one_mul, indicator_of_mem hzA]
      · rw [indicator_of_notMem hzA, zero_mul, indicator_of_notMem hzA]
    have hA_meas : MeasurableSet (superlevelSet f a b t) :=
      (isOpen_superlevelSet ha hb.le hf t).measurableSet
    have hA_sub_U : superlevelSet f a b t ⊆ U :=
      fun z hz ↦ ⟨hz.1, (half_lt_self ht_pos).trans hz.2⟩
    have hint_A : IntegrableOn (fun z ↦ -4 * b / (1 - ‖z‖ ^ 2) ^ 2) (superlevelSet f a b t) := by
      have h1 := hgreen_int.congr_fun_ae hcurl_ae
      rw [IntegrableOn, integrable_indicator_iff hA_meas] at h1
      dsimp only [IntegrableOn] at h1 ⊢
      rwa [Measure.restrict_restrict hA_meas, inter_eq_left.mpr hA_sub_U] at h1
    have hint_ρ : IntegrableOn (fun z ↦ 1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2))
        (superlevelSet f a b t) := by
      have hscale : (fun z : ℂ ↦ 1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)) =
          fun z ↦ (-4 * Real.pi * b)⁻¹ * (-4 * b / (1 - ‖z‖ ^ 2) ^ 2) := by
        ext z; field_simp [Real.pi_pos.ne', hb.ne']
      rw [hscale]
      exact hint_A.const_mul _
    have hμ_int : ∫ z in superlevelSet f a b t, 1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) =
        hypDistFun f a b t := by
      have hnn : ∀ᵐ z ∂(volume.restrict (superlevelSet f a b t)),
          0 ≤ 1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) :=
        ae_restrict_of_forall_mem hA_meas fun z hz ↦ by
          have h1z : 0 < 1 - ‖z‖ ^ 2 := by
            nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz.1]
          positivity
      have hof := ofReal_integral_eq_lintegral_ofReal hint_ρ hnn
      have hhypA : hypMeasure (superlevelSet f a b t) =
          ∫⁻ z in superlevelSet f a b t,
            ENNReal.ofReal (1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)) := by
        rw [hypMeasure_apply hA_meas,
          inter_eq_left.mpr (fun _ hz ↦ hz.1 : superlevelSet f a b t ⊆ ball 0 1)]
      rw [← hhypA] at hof
      have hnn_int : 0 ≤ ∫ z in superlevelSet f a b t, 1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) :=
        setIntegral_nonneg hA_meas fun z hz ↦ by
          have h1z : 0 < 1 - ‖z‖ ^ 2 := by
            nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz.1]
          positivity
      have htr := congrArg ENNReal.toReal hof
      rw [ENNReal.toReal_ofReal hnn_int] at htr
      exact htr
    calc I₂ = ∑ i : Fin n, ∫ s in (0 : ℝ)..(T i),
          (-t) * TauCeti.Green.circulationFun (-Y) X (γ i) s :=
          Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun s _ ↦ (hcirc i s).symm
      _ = (-t) * ∑ i : Fin n, ((1 : ℤ) : ℝ) * ∫ s in (0 : ℝ)..(T i),
            TauCeti.Green.circulationFun (-Y) X (γ i) s := by
          simp_rw [intervalIntegral.integral_const_mul, Int.cast_one, one_mul, Finset.mul_sum]
      _ = (-t) * ∫ z in U,
            (∑ i : Fin n, ((1 : ℤ) : ℝ) * TauCeti.Green.windingWeight (γ i) 0 (T i) z) *
              TauCeti.Green.curl (-Y) X z := by rw [hgreen_eq]
      _ = (-t) * ∫ z in U,
            (superlevelSet f a b t).indicator (fun z ↦ -4 * b / (1 - ‖z‖ ^ 2) ^ 2) z := by
          congr 1; exact integral_congr_ae hcurl_ae
      _ = (-t) * ∫ z in superlevelSet f a b t, -4 * b / (1 - ‖z‖ ^ 2) ^ 2 := by
          rw [setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub_U]
      _ = (-t) * ∫ z in superlevelSet f a b t,
            (-4 * Real.pi * b) * (1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)) := by
          congr 1; refine setIntegral_congr_fun hA_meas fun z _ ↦ ?_
          field_simp [Real.pi_pos.ne']
      _ = 4 * Real.pi * b * t *
            ∫ z in superlevelSet f a b t, 1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) := by
          rw [integral_const_mul]; ring
      _ = 4 * Real.pi * b * t * hypDistFun f a b t := by rw [hμ_int]
  -- (d) Combine Cauchy--Schwarz + Poincaré isoperimetric inequality
  have hI₂_pos : 0 < I₂ := by rw [hI₂_eq]; positivity
  have hCS := sq_sum_integral_sqrt_mul_le (fun i ↦ (hT_pos i).le) hg₁_cont hg₂_cont
    hg₁_nn hg₂_nn hI₂_pos
  have hprod_eq :
      ∑ i : Fin n, ∫ s in (0 : ℝ)..(T i), Real.sqrt (g₁ i s * g₂ i s) = L_h := by
    rw [hLh_eq]
    refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
    have hne : ‖fderiv ℝ u (γ i s)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (hreg_t (γ i s) (hγ_mem i s).1 (hγ_mem i s).2)
    dsimp [g₁, g₂]
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, one_div]
  rw [hprod_eq] at hCS
  have hcomb : 4 * Real.pi * hypDistFun f a b t * (1 + hypDistFun f a b t) ≤
      (-deriv (hypDistFun f a b) t) * (4 * Real.pi * b * t * hypDistFun f a b t) := by
    calc 4 * Real.pi * hypDistFun f a b t * (1 + hypDistFun f a b t)
        = 4 * Real.pi * hypDistFun f a b t + 4 * Real.pi * hypDistFun f a b t ^ 2 := by ring
      _ ≤ L_h ^ 2 := hisop'
      _ ≤ I₁ * I₂ := hCS
      _ ≤ (-deriv (hypDistFun f a b) t) * I₂ :=
          mul_le_mul_of_nonneg_right hI₁_le hI₂_pos.le
      _ = (-deriv (hypDistFun f a b) t) * (4 * Real.pi * b * t * hypDistFun f a b t) := by
          rw [hI₂_eq]
  have h4piμ : 0 < 4 * Real.pi * hypDistFun f a b t := by positivity
  have hmul : 1 + hypDistFun f a b t ≤ (-deriv (hypDistFun f a b) t) * (b * t) :=
    le_of_mul_le_mul_left (by nlinarith) h4piμ
  exact (div_le_iff₀ (mul_pos hb ht_pos)).mpr hmul

/-- The normalized superlevel distribution function $g(t) = t^{1/b}(\mu(t) + 1)$ of Theorem 2.1. -/
def monotoneFunc (f : ℂ → ℂ) (a b t : ℝ) : ℝ :=
  t ^ (1 / b) * (hypDistFun f a b t + 1)

/-- Definitional expansion of `monotoneFunc`. -/
theorem monotoneFunc_def (f : ℂ → ℂ) (a b t : ℝ) :
    monotoneFunc f a b t = t ^ (1 / b) * (hypDistFun f a b t + 1) := rfl

/-- **Theorem 2.1 (`\label{monotone}`)**: for `f` holomorphic on `Metric.ball 0 1`, `a ≥ 0`,
`b > 0`, and `u(z) = |f(z)|^a (1 - |z|^2)^b` decaying uniformly to `0` as `‖z‖ → 1⁻`,
`t ↦ t^(1/b) * (μ(t) + 1)` is decreasing on `(0, t₀)`, where `t₀ = sSup (u '' ball 0 1)`. -/
theorem antitoneOn_monotoneFunc {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    AntitoneOn (monotoneFunc f a b)
      (Ioo 0 (sSup (superlevelWeight f a b '' ball (0 : ℂ) 1))) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  let μ := hypDistFun f a b
  let φ : ℝ → ℝ := fun t ↦ -Real.log (μ t + 1)
  have hanti_μ : AntitoneOn μ (Ioi 0) := antitoneOn_hypDistFun hdecay
  have hmono_φ : MonotoneOn φ (uIcc t₁ t₂) := by
    rw [uIcc_of_le hlt.le]
    intro x hx y hy hxy
    dsimp [φ]
    rw [neg_le_neg_iff]
    have hx0 : 0 < x := ht₁.1.trans_le hx.1
    have hy0 : 0 < y := ht₁.1.trans_le hy.1
    refine Real.log_le_log (by linarith [hypDistFun_nonneg f a b y]) ?_
    linarith [hanti_μ hx0 hy0 hxy]
  have hftc := hmono_φ.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hmono_φ (left_mem_uIcc) (right_mem_uIcc) hlt.le))] at hftc
  have hineq := ae_deriv_hypDistFun_ineq ha hb hf hdecay
  have hdiff_ae : ∀ᵐ t : ℝ, t ∈ Ioi 0 → DifferentiableAt ℝ μ t := by
    filter_upwards [(hanti_μ.neg).ae_differentiableWithinAt_of_mem] with t ht htpos
    have hd := (ht htpos).differentiableAt (isOpen_Ioi.mem_nhds htpos)
    simpa [μ] using hd.neg
  have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioc t₁ t₂)), (b * t)⁻¹ ≤ deriv φ t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne_ae : ∀ᵐ t : ℝ, t ≠ t₂ := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton t₂
    filter_upwards [hineq, hdiff_ae, hne_ae] with t ht_in ht_df ht_ne ⟨h1t, ht2⟩
    have ht_lt : t < t₂ := lt_of_le_of_ne ht2 ht_ne
    have ht_pos : 0 < t := ht₁.1.trans h1t
    have ht_lt₀ : t < sSup (superlevelWeight f a b '' ball (0 : ℂ) 1) := ht_lt.trans ht₂.2
    have hd_φ : HasDerivAt φ (-deriv μ t / (μ t + 1)) t := by
      have hd_log := ((ht_df ht_pos).hasDerivAt.add_const (1 : ℝ)).log
        (by linarith [hypDistFun_nonneg f a b t])
      have hd_neg : HasDerivAt (fun y : ℝ ↦ -Real.log (μ y + 1))
          (-(deriv μ t / (μ t + 1))) t := hd_log.neg
      change HasDerivAt φ _ t at hd_neg
      simpa [neg_div] using hd_neg
    rw [hd_φ.deriv, le_div_iff₀ (by linarith [hypDistFun_nonneg f a b t])]
    have h_bt : 0 < b * t := mul_pos hb ht_pos
    have h_in := ht_in ⟨ht_pos, ht_lt₀⟩
    rw [div_le_iff₀ h_bt] at h_in
    calc (b * t)⁻¹ * (μ t + 1)
        = (1 + hypDistFun f a b t) * (b * t)⁻¹ := by dsimp [μ]; ring
      _ ≤ (-deriv (hypDistFun f a b) t * (b * t)) * (b * t)⁻¹ :=
          mul_le_mul_of_nonneg_right h_in (inv_nonneg.mpr h_bt.le)
      _ = -deriv μ t := by dsimp [μ]; rw [mul_assoc, mul_inv_cancel₀ h_bt.ne', mul_one]
  have hae_Icc : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), (b * t)⁻¹ ≤ deriv φ t := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (b * t)⁻¹) volume t₁ t₂ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hlt.le ?_
    refine ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) fun t ht ↦
      (mul_pos hb (ht₁.1.trans_le ht.1)).ne'
  have hint_bound : ∫ t in t₁..t₂, (b * t)⁻¹ ≤ ∫ t in t₁..t₂, deriv φ t :=
    intervalIntegral.integral_mono_ae_restrict hlt.le hint_inv hmono_φ.intervalIntegrable_deriv
      hae_Icc
  have hinv_eval : ∫ t in t₁..t₂, (b * t)⁻¹ = b⁻¹ * (Real.log t₂ - Real.log t₁) := by
    simp_rw [mul_inv, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ht₁.1 (ht₁.1.trans hlt), Real.log_div ht₂.1.ne' ht₁.1.ne']
  have hlog_ineq : (1 / b) * Real.log t₂ + Real.log (μ t₂ + 1) ≤
      (1 / b) * Real.log t₁ + Real.log (μ t₁ + 1) := by
    have h1 : b⁻¹ * (Real.log t₂ - Real.log t₁) ≤ φ t₂ - φ t₁ :=
      hinv_eval ▸ hint_bound.trans hftc.2
    dsimp [φ] at h1
    rw [one_div]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_add, Real.exp_add,
    Real.exp_log (by linarith [hypDistFun_nonneg f a b t₂]),
    Real.exp_log (by linarith [hypDistFun_nonneg f a b t₁]),
    mul_comm (1 / b) (Real.log t₂), mul_comm (1 / b) (Real.log t₁),
    ← Real.rpow_def_of_pos ht₂.1, ← Real.rpow_def_of_pos ht₁.1] at hexp
  exact hexp

/-- Extension of Theorem 2.1 to `(0, t₀]`, using continuity of `μ` at `t₀` and `μ(t₀) = 0`. -/
theorem antitoneOn_monotoneFunc_Ioc {f : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hdecay : ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f a b z < ε) :
    AntitoneOn (monotoneFunc f a b)
      (Ioc 0 (sSup (superlevelWeight f a b '' ball (0 : ℂ) 1))) := by
  let t₀ := sSup (superlevelWeight f a b '' ball (0 : ℂ) 1)
  have hanti_open := antitoneOn_monotoneFunc ha hb hf hdecay
  intro t₁ ht₁ t₂ ht₂ h12
  rcases lt_or_eq_of_le ht₂.2 with ht₂_lt | rfl
  · exact hanti_open ⟨ht₁.1, h12.trans_lt ht₂_lt⟩ ⟨ht₂.1, ht₂_lt⟩ h12
  · rcases h12.eq_or_lt with rfl | hlt
    · exact le_rfl
    let seq : ℕ → ℝ := fun n ↦ t₀ - (t₀ - t₁) / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo t₁ t₀ := fun n ↦ by
      have hpos : 0 < (t₀ - t₁) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt) (by positivity)
      have hlt_diff : (t₀ - t₁) / ((n : ℝ) + 2) < t₀ - t₁ :=
        div_lt_self (sub_pos.mpr hlt) (by linarith)
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hle_n : ∀ n : ℕ, monotoneFunc f a b (seq n) ≤ monotoneFunc f a b t₁ := fun n ↦
      hanti_open ⟨ht₁.1, hlt⟩ ⟨ht₁.1.trans (hseq_mem n).1, (hseq_mem n).2⟩
        (hseq_mem n).1.le
    have hseq_lim : Tendsto seq atTop (𝓝 t₀) := by
      have htend : Tendsto (fun n : ℕ ↦ (t₀ - t₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.sub htend
    have hcont : ContinuousAt (monotoneFunc f a b) t₀ := by
      have hμ_cont := (continuousOn_hypDistFun ha hb hf hdecay t₀ ht₂.1).continuousAt
        (isOpen_Ioi.mem_nhds ht₂.1)
      exact ((continuousAt_id.rpow_const (Or.inl ht₂.1.ne')).mul
        (hμ_cont.add continuousAt_const))
    exact le_of_tendsto (hcont.tendsto.comp hseq_lim) (Eventually.of_forall hle_n)

/-- Exact hyperbolic distribution function of the constant function `f ≡ 1`:
`μ(t) = max (t ^ (-1 / b) - 1) 0` for `t > 0` and `b > 0`. -/
theorem hypDistFun_const_one (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    hypDistFun (fun _ : ℂ ↦ (1 : ℂ)) a b t = max (t ^ (-1 / b) - 1) 0 := by
  have hnb : (-1 / b : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le
  by_cases ht1 : 1 ≤ t
  · have hmax : max (t ^ (-1 / b) - 1) 0 = 0 := by
      refine max_eq_right (sub_nonpos.mpr ?_)
      have h1 : t ^ (-1 / b) ≤ 1 ^ (-1 / b) := Real.rpow_le_rpow_of_nonpos zero_lt_one ht1 hnb
      simpa using h1
    rw [hmax]
    have hempty : superlevelSet (fun _ : ℂ ↦ (1 : ℂ)) a b t = ∅ := by
      ext z; simp only [superlevelSet_def, superlevelWeight_def, norm_one, Real.one_rpow, one_mul,
        mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hzb
      have h1z : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [_root_.norm_nonneg z]
      have h1z_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hzb]
      exact (Real.rpow_le_one h1z_nn h1z hb.le).trans ht1
    simp [hypDistFun_def, hempty]
  · push Not at ht1
    have htpow_lt : t ^ (1 / b) < 1 := Real.rpow_lt_one ht.le ht1 (by positivity)
    have htpow_pos : 0 < t ^ (1 / b) := Real.rpow_pos_of_pos ht _
    let r : ℝ := Real.sqrt (1 - t ^ (1 / b))
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr1 : r < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hr_sq : r ^ 2 = 1 - t ^ (1 / b) := Real.sq_sqrt (by linarith)
    have hset : superlevelSet (fun _ : ℂ ↦ (1 : ℂ)) a b t = ball (0 : ℂ) r := by
      ext z; simp only [superlevelSet_def, superlevelWeight_def, norm_one, Real.one_rpow, one_mul,
        mem_ofPred_eq, mem_ball_zero_iff]
      constructor
      · rintro ⟨hzb, hlt⟩
        have h1z_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z]
        have hrp := Real.rpow_lt_rpow ht.le hlt (inv_pos.mpr hb)
        rw [← Real.rpow_mul h1z_nn, mul_inv_cancel₀ hb.ne', Real.rpow_one, ← one_div] at hrp
        nlinarith [Real.sq_sqrt hr0, Real.sqrt_sq hr0]
      · intro hzr
        have h1 : ‖z‖ ^ 2 < r ^ 2 := by nlinarith [_root_.norm_nonneg z]
        have hzb : ‖z‖ < 1 := hzr.trans hr1
        refine ⟨hzb, ?_⟩
        have hgt : t ^ (1 / b) < 1 - ‖z‖ ^ 2 := by linarith
        have hrp := Real.rpow_lt_rpow htpow_pos.le hgt hb
        rw [← Real.rpow_mul ht.le, one_div_mul_cancel hb.ne', Real.rpow_one] at hrp
        exact hrp
    have hball : hypDistFun (fun _ : ℂ ↦ (1 : ℂ)) a b t = t ^ (-1 / b) - 1 := by
      have h1r : 0 < 1 - r ^ 2 := by nlinarith
      rw [hypDistFun_def, hset, measureReal_def, hypMeasure_def,
        Complex.poincareAreaMeasure_ball_zero (by positivity) hr0 hr1,
        ENNReal.toReal_ofReal (by positivity)]
      have heq : 4 * Real.pi * r ^ 2 / (4 * Real.pi * (1 - r ^ 2)) =
          (1 - t ^ (1 / b)) / t ^ (1 / b) := by
        rw [hr_sq, sub_sub_cancel]; field_simp [Real.pi_pos.ne', htpow_pos.ne']
      rw [heq, sub_div, div_self htpow_pos.ne', one_div, ← Real.rpow_neg ht.le, neg_div]
    rw [hball]
    refine (max_eq_left ?_).symm
    have h1 : 1 ≤ t ^ (-1 / b) := by
      have : (1 : ℝ) ^ (-1 / b) ≤ t ^ (-1 / b) := Real.rpow_le_rpow_of_nonpos ht ht1.le hnb
      simpa using this
    linarith

/-- For the constant function `f ≡ 1`, `monotoneFunc (fun _ ↦ 1) a b t = 1` identically on
`(0, 1]` (`main.tex:263, 308`). -/
theorem monotoneFunc_const_one_eq_one (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : t ∈ Ioc 0 1) :
    monotoneFunc (fun _ : ℂ ↦ (1 : ℂ)) a b t = 1 := by
  have hnb : (-1 / b : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le
  rw [monotoneFunc_def, hypDistFun_const_one a hb ht.1]
  have h1 : 1 ≤ t ^ (-1 / b) := by
    have : (1 : ℝ) ^ (-1 / b) ≤ t ^ (-1 / b) := Real.rpow_le_rpow_of_nonpos ht.1 ht.2 hnb
    simpa using this
  rw [max_eq_left (sub_nonneg.mpr h1), sub_add_cancel, ← Real.rpow_add ht.1,
    show (1 / b + -1 / b : ℝ) = 0 by ring, Real.rpow_zero]

end Monotonicity

end Papers.arxiv_2203_12349

end
