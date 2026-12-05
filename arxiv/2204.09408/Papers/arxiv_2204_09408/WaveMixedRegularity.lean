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

public import Papers.arxiv_2204_09408.WaveMixed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sufficiency and Equivalence of First Mixed Problem Matching Conditions (Section 5.1.3)

This module proves that the boundary matching conditions `IsWaveMixedMatching a f φ ψ μ` from
`WaveMixed.lean` are sufficient for `waveMixedSol a f φ ψ μ` to be a classical `C²([0, ∞)²)`
solution of the first mixed problem (5.3), establishes the full necessary-and-sufficient
equivalence `waveMixed_matching_iff` (`char_pal_gen.tex`,
line 411), and records a concrete non-vacuity witness `waveMixed_nonvacuity`.

## Main declarations

* `waveMixed_classical_solution`: under `0 < a`, `f ∈ C¹([0, ∞)²)`, `φ, μ ∈ C²([0, ∞))`,
  `ψ ∈ C¹([0, ∞))`, and `IsWaveMixedMatching a f φ ψ μ`, the explicit function
  `waveMixedSol a f φ ψ μ` is `C²` on `firstQuad` and satisfies the wave PDE on `openFirstQuad`
  together with all three boundary conditions.
* `waveMixed_matching_iff`: equivalence between `IsWaveMixedMatching a f φ ψ μ` and existence of
  a classical `C²(firstQuad)` solution to Eq. (5.3).
* `waveMixed_nonvacuity`: concrete joint witness `(a = 1, f = 2, φ = 0, ψ = 0, μ(t) = t²)`
  inhabiting every hypothesis and the classical solution conclusion.

## Source correspondence

* `char_pal_gen.tex`:
  - Section 5.1.3 (line 411, Eqs. (5.3)–(5.5)): `waveMixed_classical_solution`,
    `waveMixed_matching_iff`.

## Formalization Notes

None beyond the boundary-argument typographical errors already documented in `WaveMixed.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### 1D piecewise `C²` gluing and global characteristic auxiliary functions -/

section AuxiliaryRegularity

private lemma firstQuad_eq_prod : firstQuad = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
  ext x
  rw [mem_firstQuad_iff, Set.mem_prod, mem_Ici, mem_Ici]

private lemma contDiff_one_deriv_of_two {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (deriv φ) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_deriv] at hφ
  rcases hφ with ⟨_, _, hderiv⟩
  rwa [WithTop.coe_one] at hderiv

private lemma hasDerivAt_piecewise_zero_left {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if 0 ≤ s then 0 else g s)
      (if 0 ≤ t then 0 else deriv g t) t := by
  let G : ℝ → ℝ := fun s ↦ if 0 ≤ s then 0 else g s
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · simp only [hlt.not_ge, ↓reduceIte]
    have hev : G =ᶠ[𝓝 t] g :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp [G, (mem_Iio.mp hs).not_ge]
    exact (hg t).hasDerivAt.congr_of_eventuallyEq hev
  · simp only [le_refl, ↓reduceIte]
    have h_pos : HasDerivWithinAt G 0 (Ici 0) 0 := by
      have heq : EqOn G (fun _ ↦ (0 : ℝ)) (Ici 0) := fun s hs ↦ by
        simp [G, mem_Ici.mp hs]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr heq (heq le_rfl)
    have h_neg : HasDerivWithinAt G 0 (Iic 0) 0 := by
      have heq : EqOn G g (Iic 0) := fun s hs ↦ by
        by_cases h0 : 0 ≤ s
        · have hs0 : s = 0 := le_antisymm (mem_Iic.mp hs) h0
          simp [G, hs0, hg0]
        · simp [G, h0]
      have hd0 : HasDerivWithinAt g 0 (Iic 0) 0 :=
        ((hg 0).hasDerivAt.congr_deriv hg1).hasDerivWithinAt
      exact hd0.congr heq (heq le_rfl)
    have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext s; simp
    rw [← hasDerivWithinAt_univ, ← hunion]
    exact h_pos.union h_neg
  · simp only [hgt.le, ↓reduceIte]
    have hev : G =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp [G, (mem_Ioi.mp hs).le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_piecewise_zero_left {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    Continuous (fun t ↦ if 0 ≤ t then 0 else g t) := by
  have heq : (fun t : ℝ ↦ if 0 ≤ t then 0 else g t) = fun t ↦ g (min 0 t) := by
    ext t
    split_ifs with h
    · rw [min_eq_left h, hg0]
    · rw [min_eq_right (le_of_not_ge h)]
  rw [heq]
  exact hg.comp (continuous_const.min continuous_id)

private lemma contDiff_one_piecewise_zero_left {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 0) :
    ContDiff ℝ 1 (fun s ↦ if 0 ≤ s then 0 else g s) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ if 0 ≤ s then 0 else g s)
      (if 0 ≤ t then 0 else deriv g t) t :=
    hasDerivAt_piecewise_zero_left (hg.differentiable one_ne_zero) hg0 hg1
  have hcont : Continuous (fun t ↦ if 0 ≤ t then 0 else deriv g t) :=
    continuous_piecewise_zero_left (hg.continuous_deriv le_rfl) hg1
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hderiv t).differentiableAt,
    hcont.congr fun t ↦ (hderiv t).deriv.symm⟩

private lemma contDiff_two_piecewise_zero_left {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hh0 : h 0 = 0) (hh1 : deriv h 0 = 0) (hh2 : deriv (deriv h) 0 = 0) :
    ContDiff ℝ 2 (fun t ↦ if 0 ≤ t then 0 else h t) := by
  have hk_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ if 0 ≤ s then 0 else h s)
      (if 0 ≤ t then 0 else deriv h t) t :=
    hasDerivAt_piecewise_zero_left (hh.differentiable (by norm_num)) hh0 hh1
  have hk1_c1 : ContDiff ℝ 1 (fun t ↦ if 0 ≤ t then 0 else deriv h t) :=
    contDiff_one_piecewise_zero_left (contDiff_one_deriv_of_two hh) hh1 hh2
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hk_deriv t).differentiableAt, fun ht ↦ absurd ht WithTop.coe_ne_top, ?_⟩
  rw [WithTop.coe_one]
  exact contDiffOn_univ.mp (hk1_c1.contDiffOn.congr fun t _ ↦ (hk_deriv t).deriv)

private def triK1 (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z₂ in q.1..q.2, G (q.1, z₂)

private def triK2 (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z₁ in q.1..q.2, G (z₁, q.2)

private def triJ (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z₁ in q.1..q.2, ∫ z₂ in z₁..q.2, G (z₁, z₂)

private lemma contDiff_one_triK1 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (triK1 G) := by
  have hF : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ G (p.1.1, p.2))
      ((univ : Set (ℝ × ℝ)) ×ˢ univ) :=
    (hG.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
  rw [← contDiffOn_univ]
  exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
    contDiffOn_fst contDiffOn_snd (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF

private lemma contDiff_one_triK2 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (triK2 G) := by
  have hF : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ G (p.2, p.1.2))
      ((univ : Set (ℝ × ℝ)) ×ˢ univ) :=
    (hG.comp (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
  rw [← contDiffOn_univ]
  exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
    contDiffOn_fst contDiffOn_snd (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF

private lemma contDiff_two_triJ {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 2 (triJ G) := by
  have hfd : ∀ q : ℝ × ℝ, HasFDerivAt (triJ G)
      ((-triK1 G q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        triK2 G q • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    fun q ↦ hasFDerivAt_tri_J hG q
  rw [← contDiffOn_univ]
  exact contDiffOn_two_of_fderivWithin_partials uniqueDiffOn_univ
    (fun q _ ↦ (hfd q).hasFDerivWithinAt)
    (contDiff_one_triK1 hG).neg.contDiffOn
    (contDiff_one_triK2 hG).contDiffOn

private lemma contDiff_two_intInterval {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ∫ ξ in q.1..q.2, ψ ξ) := by
  have hfd : ∀ q : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ ξ in p.1..p.2, ψ ξ)
      ((-ψ q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ψ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    fun q ↦ hasFDerivAt_int_sub_add hψ.continuous q
  rw [← contDiffOn_univ]
  exact contDiffOn_two_of_fderivWithin_partials uniqueDiffOn_univ
    (fun q _ ↦ (hfd q).hasFDerivWithinAt)
    (hψ.comp contDiff_fst).neg.contDiffOn
    (hψ.comp contDiff_snd).contDiffOn

private def waveUpperAux (a : ℝ) (G : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  (φ y.1 + φ y.2) / 2 + (2 * a)⁻¹ * (∫ ξ in y.1..y.2, ψ ξ) +
    (4 * a ^ 2)⁻¹ * triJ G y

private lemma contDiff_two_waveUpperAux {a : ℝ} {G : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 2 (waveUpperAux a G φ ψ) := by
  have h1 : ContDiff ℝ 2 (fun y : ℝ × ℝ ↦ (φ y.1 + φ y.2) / 2) :=
    ((hφ.comp contDiff_fst).add (hφ.comp contDiff_snd)).div_const 2
  have h2 : ContDiff ℝ 2 (fun y : ℝ × ℝ ↦ (2 * a)⁻¹ * ∫ ξ in y.1..y.2, ψ ξ) :=
    contDiff_const.mul (contDiff_two_intInterval hψ)
  have h3 : ContDiff ℝ 2 (fun y : ℝ × ℝ ↦ (4 * a ^ 2)⁻¹ * triJ G y) :=
    contDiff_const.mul (contDiff_two_triJ hG)
  exact (h1.add h2).add h3

private lemma hasFDerivAt_waveUpperAux {a : ℝ} {G : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ) (y : ℝ × ℝ) :
    HasFDerivAt (waveUpperAux a G φ ψ)
      ((deriv φ y.1 / 2 - (2 * a)⁻¹ * ψ y.1 - (4 * a ^ 2)⁻¹ * triK1 G y) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv φ y.2 / 2 + (2 * a)⁻¹ * ψ y.2 + (4 * a ^ 2)⁻¹ * triK2 G y) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have h1 := ((hφ.differentiable (by norm_num) y.1).hasDerivAt.comp_hasFDerivAt y
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y)))
  have h2 := ((hφ.differentiable (by norm_num) y.2).hasDerivAt.comp_hasFDerivAt y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y)))
  have hφd : HasFDerivAt (fun q : ℝ × ℝ ↦ (φ q.1 + φ q.2) / 2)
      ((deriv φ y.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv φ y.2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    have hsum := (h1.fun_add h2).const_mul (2 : ℝ)⁻¹
    have hfun : (fun q : ℝ × ℝ ↦ (φ q.1 + φ q.2) / 2) =
        fun q ↦ (2 : ℝ)⁻¹ * (φ q.1 + φ q.2) :=
      funext fun q ↦ by ring
    rw [hfun]
    exact hsum.congr_fderiv (by ext <;> simp [div_eq_mul_inv, mul_comm])
  have hψd := (hasFDerivAt_int_sub_add hψ.continuous y).const_mul (2 * a)⁻¹
  have hJd := (hasFDerivAt_tri_J hG y).const_mul (4 * a ^ 2)⁻¹
  have htot := (hφd.fun_add hψd).fun_add hJd
  change HasFDerivAt (waveUpperAux a G φ ψ) _ y at htot
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, triK1, triK2]
  ring

private lemma partialX₁_waveUpperAux {a : ℝ} {G : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ) (y : ℝ × ℝ) :
    partialX₁ (waveUpperAux a G φ ψ) y =
      deriv φ y.1 / 2 - (2 * a)⁻¹ * ψ y.1 - (4 * a ^ 2)⁻¹ * triK1 G y := by
  rw [partialX₁_apply, (hasFDerivAt_waveUpperAux hG hφ hψ y).fderiv]
  simp

private lemma partialX₂_waveUpperAux {a : ℝ} {G : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ) (y : ℝ × ℝ) :
    partialX₂ (waveUpperAux a G φ ψ) y =
      deriv φ y.2 / 2 + (2 * a)⁻¹ * ψ y.2 + (4 * a ^ 2)⁻¹ * triK2 G y := by
  rw [partialX₂_apply, (hasFDerivAt_waveUpperAux hG hφ hψ y).fderiv]
  simp

private lemma partialX₁X₂_waveUpperAux {a : ℝ} {G : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ) (y : ℝ × ℝ) :
    partialX₁X₂ (waveUpperAux a G φ ψ) y = -(4 * a ^ 2)⁻¹ * G y := by
  have hp2_eq : partialX₂ (waveUpperAux a G φ ψ) =
      fun q ↦ deriv φ q.2 / 2 + (2 * a)⁻¹ * ψ q.2 + (4 * a ^ 2)⁻¹ * triK2 G q :=
    funext (partialX₂_waveUpperAux hG hφ hψ)
  have hK2_c1 : ContDiff ℝ 1 (triK2 G) := contDiff_one_triK2 hG
  have hdiff_p2 : DifferentiableAt ℝ (partialX₂ (waveUpperAux a G φ ψ)) y := by
    rw [hp2_eq]
    have hc1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ deriv φ q.2 / 2) :=
      ((contDiff_one_deriv_of_two hφ).comp contDiff_snd).div_const 2
    have hc2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (2 * a)⁻¹ * ψ q.2) :=
      contDiff_const.mul (hψ.comp contDiff_snd)
    have hc3 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (4 * a ^ 2)⁻¹ * triK2 G q) :=
      contDiff_const.mul hK2_c1
    exact ((hc1.add hc2).add hc3).differentiable one_ne_zero y
  have hslice_at : HasDerivAt (fun t ↦ partialX₂ (waveUpperAux a G φ ψ) (t, y.2))
      (partialX₁X₂ (waveUpperAux a G φ ψ) y) y.1 := by
    simpa only [partialX₁X₂_apply, partialX₁_apply] using hasDerivAt_slice_x₁ hdiff_p2
  have hline : HasDerivAt (fun t : ℝ ↦ (t, y.2)) ((1 : ℝ), (0 : ℝ)) y.1 :=
    (hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2)
  have hK2_slice : HasDerivAt (fun t ↦ triK2 G (t, y.2)) (-G y) y.1 := by
    have hc := (hasFDerivAt_tri_K2 hG (y.1, y.2)).comp_hasDerivAt (f := fun t ↦ (t, y.2))
      y.1 hline
    change HasDerivAt (fun t ↦ triK2 G (t, y.2)) _ y.1 at hc
    exact hc.congr_deriv (by simp)
  have hrhs_at : HasDerivAt
      (fun t ↦ deriv φ y.2 / 2 + (2 * a)⁻¹ * ψ y.2 + (4 * a ^ 2)⁻¹ * triK2 G (t, y.2))
      (-(4 * a ^ 2)⁻¹ * G y) y.1 := by
    have hc := (hasDerivAt_const y.1 (deriv φ y.2 / 2 + (2 * a)⁻¹ * ψ y.2)).fun_add
      (hK2_slice.const_mul (4 * a ^ 2)⁻¹)
    exact hc.congr_deriv (by ring)
  have heq_slice : (fun t ↦ partialX₂ (waveUpperAux a G φ ψ) (t, y.2)) =
      fun t ↦ deriv φ y.2 / 2 + (2 * a)⁻¹ * ψ y.2 + (4 * a ^ 2)⁻¹ * triK2 G (t, y.2) := by
    ext t
    rw [hp2_eq]
  rw [heq_slice] at hslice_at
  exact hslice_at.unique hrhs_at

private def waveGluingH (a : ℝ) (G : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  μ (-t / a) - (φ t + φ (-t)) / 2 + (2 * a)⁻¹ * (∫ ξ in (-t)..t, ψ ξ) -
    (4 * a ^ 2)⁻¹ * triJ G (t, -t)

private lemma contDiff_two_waveGluingH {a : ℝ} {G : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ)
    (hμ : ContDiff ℝ 2 μ) :
    ContDiff ℝ 2 (waveGluingH a G φ ψ μ) := by
  have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ μ (-t / a)) :=
    hμ.comp (contDiff_id.neg.div_const a)
  have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ (φ t + φ (-t)) / 2) :=
    (hφ.add (hφ.comp contDiff_neg)).div_const 2
  have h3 : ContDiff ℝ 2 (fun t : ℝ ↦ (2 * a)⁻¹ * ∫ ξ in (-t)..t, ψ ξ) :=
    contDiff_const.mul ((contDiff_two_intInterval hψ).comp (contDiff_neg.prodMk contDiff_id))
  have h4 : ContDiff ℝ 2 (fun t : ℝ ↦ (4 * a ^ 2)⁻¹ * triJ G (t, -t)) :=
    contDiff_const.mul ((contDiff_two_triJ hG).comp (contDiff_id.prodMk contDiff_neg))
  exact ((h1.sub h2).add h3).sub h4

private lemma waveGluingH_zero_and_derivs {a : ℝ} {G : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ}
    (ha : a ≠ 0) (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 1 ψ) (hμ : ContDiff ℝ 2 μ)
    (hm0 : μ 0 = φ 0) (hm1 : deriv μ 0 = ψ 0)
    (hm2 : deriv (deriv μ) 0 = a ^ 2 * deriv (deriv φ) 0 + G (0, 0)) :
    waveGluingH a G φ ψ μ 0 = 0 ∧
      deriv (waveGluingH a G φ ψ μ) 0 = 0 ∧
      deriv (deriv (waveGluingH a G φ ψ μ)) 0 = 0 := by
  let h := waveGluingH a G φ ψ μ
  let h₁ : ℝ → ℝ := fun t ↦
    -a⁻¹ * deriv μ (-t / a) - (deriv φ t - deriv φ (-t)) / 2 +
      (2 * a)⁻¹ * (ψ (-t) + ψ t) + (4 * a ^ 2)⁻¹ * (triK1 G (t, -t) + triK2 G (t, -t))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h₁ t) t := fun t ↦ by
    have d1 : HasDerivAt (fun s : ℝ ↦ μ (-s / a)) (-a⁻¹ * deriv μ (-t / a)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / a) (-a⁻¹) t := by
        have hd := (hasDerivAt_neg t).div_const a
        simpa [div_eq_mul_inv] using hd
      exact ((hμ.differentiable (by norm_num) (-t / a)).hasDerivAt.comp t hlin).congr_deriv
        (by ring)
    have d2 : HasDerivAt (fun s : ℝ ↦ (φ s + φ (-s)) / 2) ((deriv φ t - deriv φ (-t)) / 2) t := by
      have hp := (hφ.differentiable (by norm_num) t).hasDerivAt
      have hm := (hφ.differentiable (by norm_num) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
      exact ((hp.fun_add hm).div_const 2).congr_deriv (by ring)
    have d3 : HasDerivAt (fun s : ℝ ↦ (2 * a)⁻¹ * ∫ ξ in (-s)..s, ψ ξ)
        ((2 * a)⁻¹ * (ψ (-t) + ψ t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-s, s)) ((-1 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_neg t).prodMk (hasDerivAt_id' t)
      have hc := (hasFDerivAt_int_sub_add hψ.continuous (-t, t)).comp_hasDerivAt
        (f := fun s : ℝ ↦ (-s, s)) t hlin
      refine (hc.const_mul (2 * a)⁻¹).congr_deriv ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    have d4 : HasDerivAt (fun s : ℝ ↦ (4 * a ^ 2)⁻¹ * triJ G (s, -s))
        ((4 * a ^ 2)⁻¹ * (-triK1 G (t, -t) - triK2 G (t, -t))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s, -s)) ((1 : ℝ), (-1 : ℝ)) t :=
        (hasDerivAt_id' t).prodMk (hasDerivAt_neg t)
      have hc := (hasFDerivAt_tri_J hG (t, -t)).comp_hasDerivAt
        (f := fun s : ℝ ↦ (s, -s)) t hlin
      change HasDerivAt (fun s : ℝ ↦ triJ G (s, -s)) _ t at hc
      refine (hc.const_mul (4 * a ^ 2)⁻¹).congr_deriv ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, triK1, triK2]
      ring
    exact (((d1.fun_sub d2).fun_add d3).fun_sub d4).congr_deriv (by dsimp [h₁]; ring)
  have hh₁_eq : deriv h = h₁ := funext fun t ↦ (hh_deriv t).deriv
  have h_val0 : h 0 = 0 := by
    simp only [h, waveGluingH, neg_zero, zero_div, intervalIntegral.integral_same,
      mul_zero, add_zero, sub_zero, triJ]
    linarith [hm0]
  have h₁_val0 : h₁ 0 = 0 := by
    have hk1 : triK1 G (0, 0) = 0 := by simp [triK1]
    have hk2 : triK2 G (0, 0) = 0 := by simp [triK2]
    dsimp [h₁]
    rw [neg_zero, zero_div, hm1, hk1, hk2]
    ring
  have hh₁_at0 : HasDerivAt h₁ 0 0 := by
    have d1 : HasDerivAt (fun s : ℝ ↦ -a⁻¹ * deriv μ (-s / a))
        ((a ^ 2)⁻¹ * deriv (deriv μ) 0) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / a) (-a⁻¹) 0 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_neg (0 : ℝ)).div_const a
      have hd := ((contDiff_one_deriv_of_two hμ).differentiable one_ne_zero (-0 / a)).hasDerivAt
      have hc := hd.comp (0 : ℝ) hlin
      change HasDerivAt (fun s : ℝ ↦ deriv μ (-s / a)) _ 0 at hc
      have h0_div : (- (0 : ℝ) / a) = 0 := by simp
      rw [h0_div] at hc
      exact (hc.const_mul (-a⁻¹)).congr_deriv (by field_simp [ha])
    have d2 : HasDerivAt (fun s : ℝ ↦ (deriv φ s - deriv φ (-s)) / 2)
        (deriv (deriv φ) 0) 0 := by
      have hd := ((contDiff_one_deriv_of_two hφ).differentiable one_ne_zero 0).hasDerivAt
      have hdm0 := ((contDiff_one_deriv_of_two hφ).differentiable one_ne_zero (-0)).hasDerivAt
      have hdm := hdm0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun s : ℝ ↦ deriv φ (-s)) _ 0 at hdm
      rw [neg_zero] at hdm
      exact ((hd.fun_sub hdm).div_const 2).congr_deriv (by ring)
    have d3 : HasDerivAt (fun s : ℝ ↦ (2 * a)⁻¹ * (ψ (-s) + ψ s)) 0 0 := by
      have hd := (hψ.differentiable one_ne_zero 0).hasDerivAt
      have hdm0 := (hψ.differentiable one_ne_zero (-0)).hasDerivAt
      have hdm := hdm0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun s : ℝ ↦ ψ (-s)) _ 0 at hdm
      rw [neg_zero] at hdm
      exact ((hdm.fun_add hd).const_mul (2 * a)⁻¹).congr_deriv (by ring)
    have d4 : HasDerivAt (fun s : ℝ ↦ (4 * a ^ 2)⁻¹ * (triK1 G (s, -s) + triK2 G (s, -s)))
        (-(a ^ 2)⁻¹ * G (0, 0)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s, -s)) ((1 : ℝ), (-1 : ℝ)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_neg (0 : ℝ))
      have hK1_0 := hasFDerivAt_tri_K1 hG (0, -(0 : ℝ))
      have hK2_0 := hasFDerivAt_tri_K2 hG (0, -(0 : ℝ))
      have hc1 := hK1_0.comp_hasDerivAt (f := fun s : ℝ ↦ (s, -s)) (0 : ℝ) hlin
      have hc2 := hK2_0.comp_hasDerivAt (f := fun s : ℝ ↦ (s, -s)) (0 : ℝ) hlin
      change HasDerivAt (fun s : ℝ ↦ triK1 G (s, -s)) _ 0 at hc1
      change HasDerivAt (fun s : ℝ ↦ triK2 G (s, -s)) _ 0 at hc2
      have hc1' : HasDerivAt (fun s : ℝ ↦ triK1 G (s, -s)) (-2 * G (0, 0)) 0 := by
        refine hc1.congr_deriv ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, neg_zero, intervalIntegral.integral_same,
          add_zero, mul_one, mul_neg]
        ring
      have hc2' : HasDerivAt (fun s : ℝ ↦ triK2 G (s, -s)) (-2 * G (0, 0)) 0 := by
        refine hc2.congr_deriv ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, neg_zero, intervalIntegral.integral_same,
          add_zero, mul_one, mul_neg]
        ring
      exact ((hc1'.fun_add hc2').const_mul (4 * a ^ 2)⁻¹).congr_deriv (by
        field_simp [ha]; ring)
    have hsum := ((d1.fun_sub d2).fun_add d3).fun_add d4
    refine hsum.congr_deriv ?_
    rw [hm2]
    field_simp [ha]
    ring
  refine ⟨h_val0, ?_, ?_⟩
  · rw [hh₁_eq]
    exact h₁_val0
  · rw [hh₁_eq]
    exact hh₁_at0.deriv

end AuxiliaryRegularity

/-! ### Main theorems (Section 5.1.3 sufficiency, equivalence, and non-vacuity) -/

section WaveMixedSufficiency

private lemma waveGammaInv_mem_firstQuad {a z₁ z₂ : ℝ} (ha : 0 < a)
    (hz : z₁ ≤ z₂) (hsum : 0 ≤ z₁ + z₂) :
    waveGammaInv a (z₁, z₂) ∈ firstQuad := by
  rw [mem_firstQuad_iff, waveGammaInv_apply]
  exact ⟨div_nonneg (sub_nonneg.mpr hz) (by positivity), div_nonneg hsum (by positivity)⟩

private lemma triJ_sub_split {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (y₁ m y₂ : ℝ) :
    triJ G (y₁, y₂) - triJ G (y₁, m) =
      (∫ z₁ in m..y₂, ∫ z₂ in z₁..y₂, G (z₁, z₂)) -
        ∫ z₁ in m..y₁, ∫ z₂ in m..y₂, G (z₁, z₂) := by
  have hK1_cont : Continuous (triK1 G) := (contDiff_one_triK1 hG).continuous
  have hK1_y2 : Continuous (fun z₁ : ℝ ↦ triK1 G (z₁, y₂)) :=
    hK1_cont.comp (continuous_id.prodMk continuous_const)
  have hK1_m : Continuous (fun z₁ : ℝ ↦ triK1 G (z₁, m)) :=
    hK1_cont.comp (continuous_id.prodMk continuous_const)
  have hsplit_outer : triJ G (y₁, y₂) =
      (∫ z₁ in y₁..m, triK1 G (z₁, y₂)) + ∫ z₁ in m..y₂, triK1 G (z₁, y₂) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hK1_y2.intervalIntegrable _ _) (hK1_y2.intervalIntegrable _ _)).symm
  have hinner_split : ∀ z₁ : ℝ, triK1 G (z₁, y₂) =
      triK1 G (z₁, m) + ∫ z₂ in m..y₂, G (z₁, z₂) := fun z₁ ↦ by
    have hg : Continuous (fun z₂ : ℝ ↦ G (z₁, z₂)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hstrip_cont : Continuous (fun z₁ : ℝ ↦ ∫ z₂ in m..y₂, G (z₁, z₂)) := by
    have heq : (fun z₁ : ℝ ↦ ∫ z₂ in m..y₂, G (z₁, z₂)) =
        fun z₁ ↦ triK1 G (z₁, y₂) - triK1 G (z₁, m) :=
      funext fun z₁ ↦ eq_sub_of_add_eq' (hinner_split z₁).symm
    rw [heq]
    exact hK1_y2.sub hK1_m
  have hsplit_inner : (∫ z₁ in y₁..m, triK1 G (z₁, y₂)) =
      triJ G (y₁, m) + ∫ z₁ in y₁..m, ∫ z₂ in m..y₂, G (z₁, z₂) := by
    calc ∫ z₁ in y₁..m, triK1 G (z₁, y₂)
        = ∫ z₁ in y₁..m, (triK1 G (z₁, m) + ∫ z₂ in m..y₂, G (z₁, z₂)) :=
            intervalIntegral.integral_congr fun z₁ _ ↦ hinner_split z₁
      _ = (∫ z₁ in y₁..m, triK1 G (z₁, m)) + ∫ z₁ in y₁..m, ∫ z₂ in m..y₂, G (z₁, z₂) :=
            intervalIntegral.integral_add (hK1_m.intervalIntegrable _ _)
              (hstrip_cont.intervalIntegrable _ _)
      _ = triJ G (y₁, m) + ∫ z₁ in y₁..m, ∫ z₂ in m..y₂, G (z₁, z₂) := rfl
  have hsymm : (∫ z₁ in y₁..m, ∫ z₂ in m..y₂, G (z₁, z₂)) =
      -∫ z₁ in m..y₁, ∫ z₂ in m..y₂, G (z₁, z₂) :=
    intervalIntegral.integral_symm m y₁
  rw [hsplit_outer, hsplit_inner, hsymm]
  dsimp [triJ, triK1]
  ring

private lemma waveMixedSol_eq_glued_upper {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f firstQuad)
    {x : ℝ × ℝ} (hx : x ∈ firstQuad) (hup : 0 ≤ x.2 - a * x.1) :
    waveMixedSol a f φ ψ μ x =
      waveUpperAux a (fun z ↦ extFirstQuadOne f (waveGammaInv a z))
        (extIciTwo φ) (extIciOne ψ) (waveGamma₁ a x, waveGamma₂ a x) := by
  let fE := extFirstQuadOne f
  let φE := extIciTwo φ
  let ψE := extIciOne ψ
  let G : ℝ × ℝ → ℝ := fun z ↦ fE (waveGammaInv a z)
  have hx1 : 0 ≤ x.1 := (mem_firstQuad_iff x).mp hx |>.1
  have hy1_def : waveGamma₁ a x = x.2 - a * x.1 := waveGamma₁_apply a x
  have hy2_def : waveGamma₂ a x = x.2 + a * x.1 := waveGamma₂_apply a x
  have hy1_nonneg : 0 ≤ x.2 - a * x.1 := hup
  have hy2_nonneg : 0 ≤ x.2 + a * x.1 := by nlinarith [ha, hx1]
  have hle : x.2 - a * x.1 ≤ x.2 + a * x.1 := by nlinarith [ha, hx1]
  have hψ_eq : (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψE ξ) =
      ∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hle] at hξ
    exact extIciOne_of_nonneg ψ (hy1_nonneg.trans hξ.1)
  have hG_eq : (∫ z₁ in (x.2 - a * x.1)..(x.2 + a * x.1),
        ∫ z₂ in z₁..(x.2 + a * x.1), G (z₁, z₂)) =
      ∫ z₁ in (x.2 - a * x.1)..(x.2 + a * x.1),
        ∫ z₂ in z₁..(x.2 + a * x.1), f (waveGammaInv a (z₁, z₂)) := by
    refine intervalIntegral.integral_congr fun z₁ hz₁ ↦ ?_
    rw [uIcc_of_le hle] at hz₁
    refine intervalIntegral.integral_congr fun z₂ hz₂ ↦ ?_
    rw [uIcc_of_le hz₁.2] at hz₂
    have hmem : waveGammaInv a (z₁, z₂) ∈ firstQuad :=
      waveGammaInv_mem_firstQuad ha hz₂.1 (by linarith [hy1_nonneg, hz₁.1, hz₂.1])
    exact extFirstQuadOne_of_mem f (firstQuad_eq_prod ▸ hmem)
  have htri : (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..x.1,
        ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ) =
      (4 * a ^ 2)⁻¹ * ∫ z₁ in (x.2 - a * x.1)..(x.2 + a * x.1),
        ∫ z₂ in z₁..(x.2 + a * x.1), f (waveGammaInv a (z₁, z₂)) := by
    have hf_sub : ContinuousOn f
        (Icc (0 : ℝ) (((x.2 + a * x.1) - (x.2 - a * x.1)) / (2 * a)) ×ˢ
          Icc (x.2 - a * x.1) (x.2 + a * x.1)) := by
      refine hf.mono fun p hp ↦ ?_
      rw [mem_firstQuad_iff]
      exact ⟨hp.1.1, hy1_nonneg.trans hp.2.1⟩
    have hbr := waveTriangleIntegral_eq (c := x.2 - a * x.1) (b := x.2 + a * x.1) ha hle hf_sub
    have htop : ((x.2 + a * x.1) - (x.2 - a * x.1)) / (2 * a) = x.1 := by
      field_simp [ha.ne']
      ring
    have hin : (fun τ : ℝ ↦ ∫ ξ in (x.2 - a * x.1 + a * τ)..(x.2 + a * x.1 - a * τ), f (τ, ξ)) =
        fun τ ↦ ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ) := by
      ext τ
      have hl1 : x.2 - a * x.1 + a * τ = x.2 - a * (x.1 - τ) := by ring
      have hl2 : x.2 + a * x.1 - a * τ = x.2 + a * (x.1 - τ) := by ring
      rw [hl1, hl2]
    rw [htop, hin] at hbr
    exact hbr
  rw [waveMixedSol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hup h), waveMixedUpperSol_apply,
    waveUpperAux, hy1_def, hy2_def, triJ, extIciTwo_of_nonneg φ hy1_nonneg,
    extIciTwo_of_nonneg φ hy2_nonneg, hψ_eq, hG_eq, htri]

private lemma waveMixedSol_eq_glued_lower {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ}
    (ha : 0 < a) (hf : ContDiffOn ℝ 1 f firstQuad) (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    {x : ℝ × ℝ} (hx : x ∈ firstQuad) (hlo : x.2 - a * x.1 < 0) :
    waveMixedSol a f φ ψ μ x =
      waveUpperAux a (fun z ↦ extFirstQuadOne f (waveGammaInv a z))
          (extIciTwo φ) (extIciOne ψ) (waveGamma₁ a x, waveGamma₂ a x) +
        waveGluingH a (fun z ↦ extFirstQuadOne f (waveGammaInv a z))
          (extIciTwo φ) (extIciOne ψ) (extIciTwo μ) (waveGamma₁ a x) := by
  let fE := extFirstQuadOne f
  let φE := extIciTwo φ
  let ψE := extIciOne ψ
  let μE := extIciTwo μ
  let G : ℝ × ℝ → ℝ := fun z ↦ fE (waveGammaInv a z)
  have hfE : ContDiff ℝ 1 fE := contDiff_one_extFirstQuadOne (firstQuad_eq_prod ▸ hf)
  have hG : ContDiff ℝ 1 G := hfE.comp ((contDiff_waveGammaInv a).of_le one_le_two)
  have hψE : ContDiff ℝ 1 ψE := contDiff_one_extIciOne hψ
  have hx2 : 0 ≤ x.2 := (mem_firstQuad_iff x).mp hx |>.2
  have hy1_def : waveGamma₁ a x = x.2 - a * x.1 := waveGamma₁_apply a x
  have hy2_def : waveGamma₂ a x = x.2 + a * x.1 := waveGamma₂_apply a x
  have hm_eq : -(x.2 - a * x.1) = a * x.1 - x.2 := by ring
  have hy2_eq : x.2 + a * x.1 = a * x.1 + x.2 := by ring
  have hmu_arg_eq : -(x.2 - a * x.1) / a = x.1 - x.2 / a := by
    field_simp [ha.ne']
    ring
  have hm_nonneg : 0 ≤ a * x.1 - x.2 := by linarith
  have hy2_nonneg : 0 ≤ a * x.1 + x.2 := by linarith
  have hm_le_y2 : a * x.1 - x.2 ≤ a * x.1 + x.2 := by linarith
  have hmu_arg_nonneg : 0 ≤ x.1 - x.2 / a := by
    rw [← hmu_arg_eq]
    exact div_nonneg (by linarith) ha.le
  have hψ_add : (∫ ξ in (x.2 - a * x.1)..(a * x.1 + x.2), ψE ξ) +
      (∫ ξ in (a * x.1 - x.2)..(x.2 - a * x.1), ψE ξ) =
      ∫ ξ in (a * x.1 - x.2)..(a * x.1 + x.2), ψ ξ := by
    rw [← hm_eq, ← hy2_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hψE.continuous.intervalIntegrable _ _) (hψE.continuous.intervalIntegrable _ _),
      hm_eq, hy2_eq]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hm_le_y2] at hξ
    exact extIciOne_of_nonneg ψ (hm_nonneg.trans hξ.1)
  have hJ_split := triJ_sub_split hG (x.2 - a * x.1) (a * x.1 - x.2) (a * x.1 + x.2)
  have hG_tri_eq : (∫ z₁ in (a * x.1 - x.2)..(a * x.1 + x.2),
        ∫ z₂ in z₁..(a * x.1 + x.2), G (z₁, z₂)) =
      ∫ z₁ in (a * x.1 - x.2)..(a * x.1 + x.2),
        ∫ z₂ in z₁..(a * x.1 + x.2), f (waveGammaInv a (z₁, z₂)) := by
    refine intervalIntegral.integral_congr fun z₁ hz₁ ↦ ?_
    rw [uIcc_of_le hm_le_y2] at hz₁
    refine intervalIntegral.integral_congr fun z₂ hz₂ ↦ ?_
    rw [uIcc_of_le hz₁.2] at hz₂
    have hmem : waveGammaInv a (z₁, z₂) ∈ firstQuad :=
      waveGammaInv_mem_firstQuad ha hz₂.1 (by linarith [hm_nonneg, hz₁.1, hz₂.1])
    exact extFirstQuadOne_of_mem f (firstQuad_eq_prod ▸ hmem)
  have hG_rect_eq : (∫ z₁ in (a * x.1 - x.2)..(x.2 - a * x.1),
        ∫ z₂ in (a * x.1 - x.2)..(a * x.1 + x.2), G (z₁, z₂)) =
      ∫ z₁ in (a * x.1 - x.2)..(x.2 - a * x.1),
        ∫ z₂ in (a * x.1 - x.2)..(a * x.1 + x.2), f (waveGammaInv a (z₁, z₂)) := by
    refine intervalIntegral.integral_congr fun z₁ hz₁ ↦ ?_
    rw [uIcc_of_ge (by linarith : x.2 - a * x.1 ≤ a * x.1 - x.2)] at hz₁
    refine intervalIntegral.integral_congr fun z₂ hz₂ ↦ ?_
    rw [uIcc_of_le hm_le_y2] at hz₂
    have hmem : waveGammaInv a (z₁, z₂) ∈ firstQuad :=
      waveGammaInv_mem_firstQuad ha (hz₁.2.trans hz₂.1) (by linarith [hz₁.1, hz₂.1])
    exact extFirstQuadOne_of_mem f (firstQuad_eq_prod ▸ hmem)
  have htri : (2 * a)⁻¹ * (∫ τ in (0 : ℝ)..(x.2 / a),
        ∫ ξ in (a * x.1 - x.2 + a * τ)..(a * x.1 + x.2 - a * τ), f (τ, ξ)) =
      (4 * a ^ 2)⁻¹ * ∫ z₁ in (a * x.1 - x.2)..(a * x.1 + x.2),
        ∫ z₂ in z₁..(a * x.1 + x.2), f (waveGammaInv a (z₁, z₂)) := by
    have hf_sub : ContinuousOn f
        (Icc (0 : ℝ) (((a * x.1 + x.2) - (a * x.1 - x.2)) / (2 * a)) ×ˢ
          Icc (a * x.1 - x.2) (a * x.1 + x.2)) := by
      refine hf.continuousOn.mono fun p hp ↦ ?_
      rw [mem_firstQuad_iff]
      exact ⟨hp.1.1, hm_nonneg.trans hp.2.1⟩
    have hbr := waveTriangleIntegral_eq (c := a * x.1 - x.2) (b := a * x.1 + x.2)
      ha hm_le_y2 hf_sub
    have htop : ((a * x.1 + x.2) - (a * x.1 - x.2)) / (2 * a) = x.2 / a := by
      field_simp [ha.ne']
      ring
    rw [htop] at hbr
    exact hbr
  rw [waveMixedSol_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hlo.not_ge),
    waveMixedLowerSol_apply, waveUpperAux, waveGluingH, hy1_def, hy2_def]
  dsimp only
  rw [hmu_arg_eq, hm_eq, hy2_eq]
  have hμ_val : μE (x.1 - x.2 / a) = μ (x.1 - x.2 / a) := extIciTwo_of_nonneg μ hmu_arg_nonneg
  have hφ1_val : φE (a * x.1 - x.2) = φ (a * x.1 - x.2) := extIciTwo_of_nonneg φ hm_nonneg
  have hφ2_val : φE (a * x.1 + x.2) = φ (a * x.1 + x.2) := extIciTwo_of_nonneg φ hy2_nonneg
  have h_sum_eq : (φE (x.2 - a * x.1) + φE (a * x.1 + x.2)) / 2 +
        (2 * a)⁻¹ * (∫ ξ in (x.2 - a * x.1)..(a * x.1 + x.2), ψE ξ) +
        (4 * a ^ 2)⁻¹ * triJ G (x.2 - a * x.1, a * x.1 + x.2) +
        (μE (x.1 - x.2 / a) - (φE (x.2 - a * x.1) + φE (a * x.1 - x.2)) / 2 +
          (2 * a)⁻¹ * (∫ ξ in (a * x.1 - x.2)..(x.2 - a * x.1), ψE ξ) -
          (4 * a ^ 2)⁻¹ * triJ G (x.2 - a * x.1, a * x.1 - x.2)) =
      μ (x.1 - x.2 / a) + (φ (a * x.1 + x.2) - φ (a * x.1 - x.2)) / 2 +
        (2 * a)⁻¹ * ((∫ ξ in (x.2 - a * x.1)..(a * x.1 + x.2), ψE ξ) +
          (∫ ξ in (a * x.1 - x.2)..(x.2 - a * x.1), ψE ξ)) +
        (4 * a ^ 2)⁻¹ * (triJ G (x.2 - a * x.1, a * x.1 + x.2) -
          triJ G (x.2 - a * x.1, a * x.1 - x.2)) := by
    rw [hμ_val, hφ1_val, hφ2_val]
    ring
  rw [h_sum_eq, hψ_add, hJ_split, hG_tri_eq, hG_rect_eq, mul_sub, ← htri]
  ring

/-- **Sufficiency of matching conditions (Section 5.1.3, line 411)**:
if `0 < a`, `f ∈ C¹([0, ∞)²)`, `φ, μ ∈ C²([0, ∞))`, `ψ ∈ C¹([0, ∞))`, and
`IsWaveMixedMatching a f φ ψ μ`, then `waveMixedSol a f φ ψ μ` is `C²` on `firstQuad`, solves
`∂_{x₁}² u - a² ∂_{x₂}² u = f` on `openFirstQuad`, and attains all three boundary conditions. -/
theorem waveMixed_classical_solution {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ}
    (ha : 0 < a) (hf : ContDiffOn ℝ 1 f firstQuad)
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    (hμ : ContDiffOn ℝ 2 μ (Ici 0)) (hmatch : IsWaveMixedMatching a f φ ψ μ) :
    ContDiffOn ℝ 2 (waveMixedSol a f φ ψ μ) firstQuad ∧
      (∀ x ∈ openFirstQuad,
        partialX₁X₁ (waveMixedSol a f φ ψ μ) x -
          a ^ 2 * partialX₂X₂ (waveMixedSol a f φ ψ μ) x = f x) ∧
      (∀ x₂ > 0, waveMixedSol a f φ ψ μ (0, x₂) = φ x₂) ∧
      (∀ x₂ > 0, fderivWithin ℝ (waveMixedSol a f φ ψ μ) firstQuad (0, x₂) (1, 0) = ψ x₂) ∧
      (∀ x₁ > 0, waveMixedSol a f φ ψ μ (x₁, 0) = μ x₁) := by
  obtain ⟨hm_val, hm_d1, hm_d2⟩ := (isWaveMixedMatching_iff a f φ ψ μ).mp hmatch
  let fE : ℝ × ℝ → ℝ := extFirstQuadOne f
  let φE : ℝ → ℝ := extIciTwo φ
  let ψE : ℝ → ℝ := extIciOne ψ
  let μE : ℝ → ℝ := extIciTwo μ
  let G : ℝ × ℝ → ℝ := fun z ↦ fE (waveGammaInv a z)
  have hfE : ContDiff ℝ 1 fE := contDiff_one_extFirstQuadOne (firstQuad_eq_prod ▸ hf)
  have hφE : ContDiff ℝ 2 φE := contDiff_two_extIciTwo hφ
  have hψE : ContDiff ℝ 1 ψE := contDiff_one_extIciOne hψ
  have hμE : ContDiff ℝ 2 μE := contDiff_two_extIciTwo hμ
  have hG : ContDiff ℝ 1 G := hfE.comp ((contDiff_waveGammaInv a).of_le one_le_two)
  let uPlus : ℝ × ℝ → ℝ := waveUpperAux a G φE ψE
  let h : ℝ → ℝ := waveGluingH a G φE ψE μE
  have huPlus : ContDiff ℝ 2 uPlus := contDiff_two_waveUpperAux hG hφE hψE
  have hh : ContDiff ℝ 2 h := contDiff_two_waveGluingH hG hφE hψE hμE
  have hm0 : μE 0 = φE 0 := by
    dsimp only [μE, φE]
    rw [extIciTwo_of_nonneg μ le_rfl, extIciTwo_of_nonneg φ le_rfl]
    exact hm_val
  have hm1 : deriv μE 0 = ψE 0 := by
    dsimp only [μE, ψE]
    rw [deriv_extIciTwo_of_nonneg hμ le_rfl, extIciOne_of_nonneg ψ le_rfl]
    exact hm_d1
  have hm2 : deriv (deriv μE) 0 = a ^ 2 * deriv (deriv φE) 0 + G (0, 0) := by
    have hG0 : G (0, 0) = f (0, 0) := by
      dsimp only [G, fE]
      rw [waveGammaInv_apply]
      simp only [sub_zero, zero_div, add_zero]
      exact extFirstQuadOne_of_mem f ⟨le_rfl, le_rfl⟩
    dsimp only [μE, φE]
    rw [deriv_deriv_extIciTwo_of_nonneg hμ le_rfl, deriv_deriv_extIciTwo_of_nonneg hφ le_rfl, hG0]
    exact hm_d2
  obtain ⟨hh0, hh1, hh2⟩ := waveGluingH_zero_and_derivs ha.ne' hG hφE hψE hμE hm0 hm1 hm2
  let k : ℝ → ℝ := fun t ↦ if 0 ≤ t then 0 else h t
  have hk : ContDiff ℝ 2 k := contDiff_two_piecewise_zero_left hh hh0 hh1 hh2
  let v : ℝ × ℝ → ℝ := fun y ↦ uPlus y + k y.1
  have hv : ContDiff ℝ 2 v := huPlus.add (hk.comp contDiff_fst)
  let vFull : ℝ × ℝ → ℝ := fun x ↦ v (waveGamma₁ a x, waveGamma₂ a x)
  have hvFull : ContDiff ℝ 2 vFull := hv.comp (contDiff_waveGamma a)
  have hsol_eq : ∀ x ∈ firstQuad, waveMixedSol a f φ ψ μ x = vFull x := by
    intro x hx
    dsimp only [vFull, v]
    by_cases hup : 0 ≤ x.2 - a * x.1
    · have hk0 : k (waveGamma₁ a x) = 0 := by
        rw [waveGamma₁_apply]
        simp [k, hup]
      rw [hk0, add_zero]
      exact waveMixedSol_eq_glued_upper ha hf.continuousOn hx hup
    · have hlo : x.2 - a * x.1 < 0 := lt_of_not_ge hup
      have hk1 : k (waveGamma₁ a x) = h (waveGamma₁ a x) := by
        rw [waveGamma₁_apply]
        simp [k, hup]
      rw [hk1]
      exact waveMixedSol_eq_glued_lower ha hf hψ hx hlo
  have h_c2 : ContDiffOn ℝ 2 (waveMixedSol a f φ ψ μ) firstQuad :=
    hvFull.contDiffOn.congr fun x hx ↦ hsol_eq x hx
  have hk_p2 : ∀ q : ℝ × ℝ, partialX₂ (fun y : ℝ × ℝ ↦ k y.1) q = 0 := fun q ↦ by
    have hd : HasFDerivAt (fun y : ℝ × ℝ ↦ k y.1)
        (deriv k q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (hk.differentiable (by norm_num) q.1).hasDerivAt.comp_hasFDerivAt q
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    rw [partialX₂_apply, hd.fderiv]
    simp
  have hv_p2 : partialX₂ v = partialX₂ uPlus := by
    ext q
    change partialX₂ (fun y ↦ uPlus y + k y.1) q = partialX₂ uPlus q
    rw [partialX₂_add (v := fun y : ℝ × ℝ ↦ k y.1) (huPlus.differentiable (by norm_num) q)
      ((hk.differentiable (by norm_num) q.1).comp q differentiableAt_fst), hk_p2 q, add_zero]
  have hv_pde : ∀ y : ℝ × ℝ, partialX₁X₂ v y = -(4 * a ^ 2)⁻¹ * G y := fun y ↦ by
    rw [partialX₁X₂_apply, hv_p2, ← partialX₁X₂_apply]
    exact partialX₁X₂_waveUpperAux hG hφE hψE y
  have h_pde : ∀ x ∈ openFirstQuad,
      partialX₁X₁ (waveMixedSol a f φ ψ μ) x -
        a ^ 2 * partialX₂X₂ (waveMixedSol a f φ ψ μ) x = f x := by
    intro x hx
    have hnhds : openFirstQuad ∈ 𝓝 x := isOpen_openFirstQuad.mem_nhds hx
    have hev : waveMixedSol a f φ ψ μ =ᶠ[𝓝 x] vFull :=
      Filter.eventually_of_mem hnhds fun y hy ↦ hsol_eq y (openFirstQuad_subset_firstQuad hy)
    rw [partialX₁X₁_congr_nhds hev, partialX₂X₂_congr_nhds hev, ← hyperbolicOp_wave_eq]
    have hd := isCharDiffeoOn_wave ha isOpen_univ isOpen_univ (mapsTo_univ _ _) (mapsTo_univ _ _)
    have hcomp := hyperbolicOp_comp_eq (isCharacteristicOn_wave₁ a univ)
      (isCharacteristicOn_wave₂ a univ) hd hvFull.contDiffOn (mem_univ x)
    have huv : vFull ∘ waveGammaInv a = v := by
      ext y
      dsimp only [Function.comp_def, vFull]
      rw [waveGamma_rightInv ha.ne' y]
    rw [betaCoeff_wave, hyperbolicOp_wave_gamma₁, hyperbolicOp_wave_gamma₂,
      zero_mul, zero_mul, add_zero, add_zero, huv, hv_pde] at hcomp
    have hGx : G (waveGamma₁ a x, waveGamma₂ a x) = f x := by
      dsimp only [G, fE]
      rw [waveGamma_leftInv ha.ne' x]
      exact extFirstQuadOne_of_mem f (firstQuad_eq_prod ▸ openFirstQuad_subset_firstQuad hx)
    rw [hcomp, hGx]
    field_simp [ha.ne']
  have h_bc1 : ∀ x₂ > 0, waveMixedSol a f φ ψ μ (0, x₂) = φ x₂ := fun x₂ hx₂ ↦ by
    rw [waveMixedSol_apply]
    split_ifs with h
    · rw [waveMixedUpperSol_apply]
      simp only [mul_zero, sub_zero, add_zero, intervalIntegral.integral_same]
      ring
    · exfalso
      exact h (by linarith)
  have h_bc2 : ∀ x₂ > 0,
      fderivWithin ℝ (waveMixedSol a f φ ψ μ) firstQuad (0, x₂) (1, 0) = ψ x₂ := fun x₂ hx₂ ↦ by
    have hmem : (0, x₂) ∈ firstQuad := (mem_firstQuad_iff _).mpr ⟨le_rfl, hx₂.le⟩
    have hfw : fderivWithin ℝ (waveMixedSol a f φ ψ μ) firstQuad (0, x₂) =
        fderivWithin ℝ vFull firstQuad (0, x₂) :=
      fderivWithin_congr (fun y hy ↦ hsol_eq y hy) (hsol_eq (0, x₂) hmem)
    have hfw2 : fderivWithin ℝ vFull firstQuad (0, x₂) = fderiv ℝ vFull (0, x₂) :=
      ((hvFull.differentiable (by norm_num) (0, x₂)).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_firstQuad (0, x₂) hmem)
    rw [hfw, hfw2, ← partialX₁_apply]
    have hcomp := partialX₁_comp (u := v) (Φ := fun y ↦ (waveGamma₁ a y, waveGamma₂ a y))
      (x := (0, x₂)) (hv.differentiable (by norm_num) _)
      ((contDiff_waveGamma a).differentiable (by norm_num) _)
    change partialX₁ vFull (0, x₂) = _ at hcomp
    have hg1_p1 : partialX₁ (waveGamma₁ a) (0, x₂) = -a := by
      have hd : HasFDerivAt (waveGamma₁ a)
          (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x₂) := by
        have h : waveGamma₁ a = fun y : ℝ × ℝ ↦ y.2 - a * y.1 := waveGamma₁_def a
        rw [h]
        exact (hasFDerivAt_snd (𝕜 := ℝ) (p := (0, x₂))).sub
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0, x₂))).const_mul a)
      rw [partialX₁_apply, hd.fderiv]
      simp
    have hg2_p1 : partialX₁ (waveGamma₂ a) (0, x₂) = a := by
      have hd : HasFDerivAt (waveGamma₂ a)
          (ContinuousLinearMap.snd ℝ ℝ ℝ + a • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x₂) := by
        have h : waveGamma₂ a = fun y : ℝ × ℝ ↦ y.2 + a * y.1 := waveGamma₂_def a
        rw [h]
        exact (hasFDerivAt_snd (𝕜 := ℝ) (p := (0, x₂))).add
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0, x₂))).const_mul a)
      rw [partialX₁_apply, hd.fderiv]
      simp
    have hγ0 : (waveGamma₁ a (0, x₂), waveGamma₂ a (0, x₂)) = (x₂, x₂) := by
      simp [waveGamma₁_apply, waveGamma₂_apply]
    have hk_p1 : partialX₁ (fun y : ℝ × ℝ ↦ k y.1) (x₂, x₂) = 0 := by
      have hev : (fun y : ℝ × ℝ ↦ k y.1) =ᶠ[𝓝 (x₂, x₂)] fun _ ↦ (0 : ℝ) := by
        have hopen : IsOpen {y : ℝ × ℝ | 0 < y.1} := isOpen_lt continuous_const continuous_fst
        filter_upwards [hopen.mem_nhds hx₂] with y hy
        simp [k, hy.le]
      rw [partialX₁_congr_nhds hev, partialX₁_const]
    have hv_p1 : partialX₁ v (x₂, x₂) = partialX₁ uPlus (x₂, x₂) := by
      have hk_diff : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ k y.1) (x₂, x₂) :=
        (hk.comp contDiff_fst).differentiable (by norm_num) (x₂, x₂)
      change partialX₁ (fun y ↦ uPlus y + k y.1) (x₂, x₂) = _
      rw [partialX₁_add (huPlus.differentiable (by norm_num) (x₂, x₂)) hk_diff, hk_p1, add_zero]
    have hK1_0 : triK1 G (x₂, x₂) = 0 := by simp [triK1]
    have hK2_0 : triK2 G (x₂, x₂) = 0 := by simp [triK2]
    rw [hcomp, hg1_p1, hg2_p1, hγ0, hv_p1, hv_p2, partialX₁_waveUpperAux hG hφE hψE,
      partialX₂_waveUpperAux hG hφE hψE, hK1_0, hK2_0]
    dsimp only [ψE]
    rw [extIciOne_of_nonneg ψ hx₂.le]
    field_simp [ha.ne']
    ring
  have h_bc3 : ∀ x₁ > 0, waveMixedSol a f φ ψ μ (x₁, 0) = μ x₁ := fun x₁ hx₁ ↦ by
    have hneg : ¬(0 ≤ (0 : ℝ) - a * x₁) := by nlinarith [ha, hx₁]
    rw [waveMixedSol_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), waveMixedLowerSol_apply]
    simp only [zero_div, sub_zero, add_zero, intervalIntegral.integral_same, mul_zero, sub_self,
      intervalIntegral.integral_zero]
  exact ⟨h_c2, h_pde, h_bc1, h_bc2, h_bc3⟩

/-- **Necessary and sufficient conditions for classical `C²([0, ∞)²)` solvability (line 411)**:
`IsWaveMixedMatching a f φ ψ μ` holds if and only if there exists a classical `C²(firstQuad)`
solution to the first mixed problem (5.3). -/
theorem waveMixed_matching_iff {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ}
    (ha : 0 < a) (hf : ContDiffOn ℝ 1 f firstQuad)
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hψ : ContDiffOn ℝ 1 ψ (Ici 0))
    (hμ : ContDiffOn ℝ 2 μ (Ici 0)) :
    IsWaveMixedMatching a f φ ψ μ ↔
      ∃ u : ℝ × ℝ → ℝ,
        ContDiffOn ℝ 2 u firstQuad ∧
        (∀ x ∈ openFirstQuad, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = f x) ∧
        (∀ x₂ > 0, u (0, x₂) = φ x₂) ∧
        (∀ x₂ > 0, fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = ψ x₂) ∧
        (∀ x₁ > 0, u (x₁, 0) = μ x₁) := by
  constructor
  · intro hmatch
    exact ⟨waveMixedSol a f φ ψ μ, waveMixed_classical_solution ha hf hφ hψ hμ hmatch⟩
  · rintro ⟨u, hu_smooth, hu_pde, hu_bc₁, hu_bc₂, hu_bc₃⟩
    exact waveMixed_matching_necessary ha hf.continuousOn hφ hψ hμ hu_smooth hu_pde
      hu_bc₁ hu_bc₂ hu_bc₃

/-- Non-vacuity witness: all hypotheses and conclusions of `waveMixed_classical_solution` hold
jointly on the concrete tuple `a = 1`, `f = fun _ ↦ 2`, `φ = fun _ ↦ 0`, `ψ = fun _ ↦ 0`,
`μ = fun t ↦ t ^ 2`. -/
theorem waveMixed_nonvacuity :
    (0 : ℝ) < 1 ∧
      ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (2 : ℝ)) firstQuad ∧
      ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) ∧
      ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) ∧
      ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ici 0) ∧
      IsWaveMixedMatching 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
        (fun t ↦ t ^ 2) ∧
      let u := waveMixedSol 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
        (fun t ↦ t ^ 2)
      ContDiffOn ℝ 2 u firstQuad ∧
        (∀ x ∈ openFirstQuad, partialX₁X₁ u x - 1 ^ 2 * partialX₂X₂ u x = 2) ∧
        (∀ x₂ > 0, u (0, x₂) = 0) ∧
        (∀ x₂ > 0, fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = 0) ∧
        (∀ x₁ > 0, u (x₁, 0) = x₁ ^ 2) := by
  have ha : (0 : ℝ) < 1 := one_pos
  have hf : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (2 : ℝ)) firstQuad := contDiffOn_const
  have hφ : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) := contDiffOn_const
  have hψ : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) := contDiffOn_const
  have hμ : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ici 0) := (contDiff_id.pow 2).contDiffOn
  have hμ_d1 : ∀ t ∈ Ici (0 : ℝ), derivWithin (fun s : ℝ ↦ s ^ 2) (Ici 0) t = 2 * t := by
    intro t ht
    have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * t) (Ici 0) t := by
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
    exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hμ_d2 : derivWithin (derivWithin (fun s : ℝ ↦ s ^ 2) (Ici 0)) (Ici 0) 0 = 2 := by
    have hd : HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 (Ici 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).hasDerivWithinAt
    have hcongr : HasDerivWithinAt (derivWithin (fun s : ℝ ↦ s ^ 2) (Ici 0)) 2 (Ici 0) 0 :=
      hd.congr (fun t ht ↦ hμ_d1 t ht) (hμ_d1 0 le_rfl)
    exact hcongr.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hφ_d1 : ∀ t ∈ Ici (0 : ℝ), derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) t = 0 := by
    intro t ht
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hφ_d2 : derivWithin (derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0)) (Ici 0) 0 = 0 := by
    have hd : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
    have hcongr : HasDerivWithinAt (derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0)) 0 (Ici 0) 0 :=
      hd.congr (fun t ht ↦ hφ_d1 t ht) (hφ_d1 0 le_rfl)
    exact hcongr.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hmatch : IsWaveMixedMatching 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (0 : ℝ))
      (fun _ ↦ (0 : ℝ)) (fun t ↦ t ^ 2) := by
    rw [isWaveMixedMatching_iff]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [hμ_d1 0 le_rfl]
      norm_num
    · rw [hμ_d2, hφ_d2]
      norm_num
  exact ⟨ha, hf, hφ, hψ, hμ, hmatch, waveMixed_classical_solution ha hf hφ hψ hμ hmatch⟩

end WaveMixedSufficiency

end Papers.arxiv_2204_09408

end
