module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Formation of
  singularities for a family of 1D quasilinear wave equations", arXiv:2203.04807 (v1),
  https://arxiv.org/abs/2203.04807. Public domain dedication under CC0 1.0
  (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
  https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
  Lean 4; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2203_04807.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Second-Order and Riemann-Derivative Continuity Helpers

Joint continuity lemmas for second partial derivatives (`dtt`, `dtx`, `dxt`, `dxx`) and first
derivatives of the Riemann variables (`dt (riemannR c u)`, `dt (riemannS c u)`,
`dx (riemannR c u)`, `dx (riemannS c u)`) for `C^2` classical wave solutions.
-/

public section

noncomputable section

open Filter Function Set Topology

namespace Papers.arxiv_2203_04807

private lemma continuousOn_snd_fderiv_eval {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) (v w : ℝ × ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) p v w) (I ×ˢ univ) := by
  intro p hp
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ (uncurry f))) p :=
    (((hf p.1 hp.1 p.2).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  have hv : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) q v) p :=
    ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v).continuous.continuousAt).comp h2
  exact (((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt).comp hv).continuousWithinAt

lemma continuousOn_dtt_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dtt f)) (I ×ˢ univ) := by
  refine (continuousOn_snd_fderiv_eval hf (1, 0) (1, 0)).congr fun p hp ↦ ?_
  have hfp := hf p.1 hp.1 p.2
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) p :=
    (hfp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (uncurry f) q := hfp.eventually (by norm_num)
  have hA : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (uncurry f) q (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) p)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp p hfd_diff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ dt f s p.2)
      (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (1, 0)) p.1 := by
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (uncurry f) (s, p.2) (1, 0))
        (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (1, 0)) p.1 := by
      convert (hA.comp p.1
        ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
          (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt using 1
      · rfl
      · simp
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with s hs
    have hs' : ContDiffAt ℝ 2 (uncurry f) (s, p.2) := hs
    have hd := hs'.differentiableAt (by norm_num)
    have ht := (hd.hasFDerivAt.comp s
      ((hasDerivAt_id' s).hasFDerivAt.prodMk
        (hasDerivAt_const s p.2).hasFDerivAt)).hasDerivAt
    rw [dt_apply]; exact ht.deriv.trans (by simp)
  rw [uncurry_apply_pair, dtt_apply, dt_apply, h1.deriv]

lemma continuousOn_dtx_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dtx f)) (I ×ˢ univ) := by
  refine (continuousOn_snd_fderiv_eval hf (1, 0) (0, 1)).congr fun p hp ↦ ?_
  have hfp := hf p.1 hp.1 p.2
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) p :=
    (hfp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (uncurry f) q := hfp.eventually (by norm_num)
  have hA : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (uncurry f) q (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) p)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp p hfd_diff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ dx f s p.2)
      (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (0, 1)) p.1 := by
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (uncurry f) (s, p.2) (0, 1))
        (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (0, 1)) p.1 := by
      convert (hA.comp p.1
        ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
          (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt using 1
      · rfl
      · simp
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with s hs
    have hs' : ContDiffAt ℝ 2 (uncurry f) (s, p.2) := hs
    have hd := hs'.differentiableAt (by norm_num)
    have hx := (hd.hasFDerivAt.comp p.2
      ((hasDerivAt_const p.2 s).hasFDerivAt.prodMk
        (hasDerivAt_id' p.2).hasFDerivAt)).hasDerivAt
    rw [dx_apply]; exact hx.deriv.trans (by simp)
  rw [uncurry_apply_pair, dtx_apply, dt_apply, h1.deriv]

lemma continuousOn_dxt_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dxt f)) (I ×ˢ univ) := by
  refine (continuousOn_dtx_of_contDiffAt hf).congr fun p hp ↦ ?_
  exact (dtx_eq_dxt (hf p.1 hp.1 p.2)).symm

lemma continuousOn_dxx_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dxx f)) (I ×ˢ univ) := by
  refine (continuousOn_snd_fderiv_eval hf (0, 1) (0, 1)).congr fun p hp ↦ ?_
  have hfp := hf p.1 hp.1 p.2
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) p :=
    (hfp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (uncurry f) q := hfp.eventually (by norm_num)
  have hA : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (uncurry f) q (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) p)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp p hfd_diff.hasFDerivAt
  have h1 : HasDerivAt (fun y ↦ dx f p.1 y)
      (fderiv ℝ (fderiv ℝ (uncurry f)) p (0, 1) (0, 1)) p.2 := by
    have hcomp : HasDerivAt (fun y ↦ fderiv ℝ (uncurry f) (p.1, y) (0, 1))
        (fderiv ℝ (fderiv ℝ (uncurry f)) p (0, 1) (0, 1)) p.2 := by
      convert (hA.comp p.2
        ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
          (hasDerivAt_id' p.2).hasFDerivAt)).hasDerivAt using 1
      · rfl
      · simp
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with y hy
    have hy' : ContDiffAt ℝ 2 (uncurry f) (p.1, y) := hy
    have hd := hy'.differentiableAt (by norm_num)
    have hx := (hd.hasFDerivAt.comp y
      ((hasDerivAt_const y p.1).hasFDerivAt.prodMk
        (hasDerivAt_id' y).hasFDerivAt)).hasDerivAt
    rw [dx_apply]; exact hx.deriv.trans (by simp)
  rw [uncurry_apply_pair, dxx_apply, dx_apply, h1.deriv]

lemma hasDerivAt_add_deriv {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t + g t) (deriv (fun t ↦ f t + g t) x) x := by
  have h : HasDerivAt (fun t ↦ f t + g t) (f' + g') x := by convert hf.add hg
  rwa [h.deriv]

lemma hasDerivAt_sub_deriv {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t - g t) (deriv (fun t ↦ f t - g t) x) x := by
  have h : HasDerivAt (fun t ↦ f t - g t) (f' - g') x := by convert hf.sub hg
  rwa [h.deriv]

lemma deriv_add_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    deriv (fun t ↦ f t + g t) x = f' + g' :=
  (hf.add hg).deriv

lemma deriv_sub_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    deriv (fun t ↦ f t - g t) x = f' - g' :=
  (hf.sub hg).deriv

lemma continuousOn_dt_riemannR_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u)
    (hc' : ContinuousOn (fun p : ℝ × ℝ ↦ deriv c (uncurry u p)) (I ×ˢ univ)) :
    ContinuousOn (uncurry (dt (riemannR c u))) (I ×ˢ univ) := by
  have hdtt := continuousOn_dtt_of_contDiffAt hsol.contDiffAt_u
  have hdtx := continuousOn_dtx_of_contDiffAt hsol.contDiffAt_u
  have hdtu := continuousOn_uncurry_dt_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc := hsol.continuousOn_c_comp
  refine ((hdtt.add ((hc'.mul hdtu).mul hdxu)).add (hc.mul hdtx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dtt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun s ↦ c (u s p.2) * dx u s p.2)
        (deriv c (u p.1 p.2) * dt u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dtx u p.1 p.2)
        p.1 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.1
      (hasDerivAt_dt_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dtx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.add_apply, Pi.mul_apply]
  rw [dt_apply]
  simp only [riemannR_apply]
  rw [deriv_add_eq h1 h2]
  ring

lemma continuousOn_dt_riemannS_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u)
    (hc' : ContinuousOn (fun p : ℝ × ℝ ↦ deriv c (uncurry u p)) (I ×ˢ univ)) :
    ContinuousOn (uncurry (dt (riemannS c u))) (I ×ˢ univ) := by
  have hdtt := continuousOn_dtt_of_contDiffAt hsol.contDiffAt_u
  have hdtx := continuousOn_dtx_of_contDiffAt hsol.contDiffAt_u
  have hdtu := continuousOn_uncurry_dt_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc := hsol.continuousOn_c_comp
  refine ((hdtt.sub ((hc'.mul hdtu).mul hdxu)).sub (hc.mul hdtx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dtt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun s ↦ c (u s p.2) * dx u s p.2)
        (deriv c (u p.1 p.2) * dt u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dtx u p.1 p.2)
        p.1 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.1
      (hasDerivAt_dt_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dtx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.sub_apply, Pi.mul_apply]
  rw [dt_apply]
  simp only [riemannS_apply]
  rw [deriv_sub_eq h1 h2]
  ring

lemma continuousOn_dx_riemannR_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u)
    (hc' : ContinuousOn (fun p : ℝ × ℝ ↦ deriv c (uncurry u p)) (I ×ˢ univ)) :
    ContinuousOn (uncurry (dx (riemannR c u))) (I ×ˢ univ) := by
  have hdxt := continuousOn_dxt_of_contDiffAt hsol.contDiffAt_u
  have hdxx := continuousOn_dxx_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc := hsol.continuousOn_c_comp
  refine ((hdxt.add ((hc'.mul hdxu).mul hdxu)).add (hc.mul hdxx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun y ↦ c (u p.1 y) * dx u p.1 y)
        (deriv c (u p.1 p.2) * dx u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dxx u p.1 p.2)
        p.2 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.2
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dxx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  rw [dx_apply]
  simp only [riemannR_apply]
  rw [deriv_add_eq h1 h2]
  ring

lemma continuousOn_dx_riemannS_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u)
    (hc' : ContinuousOn (fun p : ℝ × ℝ ↦ deriv c (uncurry u p)) (I ×ˢ univ)) :
    ContinuousOn (uncurry (dx (riemannS c u))) (I ×ˢ univ) := by
  have hdxt := continuousOn_dxt_of_contDiffAt hsol.contDiffAt_u
  have hdxx := continuousOn_dxx_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc := hsol.continuousOn_c_comp
  refine ((hdxt.sub ((hc'.mul hdxu).mul hdxu)).sub (hc.mul hdxx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun y ↦ c (u p.1 y) * dx u p.1 y)
        (deriv c (u p.1 p.2) * dx u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dxx u p.1 p.2)
        p.2 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.2
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dxx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [dx_apply]
  simp only [riemannS_apply]
  rw [deriv_sub_eq h1 h2]
  ring

end Papers.arxiv_2203_04807
