module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v1), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01585.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Green's First and Second Identities on the $45^\circ$ Rest Fluid Triangle

Establishes Green's first and second identities and zero normal-flux across the flat rest surface
$[-B, B] \times \{B\}$ for harmonic potentials in the $45^\circ$ wedge $\mathcal{W}$ satisfying
the homogeneous Neumann boundary condition on $\partial\mathcal{W}$. These identities underlie
normal-mode orthogonality, zero average of surface eigenfunctions (§2.5), and approximate volume
conservation (Proposition 2.5 / Appendix Equation `(5.12)`).

## Main declarations

- `Papers.arxiv_2205_01585.green_second_identity_restTriangle`:
  $\int_{-B}^B u(s, B)\,\partial_y v(s, B)\,ds = \int_{-B}^B \partial_y u(s, B)\,v(s, B)\,ds$.
- `Papers.arxiv_2205_01585.integral_partialY_restSurface_eq_zero`:
  $\int_{-B}^B \partial_y V(s, B)\,ds = 0$.
- `Papers.arxiv_2205_01585.green_first_identity_restTriangle`:
  $\int_{-B}^B u(s, B)\,\partial_y u(s, B)\,ds = \int_0^B \int_{-y}^y \|\nabla u(x, y)\|^2\,dx\,dy$.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.5 (lines 829--835): symmetry of $\hat\partial_y$,
  mode orthogonality by Green's identity, and zero-average property of $\xi_n$.
- `Beach-Model-1-May19-2022-Text.tex`, Appendix Equation `(5.12)` (lines 2314--2318):
  $\int_{-B}^B \partial_y V(s, B)\,ds = 0$ by Green's identity on the rest triangle.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Real InnerProductSpace Topology

/-- Composition helper avoiding curried higher-order unification on `point2`. -/
private lemma continuousAt_comp_plane {X : Type*} [TopologicalSpace X]
    {f : Plane → ℝ} {p : X → Plane} {x : X}
    (hp : ContinuousAt p x) (hf : ContinuousAt f (p x)) :
    ContinuousAt (fun z ↦ f (p z)) x :=
  ContinuousAt.comp hf hp

/-- Rescaling identity $\int_{-y}^y f(x)\,dx = y \int_{-1}^1 f(y t)\,dt$ for all
$y \in \mathbb{R}$. -/
private lemma intervalIntegral_neg_self_eq_mul_unit (y : ℝ) (f : ℝ → ℝ) :
    (∫ x in (-y)..y, f x) = y * ∫ t in (-1 : ℝ)..1, f (y * t) := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have h := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) f hy
    simp only [mul_neg, mul_one, smul_eq_mul] at h
    rw [← inv_mul_eq_iff_eq_mul₀ hy]
    exact h.symm

/-- Continuity on `[0, B]` of a parametric slice integral `y ↦ y * ∫ t in (-1)..1, H([y*t, y])`. -/
private lemma continuousOn_wedge_slice {B : ℝ} {H : Plane → ℝ}
    (hH : ContinuousOn H (restTriangle B)) :
    ContinuousOn (fun y ↦ y * ∫ t in (-1 : ℝ)..1, H (point2 (y * t) y)) (Icc 0 B) := by
  refine continuousOn_id.mul ?_
  let rect : Set (ℝ × ℝ) := Icc 0 B ×ˢ Icc (-1 : ℝ) 1
  have hrect_compact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  let G : ℝ × ℝ → ℝ := fun q ↦ H (point2 (q.1 * q.2) q.1)
  have hGcont : ContinuousOn G rect := by
    refine hH.comp (continuous_point2 (continuous_fst.mul continuous_snd)
      continuous_fst).continuousOn ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    simp only [mem_restTriangle_iff, point2_zero_apply, point2_one_apply, abs_mul,
      abs_of_nonneg hy.1]
    exact ⟨mul_le_of_le_one_right hy.1 (abs_le.mpr ht), hy.2⟩
  have hGunif : UniformContinuousOn G rect :=
    hrect_compact.uniformContinuousOn_of_continuous hGcont
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hGunif (ε / 3) (by positivity)
  refine ⟨δ, hδpos, fun η hη hdist ↦ ?_⟩
  have hint_η : IntervalIntegrable (fun t ↦ G (η, t)) volume (-1) 1 := by
    refine (hGcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hη, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hint_y : IntervalIntegrable (fun t ↦ G (y, t)) volume (-1) 1 := by
    refine (hGcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hy, ht⟩)).intervalIntegrable_of_Icc (by norm_num)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_η hint_y]
  have hle : ‖∫ t in (-1 : ℝ)..1, (G (η, t) - G (y, t))‖ ≤ (ε / 3) * |1 - (-1 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht' : t ∈ Icc (-1 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num)] at ht
      exact Ioc_subset_Icc_self ht
    have hd : dist (η, t) (y, t) < δ := by
      simpa [Prod.dist_eq] using hdist
    exact le_of_lt (by simpa [Real.dist_eq] using hδ (η, t) ⟨hη, ht'⟩ (y, t) ⟨hy, ht'⟩ hd)
  rw [Real.norm_eq_abs] at hle
  have htwo : |1 - (-1 : ℝ)| = 2 := by norm_num
  rw [htwo] at hle
  linarith

/-- Differentiating a $C^1$ slice integral $y \mapsto y \int_{-1}^1 H([y t, y])\,dt$ for $y > 0$
when $H$ is $C^1$ at every point of an open neighborhood $U$ of $[-y, y] \times \{y\}$. -/
private lemma hasDerivAt_wedge_slice {U : Set Plane} (hU : IsOpen U)
    {H : Plane → ℝ} {y : ℝ} (hy : 0 < y)
    (hsubU : ∀ t ∈ Icc (-1 : ℝ) 1, point2 (y * t) y ∈ U)
    (hH : ∀ p ∈ U, ContDiffAt ℝ 1 H p) :
    HasDerivAt (fun η ↦ η * ∫ t in (-1 : ℝ)..1, H (point2 (η * t) η))
      (H (point2 y y) + H (point2 (-y) y) +
        y * ∫ t in (-1 : ℝ)..1, partialY H (point2 (y * t) y)) y := by
  have hslice_cont : Continuous (fun t : ℝ ↦ point2 (y * t) y) :=
    continuous_point2 (continuous_const.mul continuous_id) continuous_const
  have hcompact : IsCompact ((fun t : ℝ ↦ point2 (y * t) y) '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image hslice_cont
  have hsub : (fun t : ℝ ↦ point2 (y * t) y) '' Icc (-1 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hsubU t ht
  obtain ⟨δ, hδpos, hδ⟩ := hcompact.exists_thickening_subset_open hU hsub
  let r₀ : ℝ := min (y / 2) (δ / 4)
  have hr₀ : 0 < r₀ := lt_min (half_pos hy) (by positivity)
  have hmemU : ∀ η ∈ Metric.closedBall y r₀, ∀ t ∈ Icc (-1 : ℝ) 1,
      ContDiffAt ℝ 1 H (point2 (η * t) η) := by
    intro η hη t ht
    apply hH
    apply hδ
    rw [Metric.mem_thickening_iff]
    refine ⟨point2 (y * t) y, ⟨t, ht, rfl⟩, ?_⟩
    have hdist_η : |η - y| ≤ r₀ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hη
    have ht_abs : |t| ≤ 1 := abs_le.mpr ht
    have h1_abs : |η * t - y * t| ≤ r₀ := by
      calc |η * t - y * t| = |η - y| * |t| := by rw [← sub_mul, abs_mul]
        _ ≤ r₀ * 1 := mul_le_mul hdist_η ht_abs (abs_nonneg _) hr₀.le
        _ = r₀ := mul_one _
    have h1 : (η * t - y * t) ^ 2 ≤ r₀ ^ 2 := by
      exact sq_le_sq.mpr (by rwa [abs_of_pos hr₀])
    have h2 : (η - y) ^ 2 ≤ r₀ ^ 2 := by
      exact sq_le_sq.mpr (by rwa [abs_of_pos hr₀])
    have hsq : dist (point2 (η * t) η) (point2 (y * t) y) ^ 2 ≤ 2 * r₀ ^ 2 := by
      rw [dist_eq_norm, ← point2_sub, norm_sq_point2]
      linarith
    have hrδ : r₀ ≤ δ / 4 := min_le_right _ _
    have hlt_sq : dist (point2 (η * t) η) (point2 (y * t) y) ^ 2 < δ ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := point2 (η * t) η) (y := point2 (y * t) y)]
  let Kbox : Set (ℝ × ℝ) := Metric.closedBall y r₀ ×ˢ Icc (-1 : ℝ) 1
  have hKbox_compact : IsCompact Kbox := (isCompact_closedBall y r₀).prod isCompact_Icc
  let gDeriv : ℝ × ℝ → ℝ := fun q ↦
    partialX H (point2 (q.1 * q.2) q.1) * q.2 + partialY H (point2 (q.1 * q.2) q.1)
  have hgDeriv_cont : ContinuousOn gDeriv Kbox := by
    intro q hq
    have hcd := hmemU q.1 hq.1 q.2 hq.2
    have hp : ContinuousAt (fun z : ℝ × ℝ ↦ point2 (z.1 * z.2) z.1) q :=
      (continuous_point2 (continuous_fst.mul continuous_snd) continuous_fst).continuousAt
    have hcx : ContinuousAt (fun z : ℝ × ℝ ↦ partialX H (point2 (z.1 * z.2) z.1)) q :=
      continuousAt_comp_plane hp (contDiffAt_partialX (k := 0) hcd).continuousAt
    have hcy : ContinuousAt (fun z : ℝ × ℝ ↦ partialY H (point2 (z.1 * z.2) z.1)) q :=
      continuousAt_comp_plane hp (contDiffAt_partialY (k := 0) hcd).continuousAt
    exact ((hcx.mul continuousAt_snd).add hcy).continuousWithinAt
  obtain ⟨M, hM⟩ := hKbox_compact.exists_bound_of_continuousOn hgDeriv_cont
  have hIntDeriv : HasDerivAt (fun η ↦ ∫ t in (-1 : ℝ)..1, H (point2 (η * t) η))
      (∫ t in (-1 : ℝ)..1,
        (partialX H (point2 (y * t) y) * t + partialY H (point2 (y * t) y))) y := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.closedBall y r₀)
      (F := fun η t ↦ H (point2 (η * t) η))
      (F' := fun η t ↦ partialX H (point2 (η * t) η) * t + partialY H (point2 (η * t) η))
      (bound := fun _ ↦ M)
      (Metric.closedBall_mem_nhds y hr₀) ?_ ?_ ?_ ?_
      (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_).2
    · refine Filter.Eventually.mono (Metric.closedBall_mem_nhds y hr₀) fun η hη ↦ ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mono ?_ Ioc_subset_Icc_self
      intro t ht
      have hcd := hmemU η hη t ht
      have hp : ContinuousAt (fun s : ℝ ↦ point2 (η * s) η) t :=
        (continuous_point2 (continuous_const.mul continuous_id) continuous_const).continuousAt
      exact (continuousAt_comp_plane hp hcd.continuousAt).continuousWithinAt
    · refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      intro t ht
      have hcd := hmemU y (Metric.mem_closedBall_self hr₀.le) t ht
      exact (continuousAt_comp_plane (hslice_cont.continuousAt (x := t))
        hcd.continuousAt).continuousWithinAt
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mono ?_ Ioc_subset_Icc_self
      intro t ht
      have hinj : Continuous (fun s : ℝ ↦ (y, s)) := continuous_const.prodMk continuous_id
      exact hgDeriv_cont.comp hinj.continuousOn
        (fun s hs ↦ ⟨Metric.mem_closedBall_self hr₀.le, hs⟩) t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht η hη
      exact hM (η, t) ⟨hη, Ioc_subset_Icc_self ht⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht η hη
      have hcd := hmemU η hη t (Ioc_subset_Icc_self ht)
      have hd0 := hasDerivAt_comp_point2 (X := fun x ↦ x * t) (Y := fun x ↦ x)
        (hcd.differentiableAt one_ne_zero) (hasDerivAt_mul_const t) (hasDerivAt_id' η)
      simpa using hd0
  have hprod := (hasDerivAt_id' y).mul hIntDeriv
  simp only [one_mul] at hprod
  have hHy_cd : ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 H (point2 (y * t) y) :=
    fun t ht ↦ hH _ (hsubU t ht)
  have hcontH : ContinuousOn (fun t : ℝ ↦ H (point2 (y * t) y)) (Icc (-1) 1) :=
    fun t ht ↦ (continuousAt_comp_plane (hslice_cont.continuousAt (x := t))
      (hHy_cd t ht).continuousAt).continuousWithinAt
  have hcontHx : ContinuousOn (fun t : ℝ ↦ partialX H (point2 (y * t) y)) (Icc (-1) 1) :=
    fun t ht ↦ (continuousAt_comp_plane (hslice_cont.continuousAt (x := t))
      (contDiffAt_partialX (k := 0) (hHy_cd t ht)).continuousAt).continuousWithinAt
  have hcontHy : ContinuousOn (fun t : ℝ ↦ partialY H (point2 (y * t) y)) (Icc (-1) 1) :=
    fun t ht ↦ (continuousAt_comp_plane (hslice_cont.continuousAt (x := t))
      (contDiffAt_partialY (k := 0) (hHy_cd t ht)).continuousAt).continuousWithinAt
  have hftc : (∫ t in (-1 : ℝ)..1,
      (H (point2 (y * t) y) + y * (partialX H (point2 (y * t) y) * t))) =
      H (point2 y y) + H (point2 (-y) y) := by
    have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s ↦ s * H (point2 (y * s) y))
          (H (point2 (y * t) y) + y * (partialX H (point2 (y * t) y) * t)) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have h1 := hasDerivAt_comp_point2 (X := fun s ↦ y * s) (Y := fun _ ↦ y)
        ((hHy_cd t ht).differentiableAt one_ne_zero)
        ((hasDerivAt_id' t).const_mul y) (hasDerivAt_const t y)
      have h2 := (hasDerivAt_id' t).mul h1
      convert h2 using 1
      ring
    have hint : IntervalIntegrable
        (fun t ↦ H (point2 (y * t) y) + y * (partialX H (point2 (y * t) y) * t)) volume (-1) 1 :=
      (hcontH.add (continuousOn_const.mul (hcontHx.mul continuousOn_id))).intervalIntegrable_of_Icc
        (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [mul_neg, sub_neg_eq_add]
  have hsplit : (∫ t in (-1 : ℝ)..1, H (point2 (y * t) y)) +
      y * (∫ t in (-1 : ℝ)..1,
        (partialX H (point2 (y * t) y) * t + partialY H (point2 (y * t) y))) =
      H (point2 y y) + H (point2 (-y) y) +
        y * ∫ t in (-1 : ℝ)..1, partialY H (point2 (y * t) y) := by
    have hi1 : IntervalIntegrable (fun t ↦ H (point2 (y * t) y)) volume (-1) 1 :=
      hcontH.intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun t ↦ partialX H (point2 (y * t) y) * t) volume (-1) 1 :=
      (hcontHx.mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
    have hi3 : IntervalIntegrable (fun t ↦ partialY H (point2 (y * t) y)) volume (-1) 1 :=
      hcontHy.intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_add hi2 hi3, mul_add, ← add_assoc,
      ← intervalIntegral.integral_const_mul y (fun t ↦ partialX H (point2 (y * t) y) * t),
      ← intervalIntegral.integral_add hi1 (hi2.const_mul y), hftc]
  rwa [hsplit] at hprod

/-- Green's second identity on the $45^\circ$ rest triangle $T_B$: for any two wedge potentials
$u, v$ (harmonic in $\mathcal{W}$ with homogeneous Neumann wall boundary conditions),
$\int_{-B}^B u(s, B)\,\partial_y v(s, B)\,ds = \int_{-B}^B \partial_y u(s, B)\,v(s, B)\,ds$. -/
theorem green_second_identity_restTriangle {B : ℝ} (hB : 0 ≤ B) {u v : Plane → ℝ}
    (hu : IsWedgePotential u) (hv : IsWedgePotential v) :
    (∫ s in (-B)..B, u (point2 s B) * partialY v (point2 s B)) =
      ∫ s in (-B)..B, partialY u (point2 s B) * v (point2 s B) := by
  let U : Set Plane := {p | HarmonicAt u p} ∩ {p | HarmonicAt v p}
  have hUopen : IsOpen U :=
    (isOpen_setOfPred_harmonicAt u).inter (isOpen_setOfPred_harmonicAt v)
  have hWsubU : wedgeDomain ⊆ U := fun _ hr ↦ ⟨hu.harmonicAt hr, hv.harmonicAt hr⟩
  let H : Plane → ℝ := fun r ↦ u r * partialY v r - partialY u r * v r
  let K : Plane → ℝ := fun r ↦ partialX u r * v r - u r * partialX v r
  have hHU : ∀ r ∈ U, ContDiffAt ℝ 1 H r := fun r ⟨hur, hvr⟩ ↦
    ((hur.1.of_le (by norm_num)).mul (contDiffAt_partialY (k := 1) hvr.1)).sub
      ((contDiffAt_partialY (k := 1) hur.1).mul (hvr.1.of_le (by norm_num)))
  have hKU : ∀ r ∈ U, ContDiffAt ℝ 1 K r := fun r ⟨hur, hvr⟩ ↦
    ((contDiffAt_partialX (k := 1) hur.1).mul (hvr.1.of_le (by norm_num))).sub
      ((hur.1.of_le (by norm_num)).mul (contDiffAt_partialX (k := 1) hvr.1))
  suffices hzero : (∫ s in (-B)..B, H (point2 s B)) = 0 by
    have hp : Continuous (fun x : ℝ ↦ point2 x B) :=
      continuous_point2 continuous_id continuous_const
    have hu_cont :
        ContinuousOn (fun s ↦ u (point2 s B) * partialY v (point2 s B)) (Icc (-B) B) := by
      intro s hs
      have hr : point2 s B ∈ wedgeDomain := by simp [abs_le, hs.1, hs.2]
      exact ((continuousAt_comp_plane (hp.continuousAt (x := s))
        (hu.contDiffAt hr).continuousAt).mul
        (continuousAt_comp_plane (hp.continuousAt (x := s)) (contDiffAt_partialY (k := 1)
          (hv.contDiffAt hr)).continuousAt)).continuousWithinAt
    have hv_cont :
        ContinuousOn (fun s ↦ partialY u (point2 s B) * v (point2 s B)) (Icc (-B) B) := by
      intro s hs
      have hr : point2 s B ∈ wedgeDomain := by simp [abs_le, hs.1, hs.2]
      exact ((continuousAt_comp_plane (hp.continuousAt (x := s)) (contDiffAt_partialY (k := 1)
        (hu.contDiffAt hr)).continuousAt).mul
        (continuousAt_comp_plane (hp.continuousAt (x := s))
          (hv.contDiffAt hr).continuousAt)).continuousWithinAt
    have hsub : (∫ s in (-B)..B, H (point2 s B)) =
        (∫ s in (-B)..B, u (point2 s B) * partialY v (point2 s B)) -
          ∫ s in (-B)..B, partialY u (point2 s B) * v (point2 s B) :=
      intervalIntegral.integral_sub
        (hu_cont.intervalIntegrable_of_Icc (by linarith))
        (hv_cont.intervalIntegrable_of_Icc (by linarith))
    linarith
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp
  let F : ℝ → ℝ := fun y ↦ y * ∫ t in (-1 : ℝ)..1, H (point2 (y * t) y)
  rw [intervalIntegral_neg_self_eq_mul_unit B (fun s ↦ H (point2 s B))]
  change F B = 0
  have hF0 : F 0 = 0 := by simp [F]
  have hFcont : ContinuousOn F (Icc 0 B) :=
    continuousOn_wedge_slice fun r hr ↦
      (hHU r (hWsubU (restTriangle_subset_wedgeDomain B hr))).continuousAt.continuousWithinAt
  have hFderiv : ∀ y ∈ Ioo 0 B, HasDerivAt F 0 y := by
    intro y hy
    have hypos : 0 < y := hy.1
    have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, point2 (y * t) y ∈ wedgeDomain := by
      intro t ht
      simp only [mem_wedgeDomain_iff, point2_zero_apply, point2_one_apply, abs_mul,
        abs_of_pos hypos]
      exact mul_le_of_le_one_right hypos.le (abs_le.mpr ht)
    have hslice := hasDerivAt_wedge_slice hUopen hypos (fun t ht ↦ hWsubU (hmem t ht)) hHU
    have hdiv : ∀ t ∈ Icc (-1 : ℝ) 1,
        partialY H (point2 (y * t) y) = partialX K (point2 (y * t) y) := by
      intro t ht
      set r := point2 (y * t) y
      have hr : r ∈ wedgeDomain := hmem t ht
      have hdu : DifferentiableAt ℝ u r := hu.differentiableAt hr
      have hdv : DifferentiableAt ℝ v r := hv.differentiableAt hr
      have hdux : DifferentiableAt ℝ (partialX u) r :=
        (contDiffAt_partialX (k := 1) (hu.contDiffAt hr)).differentiableAt one_ne_zero
      have hduy : DifferentiableAt ℝ (partialY u) r :=
        (contDiffAt_partialY (k := 1) (hu.contDiffAt hr)).differentiableAt one_ne_zero
      have hdvx : DifferentiableAt ℝ (partialX v) r :=
        (contDiffAt_partialX (k := 1) (hv.contDiffAt hr)).differentiableAt one_ne_zero
      have hdvy : DifferentiableAt ℝ (partialY v) r :=
        (contDiffAt_partialY (k := 1) (hv.contDiffAt hr)).differentiableAt one_ne_zero
      have hHy : partialY H r = u r * partialYY v r - partialYY u r * v r := by
        dsimp [H]
        rw [partialY_sub (DifferentiableAt.fun_mul hdu hdvy) (DifferentiableAt.fun_mul hduy hdv),
          partialY_mul hdu hdvy, partialY_mul hduy hdv, ← partialYY_def, ← partialYY_def]
        ring
      have hKx : partialX K r = partialXX u r * v r - u r * partialXX v r := by
        dsimp [K]
        rw [partialX_sub (DifferentiableAt.fun_mul hdux hdv) (DifferentiableAt.fun_mul hdu hdvx),
          partialX_mul hdux hdv, partialX_mul hdu hdvx, ← partialXX_def, ← partialXX_def]
        ring
      have hYYu : partialYY u r = -partialXX u r :=
        eq_neg_of_add_eq_zero_right (hu.partialXX_add_partialYY_eq_zero hr)
      have hYYv : partialYY v r = -partialXX v r :=
        eq_neg_of_add_eq_zero_right (hv.partialXX_add_partialYY_eq_zero hr)
      rw [hHy, hKx, hYYu, hYYv]
      ring
    have hKftc : y * (∫ t in (-1 : ℝ)..1, partialY H (point2 (y * t) y)) =
        K (point2 y y) - K (point2 (-y) y) := by
      have hcongr : (∫ t in (-1 : ℝ)..1, partialY H (point2 (y * t) y)) =
          ∫ t in (-1 : ℝ)..1, partialX K (point2 (y * t) y) :=
        intervalIntegral.integral_congr fun t ht ↦
          hdiv t (by rwa [uIcc_of_le (by norm_num)] at ht)
      rw [hcongr, ← intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun s ↦ K (point2 (y * s) y)) (y * partialX K (point2 (y * t) y)) t := by
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        have h1 := hasDerivAt_comp_point2 (X := fun s ↦ y * s) (Y := fun _ ↦ y)
          ((hKU _ (hWsubU (hmem t ht))).differentiableAt one_ne_zero)
          ((hasDerivAt_id' t).const_mul y) (hasDerivAt_const t y)
        convert h1 using 1
        ring
      have hKx_cont : ContinuousOn (fun t ↦ y * partialX K (point2 (y * t) y)) (Icc (-1) 1) := by
        refine continuousOn_const.mul ?_
        intro t ht
        have hp : ContinuousAt (fun s : ℝ ↦ point2 (y * s) y) t :=
          (continuous_point2 (continuous_const.mul continuous_id) continuous_const).continuousAt
        exact (continuousAt_comp_plane hp
          (contDiffAt_partialX (k := 0)
            (hKU _ (hWsubU (hmem t ht)))).continuousAt).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hKx_cont.intervalIntegrable_of_Icc (by norm_num))]
      simp [mul_neg]
    have hval0 : H (point2 y y) + H (point2 (-y) y) +
        y * (∫ t in (-1 : ℝ)..1, partialY H (point2 (y * t) y)) = 0 := by
      rw [hKftc]
      dsimp [H, K]
      rw [hu.wallNeumann.partialX_eq_partialY hypos, hv.wallNeumann.partialX_eq_partialY hypos,
        hu.wallNeumann.partialX_neg_eq_neg_partialY hypos,
        hv.wallNeumann.partialX_neg_eq_neg_partialY hypos]
      ring
    rwa [hval0] at hslice
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hBpos.le hFcont hFderiv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, hF0, sub_zero] at hint
  exact hint.symm

/-- For any wedge potential $V$, the net vertical normal flux across the rest surface $[-B, B]$
vanishes: $\int_{-B}^B \partial_y V(s, B)\,ds = 0$ (Appendix, Equation `(5.12)`). -/
theorem integral_partialY_restSurface_eq_zero {B : ℝ} (hB : 0 ≤ B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) :
    (∫ s in (-B)..B, partialY V (point2 s B)) = 0 := by
  have h := green_second_identity_restTriangle hB (isWedgePotential_const 1) hV
  simpa using h

/-- Green's first identity (Dirichlet energy identity) on the $45^\circ$ rest triangle $T_B$:
$\int_{-B}^B u(s, B)\,\partial_y u(s, B)\,ds =
  \int_0^B \int_{-y}^y \|\nabla u(x, y)\|^2\,dx\,dy$. -/
theorem green_first_identity_restTriangle {B : ℝ} (hB : 0 ≤ B) {u : Plane → ℝ}
    (hu : IsWedgePotential u) :
    (∫ s in (-B)..B, u (point2 s B) * partialY u (point2 s B)) =
      ∫ y in (0 : ℝ)..B, ∫ x in (-y)..y, ‖gradient u (point2 x y)‖ ^ 2 := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp
  let U : Set Plane := {p | HarmonicAt u p}
  have hUopen : IsOpen U := isOpen_setOfPred_harmonicAt u
  have hWsubU : wedgeDomain ⊆ U := fun _ hr ↦ hu.harmonicAt hr
  let H : Plane → ℝ := fun r ↦ u r * partialY u r
  let K : Plane → ℝ := fun r ↦ u r * partialX u r
  have hHU : ∀ r ∈ U, ContDiffAt ℝ 1 H r := fun r hur ↦
    (hur.1.of_le (by norm_num)).mul (contDiffAt_partialY (k := 1) hur.1)
  have hKU : ∀ r ∈ U, ContDiffAt ℝ 1 K r := fun r hur ↦
    (hur.1.of_le (by norm_num)).mul (contDiffAt_partialX (k := 1) hur.1)
  let F : ℝ → ℝ := fun y ↦ y * ∫ t in (-1 : ℝ)..1, H (point2 (y * t) y)
  let G : ℝ → ℝ := fun y ↦ ∫ x in (-y)..y, ‖gradient u (point2 x y)‖ ^ 2
  have hFB : (∫ s in (-B)..B, u (point2 s B) * partialY u (point2 s B)) = F B :=
    intervalIntegral_neg_self_eq_mul_unit B (fun s ↦ H (point2 s B))
  have hF0 : F 0 = 0 := by simp [F]
  have hFcont : ContinuousOn F (Icc 0 B) :=
    continuousOn_wedge_slice fun r hr ↦
      (hHU r (hWsubU (restTriangle_subset_wedgeDomain B hr))).continuousAt.continuousWithinAt
  have hGeq : ∀ y : ℝ, G y = y * ∫ t in (-1 : ℝ)..1, ‖gradient u (point2 (y * t) y)‖ ^ 2 :=
    fun y ↦ intervalIntegral_neg_self_eq_mul_unit y (fun x ↦ ‖gradient u (point2 x y)‖ ^ 2)
  have hGcont : ContinuousOn G (Icc 0 B) := by
    rw [show G = fun y ↦ y * ∫ t in (-1 : ℝ)..1, ‖gradient u (point2 (y * t) y)‖ ^ 2 from
      funext hGeq]
    refine continuousOn_wedge_slice (B := B) (H := fun p ↦ ‖gradient u p‖ ^ 2) fun r hr ↦ ?_
    have hrw := restTriangle_subset_wedgeDomain B hr
    have hcx : ContinuousAt (partialX u) r :=
      (contDiffAt_partialX (k := 1) (hu.contDiffAt hrw)).continuousAt
    have hcy : ContinuousAt (partialY u) r :=
      (contDiffAt_partialY (k := 1) (hu.contDiffAt hrw)).continuousAt
    have heq : (fun p : Plane ↦ ‖gradient u p‖ ^ 2) =
        fun p ↦ partialX u p ^ 2 + partialY u p ^ 2 := funext (norm_sq_gradient u)
    rw [heq]
    exact ((hcx.pow 2).add (hcy.pow 2)).continuousWithinAt
  have hFderiv : ∀ y ∈ Ioo 0 B, HasDerivAt F (G y) y := by
    intro y hy
    have hypos : 0 < y := hy.1
    have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, point2 (y * t) y ∈ wedgeDomain := by
      intro t ht
      simp only [mem_wedgeDomain_iff, point2_zero_apply, point2_one_apply, abs_mul,
        abs_of_pos hypos]
      exact mul_le_of_le_one_right hypos.le (abs_le.mpr ht)
    have hslice := hasDerivAt_wedge_slice hUopen hypos (fun t ht ↦ hWsubU (hmem t ht)) hHU
    have hdiv : ∀ t ∈ Icc (-1 : ℝ) 1,
        partialY H (point2 (y * t) y) =
          ‖gradient u (point2 (y * t) y)‖ ^ 2 - partialX K (point2 (y * t) y) := by
      intro t ht
      set r := point2 (y * t) y
      have hr : r ∈ wedgeDomain := hmem t ht
      have hdu : DifferentiableAt ℝ u r := hu.differentiableAt hr
      have hdux : DifferentiableAt ℝ (partialX u) r :=
        (contDiffAt_partialX (k := 1) (hu.contDiffAt hr)).differentiableAt one_ne_zero
      have hduy : DifferentiableAt ℝ (partialY u) r :=
        (contDiffAt_partialY (k := 1) (hu.contDiffAt hr)).differentiableAt one_ne_zero
      have hHy : partialY H r = partialY u r ^ 2 + u r * partialYY u r := by
        dsimp [H]
        rw [partialY_mul hdu hduy, ← partialYY_def]
        ring
      have hKx : partialX K r = partialX u r ^ 2 + u r * partialXX u r := by
        dsimp [K]
        rw [partialX_mul hdu hdux, ← partialXX_def]
        ring
      have hYYu : partialYY u r = -partialXX u r :=
        eq_neg_of_add_eq_zero_right (hu.partialXX_add_partialYY_eq_zero hr)
      rw [norm_sq_gradient, hHy, hKx, hYYu]
      ring
    have hslice_cont : Continuous (fun s : ℝ ↦ point2 (y * s) y) :=
      continuous_point2 (continuous_const.mul continuous_id) continuous_const
    have hgnorm_cont :
        ContinuousOn (fun t ↦ ‖gradient u (point2 (y * t) y)‖ ^ 2) (Icc (-1) 1) := by
      intro t ht
      have hr := hmem t ht
      have heq : (fun s : ℝ ↦ ‖gradient u (point2 (y * s) y)‖ ^ 2) =
          fun s ↦ partialX u (point2 (y * s) y) ^ 2 + partialY u (point2 (y * s) y) ^ 2 :=
        funext fun _ ↦ norm_sq_gradient u _
      rw [heq]
      exact (((continuousAt_comp_plane (hslice_cont.continuousAt (x := t))
        (contDiffAt_partialX (k := 1) (hu.contDiffAt hr)).continuousAt).pow 2).add
        ((continuousAt_comp_plane (hslice_cont.continuousAt (x := t))
          (contDiffAt_partialY (k := 1)
            (hu.contDiffAt hr)).continuousAt).pow 2)).continuousWithinAt
    have hKx_cont : ContinuousOn (fun t ↦ partialX K (point2 (y * t) y)) (Icc (-1) 1) :=
      fun t ht ↦ (continuousAt_comp_plane (hslice_cont.continuousAt (x := t))
        (contDiffAt_partialX (k := 0)
          (hKU _ (hWsubU (hmem t ht)))).continuousAt).continuousWithinAt
    have hKftc : y * (∫ t in (-1 : ℝ)..1, partialX K (point2 (y * t) y)) =
        K (point2 y y) - K (point2 (-y) y) := by
      rw [← intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun s ↦ K (point2 (y * s) y)) (y * partialX K (point2 (y * t) y)) t := by
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        have h1 := hasDerivAt_comp_point2 (X := fun s ↦ y * s) (Y := fun _ ↦ y)
          ((hKU _ (hWsubU (hmem t ht))).differentiableAt one_ne_zero)
          ((hasDerivAt_id' t).const_mul y) (hasDerivAt_const t y)
        convert h1 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuousOn_const.mul hKx_cont).intervalIntegrable_of_Icc (by norm_num))]
      simp [mul_neg]
    have hval : H (point2 y y) + H (point2 (-y) y) +
        y * (∫ t in (-1 : ℝ)..1, partialY H (point2 (y * t) y)) = G y := by
      have hcongr : (∫ t in (-1 : ℝ)..1, partialY H (point2 (y * t) y)) =
          ∫ t in (-1 : ℝ)..1,
            (‖gradient u (point2 (y * t) y)‖ ^ 2 - partialX K (point2 (y * t) y)) :=
        intervalIntegral.integral_congr fun t ht ↦
          hdiv t (by rwa [uIcc_of_le (by norm_num)] at ht)
      rw [hcongr, intervalIntegral.integral_sub
        (hgnorm_cont.intervalIntegrable_of_Icc (by norm_num))
        (hKx_cont.intervalIntegrable_of_Icc (by norm_num)),
        mul_sub, hKftc, hGeq y]
      dsimp [H, K]
      rw [hu.wallNeumann.partialX_eq_partialY hypos,
        hu.wallNeumann.partialX_neg_eq_neg_partialY hypos]
      ring
    rwa [hval] at hslice
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hBpos.le hFcont hFderiv
    (hGcont.intervalIntegrable_of_Icc hBpos.le)
  linarith

end Papers.arxiv_2205_01585
