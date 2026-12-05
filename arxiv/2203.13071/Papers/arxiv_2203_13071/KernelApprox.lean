module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Guthrie, "Inner and Outer Approximations of Star-Convex Semialgebraic Sets",
arXiv:2203.13071 (v1), https://arxiv.org/abs/2203.13071.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13071.Basic
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5: Kernel Gradient Characterization, Cutting Planes, and Approximations

This module formalizes Section 5, Algorithm 2, `FindSupport`, Algorithm 3, and Appendix D of
James Guthrie's *Inner and Outer Approximations of Star-Convex Semialgebraic Sets*
(`arXiv:2203.13071`):

- **Tangent cutting-plane half-space intersection (`Papers.arxiv_2203_13071.tangentKernel`)**:
  $\mathcal{H}(g) = \{ p \in \mathbb{R}^n \mid \forall i \in \mathrm{Fin}\, m,\;
  \forall q \in \partial \mathcal{X}_i,\; \langle \nabla g_i(q), p - q \rangle \le 0 \}$.
- **Lemma 5 (`\label{lem:kernel_gradient_condition}`) — Necessity
  (`starKernel_subset_tangentKernel`)**: for every polynomial family $g$,
  $\mathrm{ker}(\mathcal{X}) \subseteq \mathcal{H}(g)$.
- **Repaired Lemma 5 — Sufficiency (`tangentKernel_subset_starKernel_of_disjoint_faces`,
  `starKernel_eq_tangentKernel_single`)**:
  - For any $m \ge 1$, if $\nabla g_i(q) \neq 0$ on $\partial \mathcal{X}_i$ and active boundary
    faces are pairwise disjoint ($g_j(q) < 1$ on $\partial \mathcal{X}_i$ for $j \neq i$), then
    $\mathrm{ker}(\mathcal{X}) = \mathcal{H}(g)$.
  - In particular, for a single constraint ($m = 1$) with $\nabla g_0(q) \neq 0$ on
    $\partial \mathcal{X}_0$, $\mathrm{ker}(\mathcal{X}) = \mathcal{H}(g)$ unconditionally.
- **Outer approximation algorithm (Algorithm 2, `\label{alg:outer_Ker}`)**: sampling cutting planes
  produces $\mathcal{K}_o \supseteq \mathcal{H}(g) \supseteq \mathrm{ker}(\mathcal{X})$; hence
  $\mathcal{K}_o = \emptyset \implies \mathrm{ker}(\mathcal{X}) = \emptyset$.
- **Inner approximation SOS program `FindSupport(c, g_i)` (Equations (14)–(15), Algorithm 3,
  `\label{alg:inner_Ker}`)**: SOS certificate `FindSupportFeasible g x_k` implies
  $x_k \in \mathcal{H}(g)$; under the repaired Lemma 5 hypotheses,
  $x_k \in \mathrm{ker}(\mathcal{X})$ and the convex hull
  $\mathcal{K}_i = \mathrm{conv}\{x_k\} \subseteq \mathrm{ker}(\mathcal{X})$ certifies
  star-convexity whenever nonempty. Moreover, monotonicity of the degree-$d$ SOS support lower
  bound in the multiplier degree $d$ is established (`findSupportBounded_sSup_mono`).

## Main declarations

- `tangentKernel`, `starKernel_subset_tangentKernel`.
- `Papers.arxiv_2203_13071.tangentKernel_subset_starKernel_of_disjoint_faces`,
  `Papers.arxiv_2203_13071.starKernel_eq_tangentKernel_of_disjoint_faces`,
  `Papers.arxiv_2203_13071.starKernel_eq_tangentKernel_single`.
- `Papers.arxiv_2203_13071.outerKernelApprox`,
  `Papers.arxiv_2203_13071.starKernel_subset_outerKernelApprox`,
  `Papers.arxiv_2203_13071.not_isStarConvex_of_outerKernelApprox_empty`.
- `Papers.arxiv_2203_13071.tangentPoly`, `Papers.arxiv_2203_13071.FindSupportFeasible`,
  `Papers.arxiv_2203_13071.FindSupportFeasible.mem_tangentKernel`,
  `Papers.arxiv_2203_13071.FindSupportFeasible.mem_starKernel_of_disjoint_faces`,
  `Papers.arxiv_2203_13071.FindSupportBoundedFeasible`,
  `Papers.arxiv_2203_13071.FindSupportBoundedFeasible.mono_deg`,
  `Papers.arxiv_2203_13071.findSupportBounded_sSup_mono`,
  `Papers.arxiv_2203_13071.innerKernelApprox`,
  `Papers.arxiv_2203_13071.innerKernelApprox_subset_starKernel`.

## Source correspondence

Corresponds to `ms.tex`:
- Section 5, Lemma 5 (`\label{lem:kernel_gradient_condition}`) & Appendix D:
  `tangentKernel`, `starKernel_subset_tangentKernel`,
  `Papers.arxiv_2203_13071.starKernel_eq_tangentKernel_of_disjoint_faces`,
  `Papers.arxiv_2203_13071.starKernel_eq_tangentKernel_single`. (Note: Lemma 5 omits the regularity
  condition preventing multiple active constraints from meeting at a boundary point where the
  implicit-function-theorem curve exits another constraint; see
  `Papers/arxiv-2203.13071/KernelApproxExamples.lean` and `README.md#formalization-notes`.)
- Section 5.1, Algorithm 2 (`\label{alg:outer_Ker}`):
  `outerKernelApprox`, `starKernel_subset_outerKernelApprox`,
  `Papers.arxiv_2203_13071.not_isStarConvex_of_outerKernelApprox_empty`.
- Section 5.2, Equations `(14)`–`(15)` (`\label{opti:kernel_inner}`, `\label{opti:min_kappa}`) &
  Algorithm 3 (`\label{alg:inner_approx_ker}`):
  `FindSupportFeasible`, `FindSupportBoundedFeasible`,
  `Papers.arxiv_2203_13071.FindSupportFeasible.mem_tangentKernel`,
  `Papers.arxiv_2203_13071.FindSupportFeasible.mem_starKernel_of_disjoint_faces`,
  `Papers.arxiv_2203_13071.FindSupportBoundedFeasible.mono_deg`,
  `Papers.arxiv_2203_13071.findSupportBounded_sSup_mono`,
  `Papers.arxiv_2203_13071.innerKernelApprox_subset_starKernel`.
-/

@[expose] public section

open MvPolynomial Set Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2203_13071

/-! ### Tangent Cutting-Plane Set and Lemma 5 (Necessity) -/

section TangentKernel

variable {n m : ℕ}

/-- The tangent cutting-plane intersection
`{ p ∈ ℝ^n | ∀ i, ∀ q ∈ activeBoundary g i, ⟪polyGrad (g i) q, p - q⟫_ℝ ≤ 0 }`. -/
def tangentKernel (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
    q ∈ activeBoundary g i → inner ℝ (polyGrad (g i) q) (p - q) ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2203_13071.tangentKernel`. -/
theorem tangentKernel_def (g : Fin m → MvPolynomial (Fin n) ℝ) :
    tangentKernel g =
      {p | ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
        q ∈ activeBoundary g i → inner ℝ (polyGrad (g i) q) (p - q) ≤ 0} := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.tangentKernel`. -/
@[simp, grind =]
theorem mem_tangentKernel_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ tangentKernel g ↔
      ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
        q ∈ activeBoundary g i → inner ℝ (polyGrad (g i) q) (p - q) ≤ 0 := Iff.rfl

/-- `tangentKernel g` is convex (being an intersection of closed half-spaces). -/
theorem convex_tangentKernel (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Convex ℝ (tangentKernel g) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab i q hq
  have hsub : (a • p₁ + b • p₂) - q = a • (p₁ - q) + b • (p₂ - q) := by
    have hq1 : (a + b) • q = q := by rw [hab, one_smul]
    rw [smul_sub, smul_sub]
    calc a • p₁ + b • p₂ - q = a • p₁ + b • p₂ - (a + b) • q := by rw [hq1]
      _ = a • p₁ + b • p₂ - (a • q + b • q) := by rw [add_smul]
      _ = (a • p₁ - a • q) + (b • p₂ - b • q) := by abel
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hp₁ i q hq))
    (mul_nonpos_of_nonneg_of_nonpos hb (hp₂ i q hq))

/-- For any polynomial family `g : Fin m → MvPolynomial (Fin n) ℝ`,
`Convex.starKernel (semialgebraicSet g) ⊆ tangentKernel g`. -/
theorem starKernel_subset_tangentKernel (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Convex.starKernel (semialgebraicSet g) ⊆ tangentKernel g := by
  intro p hp i q hq
  by_contra hpos
  push Not at hpos
  let φ : ℝ → ℝ := fun t ↦ evalPoly (g i) (t • p + (1 - t) • q)
  have hderiv : HasDerivAt φ (inner ℝ (polyGrad (g i) q) (p - q)) 0 := by
    simpa [φ] using hasDerivAt_evalPoly_segment (g i) p q 0
  have hφ0 : φ 0 = 1 := by simpa [φ] using hq.1
  have hslope : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0)
      (𝓝 (inner ℝ (polyGrad (g i) q) (p - q))) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 0 hsub)
    have hslope_eq : slope φ 0 = fun t : ℝ ↦ (φ t - φ 0) / (t - 0) :=
      funext fun t ↦ slope_def_field φ 0 t
    rw [hslope_eq] at hlim
    simpa only [sub_zero] using hlim
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (φ t - φ 0) / t :=
    hslope.eventually (Ioi_mem_nhds hpos)
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_slope, ht_lt, ht_pos⟩ := (hev.and (hev_lt.and hev_pos)).exists
  have hgt1 : 1 < φ t := by
    have hmul := mul_pos ht_slope ht_pos
    rw [div_mul_cancel₀ _ ht_pos.ne', hφ0] at hmul
    linarith
  have hmem : t • p + (1 - t) • q ∈ semialgebraicSet g :=
    (Convex.mem_starKernel_iff_forall_Icc.mp hp) q hq.2 t ⟨ht_pos.le, ht_lt.le⟩
  linarith [hmem i]

end TangentKernel

/-! ### Lemma 5 (Repaired Sufficiency via Implicit Function Curve) -/

section TangentKernelSufficiency

variable {n m : ℕ}

private noncomputable def levelPlaneMap (p q w : EuclideanSpace ℝ (Fin n)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  t • p + (1 - t) • q + u • w

private lemma levelPlaneMap_sub (p q w : EuclideanSpace ℝ (Fin n)) (t u : ℝ) :
    levelPlaneMap p q w t u = q + t • (p - q) + u • w := by
  simp only [levelPlaneMap, smul_sub, sub_smul, one_smul]
  abel

private lemma levelPlaneMap_zero (p q w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    levelPlaneMap p q w t 0 = t • p + (1 - t) • q := by
  simp only [levelPlaneMap, zero_smul, add_zero]

private lemma levelPlaneMap_continuous (p q w : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun z : ℝ × ℝ ↦ levelPlaneMap p q w z.1 z.2) := by
  have heq : (fun z : ℝ × ℝ ↦ levelPlaneMap p q w z.1 z.2) =
      fun z : ℝ × ℝ ↦ q + z.1 • (p - q) + z.2 • w :=
    funext fun z ↦ levelPlaneMap_sub p q w z.1 z.2
  rw [heq]
  exact ((continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const))

private lemma hasDerivAt_evalPoly_levelPlaneMap_snd (g : MvPolynomial (Fin n) ℝ)
    (p q w : EuclideanSpace ℝ (Fin n)) (t u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evalPoly g (levelPlaneMap p q w t s))
      (inner ℝ (polyGrad g (levelPlaneMap p q w t u)) w) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) u :=
    HasDerivAt.smul_const (hasDerivAt_id u) w
  have h2 : HasDerivAt (fun s : ℝ ↦ (t • p + (1 - t) • q) + s • w)
      ((0 : EuclideanSpace ℝ (Fin n)) + (1 : ℝ) • w) u :=
    HasDerivAt.add (hasDerivAt_const u _) h1
  have hline : HasDerivAt (fun s : ℝ ↦ levelPlaneMap p q w t s) w u := by
    simpa [levelPlaneMap] using h2
  have hcomp := (hasFDerivAt_evalPoly g (levelPlaneMap p q w t u)).comp_hasDerivAt u hline
  change HasDerivAt (evalPoly g ∘ fun s : ℝ ↦ levelPlaneMap p q w t s) _ u
  simpa [InnerProductSpace.toDual_apply_apply] using hcomp

private lemma hasFDerivAt_evalPoly_levelPlaneMap (g : MvPolynomial (Fin n) ℝ)
    (p q w : EuclideanSpace ℝ (Fin n)) (z : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ evalPoly g (levelPlaneMap p q w x.1 x.2))
      ((inner ℝ (polyGrad g (levelPlaneMap p q w z.1 z.2)) (p - q)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
       (inner ℝ (polyGrad g (levelPlaneMap p q w z.1 z.2)) w) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have heq : (fun x : ℝ × ℝ ↦ levelPlaneMap p q w x.1 x.2) =
      fun x : ℝ × ℝ ↦ q + x.1 • (p - q) + x.2 • w :=
    funext fun x ↦ levelPlaneMap_sub p q w x.1 x.2
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ q + x.1 • (p - q))
      ((0 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (p - q)) z :=
    HasFDerivAt.add (hasFDerivAt_const q z)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const (p - q))
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 • w)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const w
  have hΦ_fd : HasFDerivAt (fun x : ℝ × ℝ ↦ levelPlaneMap p q w x.1 x.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (p - q) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) z := by
    rw [heq]
    have hadd := HasFDerivAt.add h1 h2
    rwa [zero_add] at hadd
  have hcomp := (hasFDerivAt_evalPoly g (levelPlaneMap p q w z.1 z.2)).comp z hΦ_fd
  change HasFDerivAt (fun x : ℝ × ℝ ↦ evalPoly g (levelPlaneMap p q w x.1 x.2)) _ z at hcomp
  have hder_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (polyGrad g (levelPlaneMap p q w z.1 z.2)) ∘L
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (p - q) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) =
      (inner ℝ (polyGrad g (levelPlaneMap p q w z.1 z.2)) (p - q)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
      (inner ℝ (polyGrad g (levelPlaneMap p q w z.1 z.2)) w) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext
    · simp [InnerProductSpace.toDual_apply_apply]
    · simp [InnerProductSpace.toDual_apply_apply]
  rwa [hder_eq] at hcomp

private lemma implicit_curve_slope_tendsto
    {F : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {t₀ e a c : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) e)
    (hc_pos : 0 < c)
    (hψ_contAt : ContinuousAt ψ t₀)
    (hF_diff : ∀ t ∈ Icc (0 : ℝ) e, F t (ψ t) = F t₀ (ψ t₀))
    (hF_fd : HasFDerivAt (fun x : ℝ × ℝ ↦ F x.1 x.2)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, ψ t₀)) :
    HasDerivAt ψ (-a / c) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (c / 2) (c * ε / (4 * (1 + |a| / c + 1)))
  have hη_pos : 0 < η := lt_min (half_pos hc_pos) (by positivity)
  have hfd := hF_fd.isLittleO.bound hη_pos
  rw [Filter.eventually_iff_exists_mem] at hfd
  obtain ⟨U, hU_nhds, hU⟩ := hfd
  obtain ⟨δ_U, hδU_pos, hδU⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp hψ_contAt δ_U hδU_pos
  set δ₁ : ℝ := min (min δ_U δ_c) (min t₀ (e - t₀))
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδU_pos hδc_pos) (lt_min ht₀.1 (by linarith [ht₀.2]))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball (0 : ℝ) δ₁ ∩ {(0 : ℝ)}ᶜ,
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ₁_pos)) self_mem_nhdsWithin, ?_⟩
  intro h ⟨hh_ball, hh_ne⟩
  have hh_abs : |h| < δ₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
  have ht_mem : t₀ + h ∈ Icc (0 : ℝ) e := by
    have h1 : |h| < t₀ := lt_of_lt_of_le hh_abs ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |h| < e - t₀ := lt_of_lt_of_le hh_abs ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hdist_t : dist (t₀ + h) t₀ < δ_c := by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact lt_of_lt_of_le hh_abs ((min_le_left _ _).trans (min_le_right _ _))
  have hdist_u : dist (ψ (t₀ + h)) (ψ t₀) < δ_U := hδc hdist_t
  have hpair_mem : (t₀ + h, ψ (t₀ + h)) ∈ U := by
    apply hδU
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hdist_u⟩
    rw [Real.dist_eq, add_sub_cancel_left]
    exact lt_of_lt_of_le hh_abs ((min_le_left _ _).trans (min_le_left _ _))
  have hbound := hU (t₀ + h, ψ (t₀ + h)) hpair_mem
  have hF0 : F (t₀ + h) (ψ (t₀ + h)) - F t₀ (ψ t₀) = 0 := sub_eq_zero.mpr (hF_diff (t₀ + h) ht_mem)
  set Δu : ℝ := ψ (t₀ + h) - ψ t₀
  have hbound' : |-(a * h + c * Δu)| ≤ η * max |h| |Δu| := by
    simpa [hF0, Prod.norm_def, Real.norm_eq_abs, Δu, sub_eq_add_neg, add_comm] using hbound
  rw [abs_neg] at hbound'
  have hh_ne0 : h ≠ 0 := by simpa using hh_ne
  have hh_pos : 0 < |h| := abs_pos.mpr hh_ne0
  set q_sl : ℝ := Δu / h
  have hΔu_eq : Δu = q_sl * h := (div_mul_cancel₀ Δu hh_ne0).symm
  have hdiv_bound : |a + c * q_sl| ≤ η * max 1 |q_sl| := by
    have h1 : |a * h + c * Δu| = |h| * |a + c * q_sl| := by
      calc |a * h + c * Δu| = |(a + c * q_sl) * h| := by rw [hΔu_eq]; congr 1; ring
        _ = |a + c * q_sl| * |h| := abs_mul _ _
        _ = |h| * |a + c * q_sl| := mul_comm _ _
    have h2 : max |h| |Δu| = |h| * max 1 |q_sl| := by
      rw [hΔu_eq, abs_mul, mul_comm |q_sl| |h|]
      calc max |h| (|h| * |q_sl|) = max (|h| * 1) (|h| * |q_sl|) := by rw [mul_one]
        _ = |h| * max 1 |q_sl| := (mul_max_of_nonneg 1 |q_sl| hh_pos.le).symm
    rw [h1, h2, ← mul_assoc, mul_comm η |h|, mul_assoc] at hbound'
    exact le_of_mul_le_mul_left hbound' hh_pos
  have hη_le_c2 : η ≤ c / 2 := min_le_left _ _
  have hq_bound : |q_sl| ≤ 2 * |a| / c + 1 := by
    rcases le_total |q_sl| 1 with hq1 | hq1
    · linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg a)) hc_pos.le]
    · rw [max_eq_right hq1] at hdiv_bound
      have htri : c * |q_sl| - |a| ≤ |a + c * q_sl| := by
        have := abs_sub_abs_le_abs_sub (c * q_sl) (-a)
        rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_pos hc_pos] at this
        exact this
      have hstep : c * |q_sl| - |a| ≤ (c / 2) * |q_sl| :=
        htri.trans (hdiv_bound.trans (mul_le_mul_of_nonneg_right hη_le_c2 (abs_nonneg _)))
      have hstep2 : (c / 2) * |q_sl| ≤ |a| := by linarith
      have hstep3 : |q_sl| ≤ 2 * |a| / c := by
        rw [le_div_iff₀ hc_pos]
        linarith
      linarith
  have hmax_le : max 1 |q_sl| ≤ 2 * (1 + |a| / c + 1) := by
    have ha_nn : 0 ≤ |a| / c := div_nonneg (abs_nonneg a) hc_pos.le
    apply max_le
    · linarith
    · calc |q_sl| ≤ 2 * |a| / c + 1 := hq_bound
        _ = 2 * (|a| / c) + 1 := by ring
        _ ≤ 2 * (1 + |a| / c + 1) := by linarith
  have hdist_sl : |q_sl - (-a / c)| = |a + c * q_sl| / c := by
    have heq : q_sl - (-a / c) = (a + c * q_sl) / c := by field_simp [hc_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hc_pos]
  have hη_le_eps : η ≤ c * ε / (4 * (1 + |a| / c + 1)) := min_le_right _ _
  have hden_pos : 0 < 4 * (1 + |a| / c + 1) := by
    have : 0 ≤ |a| / c := div_nonneg (abs_nonneg a) hc_pos.le
    linarith
  have hfin : |q_sl - (-a / c)| < ε := by
    rw [hdist_sl, div_lt_iff₀ hc_pos]
    have hle_half : |a + c * q_sl| ≤ (c * ε) / 2 :=
      calc |a + c * q_sl| ≤ η * max 1 |q_sl| := hdiv_bound
        _ ≤ (c * ε / (4 * (1 + |a| / c + 1))) * (2 * (1 + |a| / c + 1)) :=
          mul_le_mul hη_le_eps hmax_le (le_trans zero_le_one (le_max_left _ _)) (by positivity)
        _ = (c * ε) / 2 := by field_simp [hden_pos.ne']; ring
    have hce_pos : 0 < ε * c := mul_pos hε hc_pos
    linarith
  simpa [Real.dist_eq, smul_eq_mul, div_eq_inv_mul, q_sl, Δu] using hfin

private lemma implicit_curve_continuousOn
    {F : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {e ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hF_cont : Continuous fun z : ℝ × ℝ ↦ F z.1 z.2)
    (hF_neg : ∀ t ∈ Icc (0 : ℝ) e, F t (-ρ) < 1)
    (hmono_full : ∀ t ∈ Icc (0 : ℝ) e, StrictMonoOn (fun u ↦ F t u) (Icc (-ρ) ρ))
    (hψ_mem : ∀ t ∈ Icc (0 : ℝ) e, ψ t ∈ Icc (-ρ) 0 ∧ F t (ψ t) = 1) :
    ContinuousOn ψ (Icc (0 : ℝ) e) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hu₀ := hψ_mem t₀ ht₀
  have hu₀_gt : -ρ < ψ t₀ := lt_of_le_of_ne hu₀.1.1 fun h ↦ by
    have := hF_neg t₀ ht₀
    linarith [h ▸ hu₀.2]
  set η : ℝ := min (ε / 2) (min (ψ t₀ - (-ρ)) (ρ - ψ t₀))
  have hη_pos : 0 < η := lt_min (half_pos hε) (lt_min (by linarith) (by linarith [hu₀.1.2, hρ_pos]))
  have hη_le1 : η ≤ ψ t₀ - (-ρ) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le2 : η ≤ ρ - ψ t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hlo_lt : F t₀ (ψ t₀ - η) < 1 := by
    rw [← hu₀.2]
    exact hmono_full t₀ ht₀ ⟨by linarith, by linarith [hu₀.1.2, hρ_pos]⟩
      ⟨hu₀.1.1, hu₀.1.2.trans hρ_pos.le⟩ (by linarith)
  have hhi_gt : 1 < F t₀ (ψ t₀ + η) := by
    rw [← hu₀.2]
    exact hmono_full t₀ ht₀ ⟨hu₀.1.1, hu₀.1.2.trans hρ_pos.le⟩
      ⟨by linarith [hu₀.1.1], by linarith⟩ (by linarith)
  have hcont_lo : Continuous (fun t ↦ F t (ψ t₀ - η)) :=
    hF_cont.comp (continuous_id.prodMk continuous_const)
  have hcont_hi : Continuous (fun t ↦ F t (ψ t₀ + η)) :=
    hF_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_lo.continuousAt
    (1 - F t₀ (ψ t₀ - η)) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_hi.continuousAt
    (F t₀ (ψ t₀ + η) - 1) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have hlo_t : F t (ψ t₀ - η) < 1 := by
    have hd := hδ₁ (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hhi_t : 1 < F t (ψ t₀ + η) := by
    have hd := hδ₂ (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hut := hψ_mem t ht
  have hlt_lo : ψ t₀ - η < ψ t := by
    by_contra hle
    push Not at hle
    have hmono_le := (hmono_full t ht).monotoneOn
      ⟨hut.1.1, hut.1.2.trans hρ_pos.le⟩
      ⟨by linarith, by linarith [hu₀.1.2, hρ_pos]⟩ hle
    linarith [hut.2]
  have hlt_hi : ψ t < ψ t₀ + η := by
    by_contra hle
    push Not at hle
    have hmono_le := (hmono_full t ht).monotoneOn
      ⟨by linarith [hu₀.1.1], by linarith⟩
      ⟨hut.1.1, hut.1.2.trans hρ_pos.le⟩ hle
    linarith [hut.2]
  rw [Real.dist_eq, abs_lt]
  have hη_lt : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  constructor <;> linarith

private lemma levelPlaneMap_strictMono_box
    (g : MvPolynomial (Fin n) ℝ) (p q : EuclideanSpace ℝ (Fin n))
    (hgrad_ne : polyGrad g q ≠ 0) {b δ : ℝ} (hb_pos : 0 < b) (hδ : 0 < δ) :
    let w := polyGrad g q
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ ∧ ρ < b ∧
      (∀ t ∈ Icc (0 : ℝ) ρ, ∀ u ∈ Icc (-ρ) ρ,
        inner ℝ w w / 2 < inner ℝ (polyGrad g (levelPlaneMap p q w t u)) w) ∧
      (∀ t ∈ Icc (0 : ℝ) ρ, StrictMonoOn
        (fun u ↦ evalPoly g (levelPlaneMap p q w t u)) (Icc (-ρ) ρ)) := by
  set w : EuclideanSpace ℝ (Fin n) := polyGrad g q
  have hw_pos : 0 < inner ℝ w w := real_inner_self_pos.mpr hgrad_ne
  have hcont_Fu : Continuous (fun z : ℝ × ℝ ↦
      inner ℝ (polyGrad g (levelPlaneMap p q w z.1 z.2)) w) :=
    ((continuous_polyGrad g).comp (levelPlaneMap_continuous p q w)).inner continuous_const
  have hFu_00 : inner ℝ (polyGrad g (levelPlaneMap p q w 0 0)) w = inner ℝ w w := by
    simp [levelPlaneMap, w]
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.continuousAt_iff.mp hcont_Fu.continuousAt
    (inner ℝ w w / 2) (half_pos hw_pos)
  set ρ : ℝ := min (min (δ / 2) (ρ₀ / 2)) (b / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hδ) (half_pos hρ₀_pos)) (half_pos hb_pos)
  have hρ_lt_δ : ρ < δ :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  have hρ_lt_b : ρ < b := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb_pos)
  have hbox : ∀ t ∈ Icc (0 : ℝ) ρ, ∀ u ∈ Icc (-ρ) ρ,
      inner ℝ w w / 2 < inner ℝ (polyGrad g (levelPlaneMap p q w t u)) w := by
    intro t ht u hu
    have hdist : dist (t, u) (0, 0) < ρ₀ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hρ_lt_ρ₀ : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₀_pos))
      constructor
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hρ_lt_ρ₀
      · rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hval := hρ₀ hdist
    change dist (inner ℝ (polyGrad g (levelPlaneMap p q w t u)) w)
      (inner ℝ (polyGrad g (levelPlaneMap p q w 0 0)) w) < inner ℝ w w / 2 at hval
    rw [hFu_00, Real.dist_eq, abs_lt] at hval
    linarith
  refine ⟨ρ, hρ_pos, hρ_lt_δ, hρ_lt_b, hbox, fun t ht ↦ ?_⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc (-ρ) ρ)
    (fun u _ ↦ (hasDerivAt_evalPoly_levelPlaneMap_snd g p q w t u).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_evalPoly_levelPlaneMap_snd g p q w t u).deriv]
  exact lt_trans (half_pos hw_pos) (hbox t ht u ⟨hu.1.le, hu.2.le⟩)

private lemma levelPlaneMap_exists_curve
    (g : MvPolynomial (Fin n) ℝ) (p q : EuclideanSpace ℝ (Fin n))
    (hgq : evalPoly g q = 1)
    {b ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt_b : ρ < b)
    (hgt : ∀ t ∈ Ioo (0 : ℝ) b, 1 < evalPoly g (t • p + (1 - t) • q))
    (hmono : ∀ t ∈ Icc (0 : ℝ) ρ, StrictMonoOn
      (fun u ↦ evalPoly g (levelPlaneMap p q (polyGrad g q) t u)) (Icc (-ρ) ρ)) :
    let w := polyGrad g q
    ∃ (e : ℝ) (ψ : ℝ → ℝ), 0 < e ∧ e ≤ ρ ∧
      (∀ t ∈ Icc (0 : ℝ) e, evalPoly g (levelPlaneMap p q w t (-ρ)) < 1) ∧
      (∀ t ∈ Icc (0 : ℝ) e, ψ t ∈ Icc (-ρ) 0 ∧ evalPoly g (levelPlaneMap p q w t (ψ t)) = 1) ∧
      ψ 0 = 0 ∧ ψ e < 0 ∧ (∀ t ∈ Ioc (0 : ℝ) e, ψ t < 0) := by
  set w := polyGrad g q
  have hF00 : evalPoly g (levelPlaneMap p q w 0 0) = 1 := by
    rw [levelPlaneMap_zero, zero_smul, sub_zero, one_smul, zero_add, hgq]
  have hF0_neg_lt : evalPoly g (levelPlaneMap p q w 0 (-ρ)) < 1 := by
    rw [← hF00]
    exact hmono 0 ⟨le_rfl, hρ_pos.le⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, hρ_pos.le⟩
      (by linarith)
  have hF_neg_cont : Continuous (fun t : ℝ ↦ evalPoly g (levelPlaneMap p q w t (-ρ))) :=
    (continuous_evalPoly g).comp
      ((levelPlaneMap_continuous p q w).comp (continuous_id.prodMk continuous_const))
  obtain ⟨e₀, he₀_pos, he₀⟩ :=
    Metric.eventually_nhds_iff.mp (hF_neg_cont.continuousAt.eventually (Iio_mem_nhds hF0_neg_lt))
  set e : ℝ := min ρ (e₀ / 2)
  have he_pos : 0 < e := lt_min hρ_pos (half_pos he₀_pos)
  have he_le_ρ : e ≤ ρ := min_le_left _ _
  have hF_neg_lt : ∀ t ∈ Icc (0 : ℝ) e, evalPoly g (levelPlaneMap p q w t (-ρ)) < 1 := by
    intro t ht
    apply he₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self he₀_pos))
  have hexists_u : ∀ t ∈ Icc (0 : ℝ) e,
      ∃! u ∈ Icc (-ρ) 0, evalPoly g (levelPlaneMap p q w t u) = 1 := by
    intro t ht
    have hmono_t : StrictMonoOn
        (fun u ↦ evalPoly g (levelPlaneMap p q w t u)) (Icc (-ρ) 0) :=
      (hmono t ⟨ht.1, ht.2.trans he_le_ρ⟩).mono (Icc_subset_Icc_right hρ_pos.le)
    have hcont_u : ContinuousOn
        (fun u ↦ evalPoly g (levelPlaneMap p q w t u)) (Icc (-ρ) 0) :=
      fun u _ ↦ (hasDerivAt_evalPoly_levelPlaneMap_snd g p q w t u).continuousAt.continuousWithinAt
    have hge1 : 1 ≤ evalPoly g (levelPlaneMap p q w t 0) := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · exact hF00.ge
      · rw [levelPlaneMap_zero]
        exact (hgt t ⟨ht_pos, lt_of_le_of_lt (ht.2.trans he_le_ρ) hρ_lt_b⟩).le
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (by linarith : -ρ ≤ 0) hcont_u
      ⟨(hF_neg_lt t ht).le, hge1⟩
    exact ⟨u, ⟨hu_mem, hu_eq⟩, fun u' ⟨hu'_mem, hu'_eq⟩ ↦
      hmono_t.injOn hu'_mem hu_mem (hu'_eq.trans hu_eq.symm)⟩
  choose h hh_spec hh_uniq using hexists_u
  let ψ : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) e then h t ht else 0
  have hψ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) e), ψ t = h t ht := fun t ht ↦ by
    dsimp only [ψ]
    split_ifs
    rfl
  have hψ_mem : ∀ t ∈ Icc (0 : ℝ) e,
      ψ t ∈ Icc (-ρ) 0 ∧ evalPoly g (levelPlaneMap p q w t (ψ t)) = 1 := by
    intro t ht
    rw [hψ_eq t ht]
    exact hh_spec t ht
  have hψ0 : ψ 0 = 0 := by
    rw [hψ_eq 0 ⟨le_rfl, he_pos.le⟩]
    exact (hh_uniq 0 ⟨le_rfl, he_pos.le⟩ 0 ⟨⟨by linarith, le_rfl⟩, hF00⟩).symm
  have hψ_neg : ∀ t ∈ Ioc (0 : ℝ) e, ψ t < 0 := by
    intro t ht
    have hspec := hψ_mem t ⟨ht.1.le, ht.2⟩
    refine lt_of_le_of_ne hspec.1.2 fun hzero ↦ ?_
    have heq := hspec.2
    rw [hzero, levelPlaneMap_zero] at heq
    have hgt_t := hgt t ⟨ht.1, lt_of_le_of_lt (ht.2.trans he_le_ρ) hρ_lt_b⟩
    linarith
  exact ⟨e, ψ, he_pos, he_le_ρ, hF_neg_lt, hψ_mem, hψ0, hψ_neg e ⟨he_pos, le_rfl⟩, hψ_neg⟩

/-- **Key 1-dimensional implicit-function / level-set curve lemma**: let `F : ℝ² → ℝ` be
continuously differentiable (here `F(t, u) = evalPoly g (t • p + (1 - t) • q + u • ∇ g(q))`),
with `F(0, 0) = 1`, `∂F/∂t(0, 0) = 0`, and `∂F/∂u(0, 0) > 0`. Suppose `F(t, 0) > 1` on
`(0, b)`. Then for every `δ > 0` there exist `tStar ∈ (0, min b δ)` and `uStar < 0` with
`|uStar| < δ` such that `F(tStar, uStar) = 1` and `⟪∇ g(qStar), p - qStar⟫_ℝ > 0`. -/
private lemma exists_level_point_pos_tangent_inner
    (g : MvPolynomial (Fin n) ℝ)
    (p q : EuclideanSpace ℝ (Fin n))
    (hgq : evalPoly g q = 1)
    (hgrad_ne : polyGrad g q ≠ 0)
    {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 1)
    (hgt : ∀ t ∈ Ioo (0 : ℝ) b, 1 < evalPoly g (t • p + (1 - t) • q))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (tStar uStar : ℝ),
      tStar ∈ Ioo (0 : ℝ) (min b δ) ∧
      |uStar| < δ ∧
      evalPoly g (tStar • p + (1 - tStar) • q + uStar • polyGrad g q) = 1 ∧
      0 < inner ℝ (polyGrad g (tStar • p + (1 - tStar) • q + uStar • polyGrad g q))
            (p - (tStar • p + (1 - tStar) • q + uStar • polyGrad g q)) := by
  set w : EuclideanSpace ℝ (Fin n) := polyGrad g q
  set v : EuclideanSpace ℝ (Fin n) := p - q
  have hw_pos : 0 < inner ℝ w w := real_inner_self_pos.mpr hgrad_ne
  obtain ⟨ρ, hρ_pos, hρ_lt_δ, hρ_lt_b, hbox, hmono_box⟩ :=
    levelPlaneMap_strictMono_box g p q hgrad_ne hb_pos hδ
  obtain ⟨e, ψ, he_pos, he_le_ρ, hF_neg_lt, hψ_mem, hψ0, hψe, hψ_neg⟩ :=
    levelPlaneMap_exists_curve g p q hgq hρ_pos hρ_lt_b hgt hmono_box
  let F : ℝ → ℝ → ℝ := fun t u ↦ evalPoly g (levelPlaneMap p q w t u)
  have hF_cont : Continuous (fun z : ℝ × ℝ ↦ F z.1 z.2) :=
    (continuous_evalPoly g).comp (levelPlaneMap_continuous p q w)
  have hmono_full : ∀ t ∈ Icc (0 : ℝ) e, StrictMonoOn (fun u ↦ F t u) (Icc (-ρ) ρ) :=
    fun t ht ↦ hmono_box t ⟨ht.1, ht.2.trans he_le_ρ⟩
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) e) :=
    implicit_curve_continuousOn hρ_pos hF_cont hF_neg_lt hmono_full hψ_mem
  have hψ_deriv : ∀ t₀ ∈ Ioo (0 : ℝ) e,
      HasDerivAt ψ (-(inner ℝ (polyGrad g (levelPlaneMap p q w t₀ (ψ t₀))) v) /
        inner ℝ (polyGrad g (levelPlaneMap p q w t₀ (ψ t₀))) w) t₀ := by
    intro t₀ ht₀
    have hc_pos : 0 < inner ℝ (polyGrad g (levelPlaneMap p q w t₀ (ψ t₀))) w :=
      lt_trans (half_pos hw_pos)
        (hbox t₀ ⟨ht₀.1.le, ht₀.2.le.trans he_le_ρ⟩ (ψ t₀)
          ⟨(hψ_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩).1.1,
           (hψ_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩).1.2.trans hρ_pos.le⟩)
    have hψ_cAt : ContinuousAt ψ t₀ :=
      (hψ_cont t₀ ⟨ht₀.1.le, ht₀.2.le⟩).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have hF_diff : ∀ t ∈ Icc (0 : ℝ) e, F t (ψ t) = F t₀ (ψ t₀) := by
      intro t ht
      change evalPoly g (levelPlaneMap p q w t (ψ t)) =
        evalPoly g (levelPlaneMap p q w t₀ (ψ t₀))
      rw [(hψ_mem t ht).2, (hψ_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩).2]
    have hF_fd : HasFDerivAt (fun x : ℝ × ℝ ↦ F x.1 x.2)
        ((inner ℝ (polyGrad g (levelPlaneMap p q w t₀ (ψ t₀))) v) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
         (inner ℝ (polyGrad g (levelPlaneMap p q w t₀ (ψ t₀))) w) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, ψ t₀) := by
      simpa [F, v] using hasFDerivAt_evalPoly_levelPlaneMap g p q w (t₀, ψ t₀)
    exact implicit_curve_slope_tendsto ht₀ hc_pos hψ_cAt hF_diff hF_fd
  obtain ⟨tStar, htStar, hderiv_eq⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t ↦ -(inner ℝ (polyGrad g (levelPlaneMap p q w t (ψ t))) v) /
      inner ℝ (polyGrad g (levelPlaneMap p q w t (ψ t))) w)
    he_pos hψ_cont fun t ht ↦ hψ_deriv t ht
  have hcStar_pos : 0 < inner ℝ (polyGrad g (levelPlaneMap p q w tStar (ψ tStar))) w :=
    lt_trans (half_pos hw_pos)
      (hbox tStar ⟨htStar.1.le, htStar.2.le.trans he_le_ρ⟩ (ψ tStar)
        ⟨(hψ_mem tStar ⟨htStar.1.le, htStar.2.le⟩).1.1,
         (hψ_mem tStar ⟨htStar.1.le, htStar.2.le⟩).1.2.trans hρ_pos.le⟩)
  have htStar_lt : -(inner ℝ (polyGrad g (levelPlaneMap p q w tStar (ψ tStar))) v) /
      inner ℝ (polyGrad g (levelPlaneMap p q w tStar (ψ tStar))) w < 0 := by
    rw [hderiv_eq, hψ0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hψe he_pos
  have haStar_pos : 0 < inner ℝ (polyGrad g (levelPlaneMap p q w tStar (ψ tStar))) v := by
    rw [div_neg_iff] at htStar_lt
    rcases htStar_lt with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have huStar_neg : ψ tStar < 0 := hψ_neg tStar ⟨htStar.1, htStar.2.le⟩
  have h1mt_pos : 0 < 1 - tStar := by
    have ht_lt_b : tStar < b := lt_trans htStar.2 (lt_of_le_of_lt he_le_ρ hρ_lt_b)
    linarith [ht_lt_b, hb_le]
  have hdiff_eq : p - levelPlaneMap p q w tStar (ψ tStar) =
      (1 - tStar) • v + (-ψ tStar) • w := by
    simp only [levelPlaneMap, v, smul_sub, sub_smul, one_smul, neg_smul]
    abel
  have hinner_pos :
      0 < inner ℝ (polyGrad g (levelPlaneMap p q w tStar (ψ tStar)))
        (p - levelPlaneMap p q w tStar (ψ tStar)) := by
    rw [hdiff_eq, inner_add_right, inner_smul_right, inner_smul_right]
    exact add_pos (mul_pos h1mt_pos haStar_pos) (mul_pos (neg_pos.mpr huStar_neg) hcStar_pos)
  refine ⟨tStar, ψ tStar, ⟨htStar.1, lt_min (lt_trans htStar.2 (lt_of_le_of_lt he_le_ρ hρ_lt_b))
    (lt_trans htStar.2 (lt_of_le_of_lt he_le_ρ hρ_lt_δ))⟩, ?_, ?_, ?_⟩
  · have hmem := (hψ_mem tStar ⟨htStar.1.le, htStar.2.le⟩).1
    rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2, hρ_lt_δ]
  · exact (hψ_mem tStar ⟨htStar.1.le, htStar.2.le⟩).2
  · exact hinner_pos

/-- Sufficiency under disjoint active boundary faces: if `polyGrad (g i) q ≠ 0` on
`activeBoundary g i` and active faces are pairwise disjoint (`evalPoly (g j) q < 1` on
`activeBoundary g i` for `i ≠ j`), then `tangentKernel g ⊆ Convex.starKernel (semialgebraicSet g)`.
-/
theorem tangentKernel_subset_starKernel_of_disjoint_faces
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hgrad : ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
      q ∈ activeBoundary g i → polyGrad (g i) q ≠ 0)
    (hdisj : ∀ (i j : Fin m), i ≠ j → ∀ q ∈ activeBoundary g i, evalPoly (g j) q < 1) :
    tangentKernel g ⊆ Convex.starKernel (semialgebraicSet g) := by
  intro p hp
  rw [Convex.mem_starKernel_iff_forall_Icc]
  intro q₀ hq₀
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁_Icc, ht₁_out⟩ := hnot
  let L : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • p + (1 - t) • q₀
  have hL_cont : Continuous L :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hL0 : L 0 ∈ semialgebraicSet g := by simpa [L] using hq₀
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) t₁ | ∀ s ∈ Icc (0 : ℝ) t, L s ∈ semialgebraicSet g}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht₁_Icc.1⟩, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rwa [hs0]
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
  set a : ℝ := sSup S
  have ha_ge0 : 0 ≤ a := le_csSup hS_bdd h0S
  have ha_le1 : a ≤ t₁ := csSup_le hS_ne fun t ht ↦ ht.1.2
  have hLa_mem : L a ∈ semialgebraicSet g := by
    by_cases ha0 : a = 0
    · rwa [ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_ge0 (Ne.symm ha0)
      have hLa_cl : L a ∈ closure (semialgebraicSet g) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hL_cont.continuousAt ε hε
        obtain ⟨t, htS, ht_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp (sub_lt_self a hδ_pos)
        refine ⟨L t, htS.2 t ⟨htS.1.1, le_rfl⟩, ?_⟩
        rw [dist_comm]
        apply hδ
        rw [Real.dist_eq, abs_lt]
        have ht_le : t ≤ a := le_csSup hS_bdd htS
        constructor <;> linarith
      exact (isClosed_semialgebraicSet g).closure_eq ▸ hLa_cl
  have ha_lt : a < t₁ := by
    refine lt_of_le_of_ne ha_le1 fun heq ↦ ?_
    rw [heq] at hLa_mem
    exact ht₁_out hLa_mem
  have ha_lt1 : a < 1 := lt_of_lt_of_le ha_lt ht₁_Icc.2
  have hex_out : ∀ k : ℕ, ∃ s ∈ Ioo a (min t₁ (a + 1 / ((k : ℝ) + 1))),
      L s ∉ semialgebraicSet g := by
    intro k
    have hstep : a < min t₁ (a + 1 / ((k : ℝ) + 1)) :=
      lt_min ha_lt (lt_add_of_pos_right a (by positivity))
    by_contra hall
    push Not at hall
    let mpt : ℝ := (a + min t₁ (a + 1 / ((k : ℝ) + 1))) / 2
    have hm_gt : a < mpt := by dsimp only [mpt]; linarith [hstep]
    have hm_lt : mpt < min t₁ (a + 1 / ((k : ℝ) + 1)) := by dsimp only [mpt]; linarith [hstep]
    have hmS : mpt ∈ S := by
      refine ⟨⟨by linarith, hm_lt.le.trans (min_le_left _ _)⟩, fun s hs ↦ ?_⟩
      rcases lt_trichotomy s a with hsa | rfl | hsa
      · obtain ⟨t, htS, ht_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hsa
        exact htS.2 s ⟨hs.1, ht_gt.le⟩
      · exact hLa_mem
      · exact hall s ⟨hsa, lt_of_le_of_lt hs.2 hm_lt⟩
    linarith [le_csSup hS_bdd hmS]
  have hviol : ∀ k : ℕ, ∃ (i : Fin m) (s : ℝ),
      s ∈ Ioo a (min t₁ (a + 1 / ((k : ℝ) + 1))) ∧ 1 < evalPoly (g i) (L s) := by
    intro k
    obtain ⟨s, hs_mem, hs_out⟩ := hex_out k
    simp only [mem_semialgebraicSet_iff, not_forall, not_le] at hs_out
    obtain ⟨i, hi⟩ := hs_out
    exact ⟨i, s, hs_mem, hi⟩
  choose idx sseq hsseq_mem hsseq_gt using hviol
  have hinf : ∃ i : Fin m, {k : ℕ | idx k = i}.Infinite := by
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber idx
    exact ⟨i, Set.infinite_coe_iff.mp hi⟩
  obtain ⟨i, hi_inf⟩ := hinf
  have hgi_a : evalPoly (g i) (L a) = 1 := by
    refine le_antisymm (hLa_mem i) ?_
    by_contra hlt
    push Not at hlt
    have hcont_i : Continuous (fun t ↦ evalPoly (g i) (L t)) :=
      (continuous_evalPoly (g i)).comp hL_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_i.continuousAt
      (1 - evalPoly (g i) (L a)) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    obtain ⟨k, hk_eq, hk_ge⟩ := hi_inf.exists_gt N
    have hsk := hsseq_mem k
    have hdist_sk : dist (sseq k) a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsk.1)]
      have h1 : sseq k - a < 1 / ((k : ℝ) + 1) := by
        linarith [min_le_right t₁ (a + 1 / ((k : ℝ) + 1)), hsk.2]
      have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge.le
        linarith
      exact lt_of_lt_of_le h1 (h2.trans hN.le)
    have hval := hδ hdist_sk
    rw [Real.dist_eq, abs_lt] at hval
    have hgt1 : 1 < evalPoly (g i) (L (sseq k)) := hk_eq ▸ hsseq_gt k
    linarith
  set q : EuclideanSpace ℝ (Fin n) := L a
  have hq_act : q ∈ activeBoundary g i := ⟨hgi_a, hLa_mem⟩
  have hexists_interval : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) b, 1 < evalPoly (g i) (t • p + (1 - t) • q) := by
    let P : Polynomial ℝ :=
      MvPolynomial.aeval (fun j : Fin n ↦
        Polynomial.C (p.ofLp j - q.ofLp j) * Polynomial.X + Polynomial.C (q.ofLp j)) (g i) - 1
    have hP_eval : ∀ t : ℝ, P.eval t = evalPoly (g i) (t • p + (1 - t) • q) - 1 := by
      intro t
      have hsub : ∀ r : MvPolynomial (Fin n) ℝ,
          Polynomial.eval t (MvPolynomial.aeval (fun j : Fin n ↦
            Polynomial.C (p.ofLp j - q.ofLp j) * Polynomial.X + Polynomial.C (q.ofLp j)) r) =
          evalPoly r (t • p + (1 - t) • q) := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp [evalPoly_C]
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [map_add, Polynomial.eval_add, evalPoly_add, hr₁, hr₂]
        | mul_X r₁ j hr₁ =>
          simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, evalPoly_mul, evalPoly_X, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, hr₁]
          ring
      simp only [P, Polynomial.eval_sub, Polynomial.eval_one, hsub]
    have hreparam : ∀ t : ℝ, t • p + (1 - t) • q = L (a + (1 - a) * t) := by
      intro t
      simp only [L, q]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
    have hP_ne : P ≠ 0 := by
      intro hzero
      obtain ⟨k, hk_eq, _⟩ := hi_inf.exists_gt 0
      set u := (sseq k - a) / (1 - a)
      have hu_eq : L (a + (1 - a) * u) = L (sseq k) := by
        congr 1; simp only [u]; field_simp [h1ma_pos.ne']; ring
      have hpos : 0 < P.eval u := by
        rw [hP_eval, hreparam, hu_eq]
        have hgt1 : 1 < evalPoly (g i) (L (sseq k)) := hk_eq ▸ hsseq_gt k
        linarith
      rw [hzero, Polynomial.eval_zero] at hpos
      exact lt_irrefl 0 hpos
    let posRoots : Finset ℝ := P.roots.toFinset.filter (fun r ↦ 0 < r)
    set b : ℝ := if hne : posRoots.Nonempty then min 1 (posRoots.min' hne) else 1
    have hb_pos : 0 < b := by
      dsimp only [b]
      split_ifs with hne
      · refine lt_min zero_lt_one ?_
        have hmem := Finset.min'_mem posRoots hne
        exact (Finset.mem_filter.mp hmem).2
      · exact zero_lt_one
    have hb_le1 : b ≤ 1 := by
      dsimp only [b]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hno_root : ∀ t ∈ Ioo (0 : ℝ) b, P.eval t ≠ 0 := by
      intro t ht hroot
      have ht_mem : t ∈ posRoots := by
        simp only [posRoots, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
          Polynomial.IsRoot.def]
        exact ⟨hroot, ht.1⟩
      have hne : posRoots.Nonempty := ⟨t, ht_mem⟩
      have hmin_le : posRoots.min' hne ≤ t := Finset.min'_le posRoots t ht_mem
      have hb_le_min : b ≤ posRoots.min' hne := by
        simp only [b, hne, ↓reduceDIte]
        exact min_le_right _ _
      linarith [ht.2]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos h1ma_pos hb_pos)
    obtain ⟨k, hk_eq, hk_ge⟩ := hi_inf.exists_gt N
    set u₀ : ℝ := (sseq k - a) / (1 - a)
    have hu₀_pos : 0 < u₀ := div_pos (sub_pos.mpr (hsseq_mem k).1) h1ma_pos
    have hu₀_lt_b : u₀ < b := by
      rw [div_lt_iff₀ h1ma_pos]
      have hsk_lt : sseq k - a < 1 / ((k : ℝ) + 1) := by
        linarith [(hsseq_mem k).2, min_le_right t₁ (a + 1 / ((k : ℝ) + 1))]
      have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge.le
        linarith
      linarith [mul_comm b (1 - a)]
    have hu₀_P : 0 < P.eval u₀ := by
      rw [hP_eval, hreparam]
      have hu_eq : L (a + (1 - a) * u₀) = L (sseq k) := by
        congr 1; simp only [u₀]; field_simp [h1ma_pos.ne']; ring
      rw [hu_eq]
      have hgt1 : 1 < evalPoly (g i) (L (sseq k)) := hk_eq ▸ hsseq_gt k
      linarith
    refine ⟨b, hb_pos, hb_le1, fun t ht ↦ ?_⟩
    have hPt_pos : 0 < P.eval t := by
      by_contra hle
      push Not at hle
      have hlt : P.eval t < 0 := lt_of_le_of_ne hle (hno_root t ht)
      rcases le_total t u₀ with htu | hut
      · have h0_in : (0 : ℝ) ∈ Icc (P.eval t) (P.eval u₀) := ⟨hlt.le, hu₀_P.le⟩
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc htu P.continuous.continuousOn h0_in
        exact hno_root c ⟨lt_of_lt_of_le ht.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 hu₀_lt_b⟩ hc_eq
      · have h0_in : (0 : ℝ) ∈ Icc (P.eval t) (P.eval u₀) := ⟨hlt.le, hu₀_P.le⟩
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hut P.continuous.continuousOn h0_in
        exact hno_root c ⟨lt_of_lt_of_le hu₀_pos hc_mem.1, lt_of_le_of_lt hc_mem.2 ht.2⟩ hc_eq
    linarith [hP_eval t]
  obtain ⟨b, hb_pos, hb_le1, hgt_b⟩ := hexists_interval
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      ∀ (j : Fin m), j ≠ i → ∀ (t u : ℝ), t ∈ Ioo (0 : ℝ) δ → |u| < δ →
        evalPoly (g j) (t • p + (1 - t) • q + u • polyGrad (g i) q) ≤ 1 := by
    have hcont_j : ∀ j : Fin m, Continuous (fun z : ℝ × ℝ ↦
        evalPoly (g j) (z.1 • p + (1 - z.1) • q + z.2 • polyGrad (g i) q)) := fun j ↦
      (continuous_evalPoly (g j)).comp
        (((continuous_fst.smul continuous_const).add
          ((continuous_const.sub continuous_fst).smul continuous_const)).add
            (continuous_snd.smul continuous_const))
    have hex_j : ∀ j : Fin m, ∃ δ_j : ℝ, 0 < δ_j ∧
        (j ≠ i → ∀ z : ℝ × ℝ, dist z (0, 0) < δ_j →
          evalPoly (g j) (z.1 • p + (1 - z.1) • q + z.2 • polyGrad (g i) q) ≤ 1) := by
      intro j
      by_cases hji : j = i
      · exact ⟨1, zero_lt_one, fun h ↦ absurd hji h⟩
      · have hlt_j : evalPoly (g j) q < 1 := hdisj i j (Ne.symm hji) q hq_act
        have h0_eq :
            evalPoly (g j) ((0 : ℝ) • p + (1 - (0 : ℝ)) • q + (0 : ℝ) • polyGrad (g i) q) =
              evalPoly (g j) q := by simp
        obtain ⟨δ_j, hδj_pos, hδj⟩ := Metric.continuousAt_iff.mp (hcont_j j).continuousAt
          (1 - evalPoly (g j) q) (by linarith)
        refine ⟨δ_j, hδj_pos, fun _ z hz ↦ ?_⟩
        have hval := hδj hz
        change dist (evalPoly (g j) (z.1 • p + (1 - z.1) • q + z.2 • polyGrad (g i) q))
            (evalPoly (g j) ((0 : ℝ) • p + (1 - (0 : ℝ)) • q + (0 : ℝ) • polyGrad (g i) q)) <
          1 - evalPoly (g j) q at hval
        rw [h0_eq, Real.dist_eq, abs_lt] at hval
        linarith
    choose δfun hδfun_pos hδfun using hex_j
    let δ : ℝ := (Finset.univ : Finset (Fin m)).inf' ⟨i, Finset.mem_univ i⟩ δfun
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδfun_pos j
    refine ⟨δ, hδ_pos, fun j hji t u ht hu ↦ ?_⟩
    apply hδfun j hji (t, u)
    rw [Prod.dist_eq, max_lt_iff]
    have hδ_le : δ ≤ δfun j := Finset.inf'_le δfun (Finset.mem_univ j)
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 hδ_le
    · rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hu hδ_le
  obtain ⟨δ, hδ_pos, hδ_other⟩ := hδ_exists
  obtain ⟨tStar, uStar, htStar_mem, huStar_abs, hg_eq, hinner_pos⟩ :=
    exists_level_point_pos_tangent_inner (g i) p q hq_act.1 (hgrad i q hq_act)
      hb_pos hb_le1 hgt_b hδ_pos
  set qStar : EuclideanSpace ℝ (Fin n) :=
    tStar • p + (1 - tStar) • q + uStar • polyGrad (g i) q
  have hqStar_act : qStar ∈ activeBoundary g i := by
    refine ⟨hg_eq, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact hg_eq.le
    · exact hδ_other j hji tStar uStar
        ⟨htStar_mem.1, lt_of_lt_of_le htStar_mem.2 (min_le_right _ _)⟩ huStar_abs
  linarith [hp i qStar hqStar_act]

/-- Full equivalence under disjoint active boundary faces: if `polyGrad (g i) q ≠ 0` on
`activeBoundary g i` and active faces are pairwise disjoint (`evalPoly (g j) q < 1` on
`activeBoundary g i` for `i ≠ j`), then `Convex.starKernel (semialgebraicSet g) = tangentKernel g`.
-/
theorem starKernel_eq_tangentKernel_of_disjoint_faces
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hgrad : ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
      q ∈ activeBoundary g i → polyGrad (g i) q ≠ 0)
    (hdisj : ∀ (i j : Fin m), i ≠ j → ∀ q ∈ activeBoundary g i, evalPoly (g j) q < 1) :
    Convex.starKernel (semialgebraicSet g) = tangentKernel g :=
  Subset.antisymm (starKernel_subset_tangentKernel g)
    (tangentKernel_subset_starKernel_of_disjoint_faces hgrad hdisj)

/-- Single-constraint equivalence (`m = 1`): for a single polynomial inequality
`semialgebraicSet g = {x | evalPoly (g 0) x ≤ 1}` with non-vanishing gradient on
`activeBoundary g 0`, `Convex.starKernel (semialgebraicSet g) = tangentKernel g` unconditionally. -/
theorem starKernel_eq_tangentKernel_single
    {g : Fin 1 → MvPolynomial (Fin n) ℝ}
    (hgrad : ∀ q ∈ activeBoundary g 0, polyGrad (g 0) q ≠ 0) :
    Convex.starKernel (semialgebraicSet g) = tangentKernel g :=
  starKernel_eq_tangentKernel_of_disjoint_faces
    (fun i q hq ↦ by fin_cases i; exact hgrad q hq)
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij)

end TangentKernelSufficiency

/-! ### Section 5.1: Outer Kernel Approximation (Algorithm 2) -/

section OuterKernelApprox

variable {n m : ℕ}

/-- The polyhedral outer kernel approximation generated by finitely many active boundary samples
`samples : List (BoundarySample g)`. -/
def outerKernelApprox {g : Fin m → MvPolynomial (Fin n) ℝ}
    (samples : List (BoundarySample g)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ s ∈ samples, ∀ i ∈ s.activeIdx,
    inner ℝ (polyGrad (g i) s.point) (x - s.point) ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2203_13071.outerKernelApprox`. -/
theorem outerKernelApprox_def {g : Fin m → MvPolynomial (Fin n) ℝ}
    (samples : List (BoundarySample g)) :
    outerKernelApprox samples =
      {x | ∀ s ∈ samples, ∀ i ∈ s.activeIdx,
        inner ℝ (polyGrad (g i) s.point) (x - s.point) ≤ 0} := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.outerKernelApprox`. -/
@[simp, grind =]
theorem mem_outerKernelApprox_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {samples : List (BoundarySample g)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ outerKernelApprox samples ↔
      ∀ s ∈ samples, ∀ i ∈ s.activeIdx,
        inner ℝ (polyGrad (g i) s.point) (x - s.point) ≤ 0 := Iff.rfl

/-- `outerKernelApprox` is always convex. -/
theorem convex_outerKernelApprox {g : Fin m → MvPolynomial (Fin n) ℝ}
    (samples : List (BoundarySample g)) :
    Convex ℝ (outerKernelApprox samples) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab s hs i hi
  have hsub : (a • x₁ + b • x₂) - s.point = a • (x₁ - s.point) + b • (x₂ - s.point) := by
    have hp1 : (a + b) • s.point = s.point := by rw [hab, one_smul]
    calc a • x₁ + b • x₂ - s.point = a • x₁ + b • x₂ - (a + b) • s.point := by rw [hp1]
      _ = a • x₁ + b • x₂ - (a • s.point + b • s.point) := by rw [add_smul]
      _ = (a • x₁ - a • s.point) + (b • x₂ - b • s.point) := by abel
      _ = a • (x₁ - s.point) + b • (x₂ - s.point) := by rw [smul_sub, smul_sub]
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx₁ s hs i hi))
    (mul_nonpos_of_nonneg_of_nonpos hb (hx₂ s hs i hi))

/-- Any outer approximation `outerKernelApprox samples` generated by boundary samples contains
`tangentKernel g`. -/
theorem tangentKernel_subset_outerKernelApprox {g : Fin m → MvPolynomial (Fin n) ℝ}
    (samples : List (BoundarySample g)) :
    tangentKernel g ⊆ outerKernelApprox samples := by
  intro x hx s _ i hi
  exact hx i s.point ⟨s.active_eq i hi, s.mem_set⟩

/-- Any outer approximation `outerKernelApprox samples` contains
`Convex.starKernel (semialgebraicSet g)`. -/
theorem starKernel_subset_outerKernelApprox {g : Fin m → MvPolynomial (Fin n) ℝ}
    (samples : List (BoundarySample g)) :
    Convex.starKernel (semialgebraicSet g) ⊆ outerKernelApprox samples :=
  (starKernel_subset_tangentKernel g).trans (tangentKernel_subset_outerKernelApprox samples)

/-- Non-star-convexity certificate: if `outerKernelApprox samples = ∅`, then
`semialgebraicSet g` is not star-convex (`¬ Convex.IsStarConvex (semialgebraicSet g)`). -/
theorem not_isStarConvex_of_outerKernelApprox_empty {g : Fin m → MvPolynomial (Fin n) ℝ}
    {samples : List (BoundarySample g)} (hempty : outerKernelApprox samples = ∅) :
    ¬ Convex.IsStarConvex (semialgebraicSet g) := by
  intro hstar
  obtain ⟨x, hx⟩ := hstar
  have hx' : x ∈ outerKernelApprox samples := starKernel_subset_outerKernelApprox samples hx
  rw [hempty] at hx'
  exact hx'

end OuterKernelApprox

/-! ### Section 5.2: Inner Kernel Approximation (`FindSupport` & Algorithm 3) -/

section InnerKernelApprox

variable {n m : ℕ}

/-- Polynomial representation of the directional gradient constraint for
`xk : EuclideanSpace ℝ (Fin n)` and polynomial `g`:
`-⟪∇ g(x), xk - x⟫_ℝ = ∑ r, ∂_r g(x) * (x_r - xk_r)`. -/
noncomputable def tangentPoly (g : MvPolynomial (Fin n) ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ r : Fin n, MvPolynomial.pderiv r g * (X r - C (xk.ofLp r))

/-- Definitional unfolding of `Papers.arxiv_2203_13071.tangentPoly`. -/
theorem tangentPoly_def (g : MvPolynomial (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    tangentPoly g xk = ∑ r : Fin n, MvPolynomial.pderiv r g * (X r - C (xk.ofLp r)) := rfl

/-- Evaluation of `tangentPoly g xk` at `q` equals `-inner ℝ (polyGrad g q) (xk - q)`. -/
@[simp, grind =]
theorem evalPoly_tangentPoly (g : MvPolynomial (Fin n) ℝ)
    (xk q : EuclideanSpace ℝ (Fin n)) :
    evalPoly (tangentPoly g xk) q = -inner ℝ (polyGrad g q) (xk - q) := by
  rw [tangentPoly_def, evalPoly_sum, inner_polyGrad, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [evalPoly_mul, evalPoly_sub, evalPoly_X, evalPoly_C, PiLp.sub_apply]
  ring

/-- SOS feasibility condition for the inner kernel support problem: a point `xk` satisfies
`FindSupportFeasible g xk` if for every `i : Fin m`, there exist polynomial multipliers
`lam i j : MvPolynomial (Fin n) ℝ` with `IsSumSq (lam i j)` for `j ≠ i` (leaving `lam i i` free on
the active equality `1 - g i = 0`) such that
`IsSumSq (tangentPoly (g i) xk - ∑ j, lam i j * (1 - g j))`. -/
def FindSupportFeasible (g : Fin m → MvPolynomial (Fin n) ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ lam : Fin m → Fin m → MvPolynomial (Fin n) ℝ,
    (∀ i j, j ≠ i → IsSumSq (lam i j)) ∧
    (∀ i, IsSumSq (tangentPoly (g i) xk - ∑ j : Fin m, lam i j * (1 - g j)))

/-- Definitional unfolding of `Papers.arxiv_2203_13071.FindSupportFeasible`. -/
theorem findSupportFeasible_def (g : Fin m → MvPolynomial (Fin n) ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    FindSupportFeasible g xk =
      (∃ lam : Fin m → Fin m → MvPolynomial (Fin n) ℝ,
        (∀ i j, j ≠ i → IsSumSq (lam i j)) ∧
        (∀ i, IsSumSq (tangentPoly (g i) xk - ∑ j : Fin m, lam i j * (1 - g j)))) := rfl

/-- Characterization of `Papers.arxiv_2203_13071.FindSupportFeasible`. -/
@[simp, grind =]
theorem findSupportFeasible_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} :
    FindSupportFeasible g xk ↔
      ∃ lam : Fin m → Fin m → MvPolynomial (Fin n) ℝ,
        (∀ i j, j ≠ i → IsSumSq (lam i j)) ∧
        (∀ i, IsSumSq (tangentPoly (g i) xk - ∑ j : Fin m, lam i j * (1 - g j))) := Iff.rfl

/-- Every point `xk` satisfying `FindSupportFeasible g xk` belongs to `tangentKernel g`. -/
theorem FindSupportFeasible.mem_tangentKernel {g : Fin m → MvPolynomial (Fin n) ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} (hfeas : FindSupportFeasible g xk) :
    xk ∈ tangentKernel g := by
  obtain ⟨lam, hlam, hsos⟩ := hfeas
  intro i q hq
  have h1 := evalPoly_nonneg_of_isSumSq (hsos i) q
  simp only [evalPoly_sub, evalPoly_tangentPoly, evalPoly_sum, evalPoly_mul, evalPoly_one] at h1
  have hsum_nn : 0 ≤ ∑ j : Fin m, evalPoly (lam i j) q * (1 - evalPoly (g j) q) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [hq.1, sub_self, mul_zero]
    · exact mul_nonneg (evalPoly_nonneg_of_isSumSq (hlam i j hji) q) (sub_nonneg.mpr (hq.2 j))
  linarith

/-- Under non-vanishing active gradients and disjoint active boundary faces, every point `xk`
satisfying `FindSupportFeasible g xk` belongs to `Convex.starKernel (semialgebraicSet g)`. -/
theorem FindSupportFeasible.mem_starKernel_of_disjoint_faces
    {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hgrad : ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
      q ∈ activeBoundary g i → polyGrad (g i) q ≠ 0)
    (hdisj : ∀ (i j : Fin m), i ≠ j → ∀ q ∈ activeBoundary g i, evalPoly (g j) q < 1)
    {xk : EuclideanSpace ℝ (Fin n)} (hfeas : FindSupportFeasible g xk) :
    xk ∈ Convex.starKernel (semialgebraicSet g) :=
  tangentKernel_subset_starKernel_of_disjoint_faces hgrad hdisj hfeas.mem_tangentKernel

/-- Degree-bounded version of `FindSupportFeasible` restricting off-diagonal SOS multipliers
`lam i j` (`j ≠ i`) via `IsBoundedDegreeSOS d` and diagonal equality multipliers `lam i i` to
`totalDegree ≤ 2 * d`. -/
def FindSupportBoundedFeasible (g : Fin m → MvPolynomial (Fin n) ℝ) (d : ℕ)
    (xk : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ lam : Fin m → Fin m → MvPolynomial (Fin n) ℝ,
    (∀ i, (lam i i).totalDegree ≤ 2 * d) ∧
    (∀ i j, j ≠ i → Optimization.SumOfSquares.IsBoundedDegreeSOS d (lam i j)) ∧
    (∀ i, IsSumSq (tangentPoly (g i) xk - ∑ j : Fin m, lam i j * (1 - g j)))

/-- Definitional unfolding of `Papers.arxiv_2203_13071.FindSupportBoundedFeasible`. -/
theorem findSupportBoundedFeasible_def (g : Fin m → MvPolynomial (Fin n) ℝ) (d : ℕ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    FindSupportBoundedFeasible g d xk =
      (∃ lam : Fin m → Fin m → MvPolynomial (Fin n) ℝ,
        (∀ i, (lam i i).totalDegree ≤ 2 * d) ∧
        (∀ i j, j ≠ i → Optimization.SumOfSquares.IsBoundedDegreeSOS d (lam i j)) ∧
        (∀ i, IsSumSq (tangentPoly (g i) xk - ∑ j : Fin m, lam i j * (1 - g j)))) := rfl

/-- Characterization of `Papers.arxiv_2203_13071.FindSupportBoundedFeasible`. -/
@[simp, grind =]
theorem findSupportBoundedFeasible_iff {g : Fin m → MvPolynomial (Fin n) ℝ} {d : ℕ}
    {xk : EuclideanSpace ℝ (Fin n)} :
    FindSupportBoundedFeasible g d xk ↔
      ∃ lam : Fin m → Fin m → MvPolynomial (Fin n) ℝ,
        (∀ i, (lam i i).totalDegree ≤ 2 * d) ∧
        (∀ i j, j ≠ i → Optimization.SumOfSquares.IsBoundedDegreeSOS d (lam i j)) ∧
        (∀ i, IsSumSq (tangentPoly (g i) xk - ∑ j : Fin m, lam i j * (1 - g j))) := Iff.rfl

/-- Increasing the multiplier half-degree `d₁ ≤ d₂` preserves `FindSupportBoundedFeasible`. -/
theorem FindSupportBoundedFeasible.mono_deg {g : Fin m → MvPolynomial (Fin n) ℝ} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) {xk : EuclideanSpace ℝ (Fin n)}
    (hfeas : FindSupportBoundedFeasible g d₁ xk) :
    FindSupportBoundedFeasible g d₂ xk := by
  obtain ⟨lam, hdiag, hlam, hsos⟩ := hfeas
  exact ⟨lam, fun i ↦ (hdiag i).trans (Nat.mul_le_mul_left 2 hd),
    fun i j hji ↦ (hlam i j hji).mono hd, hsos⟩

/-- Any `FindSupportBoundedFeasible g d xk` implies `FindSupportFeasible g xk`. -/
theorem FindSupportBoundedFeasible.toFindSupportFeasible {g : Fin m → MvPolynomial (Fin n) ℝ}
    {d : ℕ} {xk : EuclideanSpace ℝ (Fin n)} (hfeas : FindSupportBoundedFeasible g d xk) :
    FindSupportFeasible g xk := by
  obtain ⟨lam, _, hlam, hsos⟩ := hfeas
  exact ⟨lam, fun i j hji ↦ (hlam i j hji).isSumSq, hsos⟩

/-- Monotonicity of the degree-`d` SOS support lower bound: for any direction `c` and `d₁ ≤ d₂`,
the supremum of `inner ℝ c xk` over degree-`d₁` feasible points is at most the supremum over
degree-`d₂` feasible points (provided degree-`d₁` is feasible and degree-`d₂` is bounded above). -/
theorem findSupportBounded_sSup_mono {g : Fin m → MvPolynomial (Fin n) ℝ}
    (c : EuclideanSpace ℝ (Fin n)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hne : {xk : EuclideanSpace ℝ (Fin n) | FindSupportBoundedFeasible g d₁ xk}.Nonempty)
    (hbdd : BddAbove ((fun xk ↦ inner ℝ c xk) ''
      {xk : EuclideanSpace ℝ (Fin n) | FindSupportBoundedFeasible g d₂ xk})) :
    sSup ((fun xk ↦ inner ℝ c xk) ''
      {xk : EuclideanSpace ℝ (Fin n) | FindSupportBoundedFeasible g d₁ xk}) ≤
    sSup ((fun xk ↦ inner ℝ c xk) ''
      {xk : EuclideanSpace ℝ (Fin n) | FindSupportBoundedFeasible g d₂ xk}) := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨xk, hxk, rfl⟩
  exact le_csSup hbdd ⟨xk, hxk.mono_deg hd, rfl⟩

/-- The polytopic inner kernel approximation `convexHull ℝ pts` generated by a family of
`FindSupport`-feasible points `pts`. -/
def innerKernelApprox (pts : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ pts

/-- Definitional unfolding of `Papers.arxiv_2203_13071.innerKernelApprox`. -/
theorem innerKernelApprox_def (pts : Set (EuclideanSpace ℝ (Fin n))) :
    innerKernelApprox pts = convexHull ℝ pts := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.innerKernelApprox`. -/
@[simp, grind =]
theorem mem_innerKernelApprox_iff {pts : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ innerKernelApprox pts ↔ x ∈ convexHull ℝ pts := Iff.rfl

/-- If every point in `pts` satisfies `FindSupportFeasible g`, then `innerKernelApprox pts` is
contained in `tangentKernel g`. -/
theorem innerKernelApprox_subset_tangentKernel {g : Fin m → MvPolynomial (Fin n) ℝ}
    {pts : Set (EuclideanSpace ℝ (Fin n))} (hfeas : ∀ xk ∈ pts, FindSupportFeasible g xk) :
    innerKernelApprox pts ⊆ tangentKernel g :=
  convexHull_min (fun xk hxk ↦ (hfeas xk hxk).mem_tangentKernel) (convex_tangentKernel g)

/-- Under non-vanishing active gradients and disjoint active boundary faces, if every point in `pts`
satisfies `FindSupportFeasible g`, then `innerKernelApprox pts` is contained in
`Convex.starKernel (semialgebraicSet g)`. -/
theorem innerKernelApprox_subset_starKernel {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hgrad : ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
      q ∈ activeBoundary g i → polyGrad (g i) q ≠ 0)
    (hdisj : ∀ (i j : Fin m), i ≠ j → ∀ q ∈ activeBoundary g i, evalPoly (g j) q < 1)
    {pts : Set (EuclideanSpace ℝ (Fin n))} (hfeas : ∀ xk ∈ pts, FindSupportFeasible g xk) :
    innerKernelApprox pts ⊆ Convex.starKernel (semialgebraicSet g) :=
  (innerKernelApprox_subset_tangentKernel hfeas).trans
    (tangentKernel_subset_starKernel_of_disjoint_faces hgrad hdisj)

/-- Under non-vanishing active gradients and disjoint active boundary faces, a single point `xk`
satisfying `FindSupportFeasible g xk` certifies that `semialgebraicSet g` is star-convex. -/
theorem isStarConvex_of_findSupportFeasible {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hgrad : ∀ (i : Fin m) (q : EuclideanSpace ℝ (Fin n)),
      q ∈ activeBoundary g i → polyGrad (g i) q ≠ 0)
    (hdisj : ∀ (i j : Fin m), i ≠ j → ∀ q ∈ activeBoundary g i, evalPoly (g j) q < 1)
    {xk : EuclideanSpace ℝ (Fin n)} (hfeas : FindSupportFeasible g xk) :
    Convex.IsStarConvex (semialgebraicSet g) :=
  ⟨xk, hfeas.mem_starKernel_of_disjoint_faces hgrad hdisj⟩

end InnerKernelApprox

end Papers.arxiv_2203_13071

