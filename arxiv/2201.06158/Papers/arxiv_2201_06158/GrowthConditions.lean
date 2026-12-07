module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06158.DomainGeometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Growth Conditions and Radial Subdifferential Bounds

Section 3 growth conditions, integral estimates, and radial-subgradient bounds for P. Bettiol and
C. Mariconda, *Uniform boundedness for the optimal controls of a discontinuous, non--convex Bolza
problem* (`arXiv:2201.06158v1`).

## Main declarations

* `Papers.arxiv_2201_06158.mem_radialRSubdiff_of_convexOn_hasDerivAt`,
  `Papers.arxiv_2201_06158.mem_radialMuSubdiff_of_convexOn_hasFDerivAt`,
  `Papers.arxiv_2201_06158.eq_of_mem_radialMuSubdiff_of_hasFDerivAt`: differentiable
  specializations of $\partial_r \Lambda(s, y, r u)|_{r=1}$ and
  $\partial_\mu(\Lambda(s, y, u / \mu) \mu)|_{\mu=1}$.
* `Papers.arxiv_2201_06158.conditionG_of_superlinear`,
  `Papers.arxiv_2201_06158.conditionG_ae_of_isSuperlinear`: superlinearity `(G_\Theta)` with
  uniform upper bound on a sphere $\|w\| = r_0$ implies Condition `(G)`.
* `Papers.arxiv_2201_06158.aeMeasurable_comp_pair`,
  `Papers.arxiv_2201_06158.prop_role_phi_c`: $L^1$ control bound, positive measure of
  $\{s \in [t, T] : \|u(s)\| < c\}$, and $\Phi(B)$ integral estimate.
* `Papers.arxiv_2201_06158.inf_lowPValues_ne_bot_of_conditionHWitness`: finiteness of the
  large-control supremum and non-$-\infty$ property of the small-control infimum under `(H)`.
* `Papers.arxiv_2201_06158.bound_radialRSubdiff_on_wellInside`: uniform radial-subdifferential
  bound on bounded sets well-inside $\mathrm{Dom}(\Lambda)$ for $\chi \in \{e, u\}$.
* `Papers.arxiv_2201_06158.inf_lowPValues_gt_bot`,
  `Papers.arxiv_2201_06158.sup_highPValues_lt_top`: lower bound on `lowPValues` and upper bound
  on `highPValues`.
* `Papers.arxiv_2201_06158.conditionH_gap_of_conditionG_for_rho`,
  `Papers.arxiv_2201_06158.conditionH_of_conditionG_of_uniform_dist`,
  `Papers.arxiv_2201_06158.conditionH_of_conditionG_of_smallControl_finite`,
  `Papers.arxiv_2201_06158.conditionH_of_conditionG_of_finite`,
  `Papers.arxiv_2201_06158.conditionH_of_conditionG_of_finite_any`,
  `Papers.arxiv_2201_06158.conditionHLiteral_of_conditionG_of_finite`: Condition `(G)` implies the
  `(H)`-gap at fixed $\rho > 0$, implies `(H_B^\delta(\chi))` under uniform small-control
  well-insideness or small-control finiteness ($\chi = u$), and implies `(H_B^\delta(\chi))` for
  finite locally bounded Lagrangians across all $\chi \in \{e, u, \infty\}$.

## Source correspondence

* Section 3.2, Remark 3.2: `mem_radialRSubdiff_of_convexOn_hasDerivAt`,
  `eq_of_mem_radialMuSubdiff_of_hasFDerivAt`.
* Section 3.2, Proposition 3.3: `conditionG_of_superlinear`, `conditionG_ae_of_isSuperlinear`.
* Section 3.4, Proposition 3.11: `aeMeasurable_comp_pair`, `prop_role_phi_c`.
* Section 3.4, Remark 3.13: `inf_lowPValues_ne_bot_of_conditionHWitness`,
  `mem_radialMuSubdiff_of_convexOn_hasFDerivAt`, `eq_of_mem_radialMuSubdiff_of_hasFDerivAt`.
* Section 3.4, Proposition 3.15: `inf_lowPValues_gt_bot`, `sup_highPValues_lt_top`.
* Section 3.4, Lemma 3.17: `bound_radialRSubdiff_on_wellInside`.
* Section 3.4, Proposition 3.18: `conditionH_gap_of_conditionG_for_rho`,
  `conditionH_of_conditionG_of_uniform_dist`, `conditionH_of_conditionG_of_smallControl_finite`,
  `conditionH_of_conditionG_of_finite`, `conditionH_of_conditionG_of_finite_any`,
  `conditionHLiteral_of_conditionG_of_finite`.

## Formalization notes

* Section 3.2, Proposition 3.3: `conditionG_of_superlinear` and
  `conditionG_ae_of_isSuperlinear` add a uniform upper bound on $\|w\| = r_0$, $|y| \le K$ (and
  all-$s$ superlinearity for full `ConditionG`).
* Section 3.4, Proposition 3.15 and Lemma 3.17: `bound_radialRSubdiff_on_wellInside` and
  `inf_lowPValues_gt_bot` require $\chi \in \{e, u\}$, and `sup_highPValues_lt_top` requires
  pointwise star-shapedness on $[t_0, T]$.
* Section 3.4, Proposition 3.18: `conditionH_gap_of_conditionG_for_rho`
  establishes the gap at fixed $\rho > 0$ ($\chi \in \{e, u\}$), while
  `conditionH_of_conditionG_of_uniform_dist`, `conditionH_of_conditionG_of_smallControl_finite`,
  `conditionH_of_conditionG_of_finite`, `conditionH_of_conditionG_of_finite_any`, and
  `conditionHLiteral_of_conditionG_of_finite` provide uniform-in-$\rho$ repairs (covering all
  $\chi \in \{e, u, \infty\}$ in the everywhere-finite locally bounded case).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section RadialDifferentiable

variable {n m : ℕ}

/-- If $r \mapsto \Lambda(s, y, r u)$ is finite and convex on $(0, \infty)$ and differentiable at
$r = 1$ with derivative $q$, then $q \in \partial_r \Lambda(s, y, r u)|_{r=1}$. -/
theorem mem_radialRSubdiff_of_convexOn_hasDerivAt
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} {q : ℝ}
    (hfin : ∀ r : ℝ, 0 < r → Λ s y (r • u) ≠ ⊥ ∧ Λ s y (r • u) ≠ ⊤)
    (hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun r ↦ (Λ s y (r • u)).toReal))
    (hderiv : HasDerivAt (fun r ↦ (Λ s y (r • u)).toReal) q (1 : ℝ)) :
    q ∈ radialRSubdiff Λ s y u := by
  rw [mem_radialRSubdiff_iff]
  have h1_u : Λ s y u ≠ ⊥ ∧ Λ s y u ≠ ⊤ := by simpa [one_smul] using hfin (1 : ℝ) zero_lt_one
  refine ⟨h1_u.1, h1_u.2, fun r hr ↦ ?_⟩
  have hr_fin := hfin r hr
  rw [← EReal.coe_toReal h1_u.2 h1_u.1, ← EReal.coe_toReal hr_fin.2 hr_fin.1,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  rcases lt_trichotomy r 1 with hr1 | rfl | h1r
  · have hslope := hconv.slope_le_of_hasDerivAt (mem_Ioi.mpr hr)
      (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) hr1 hderiv
    rw [slope_def_field, one_smul] at hslope
    linarith [(div_le_iff₀ (sub_pos.mpr hr1)).mp hslope]
  · simp [one_smul]
  · have hslope := hconv.le_slope_of_hasDerivAt (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
      (mem_Ioi.mpr hr) h1r hderiv
    rw [slope_def_field, one_smul] at hslope
    linarith [(le_div_iff₀ (sub_pos.mpr h1r)).mp hslope]

/-- If $\Lambda(s, y, \cdot)$ avoids $-\infty$, is finite and radially convex along
$(0, \infty) u$, and has Fréchet derivative $L$ at $u$, then $(\Lambda(s, y, u)).\mathrm{toReal}
- L(u) \in \partial_\mu(\Lambda(s, y, u / \mu)\mu)|_{\mu=1}$. -/
theorem mem_radialMuSubdiff_of_convexOn_hasFDerivAt
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hnb : ∀ w : EuclideanSpace ℝ (Fin m), Λ s y w ≠ ⊥)
    (hfin : ∀ r : ℝ, 0 < r → Λ s y (r • u) < ⊤)
    (hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun r ↦ (Λ s y (r • u)).toReal))
    (hfderiv : HasFDerivAt (fun w ↦ (Λ s y w).toReal) L u) :
    (Λ s y u).toReal - L u ∈ radialMuSubdiff Λ s y u := by
  rw [mem_radialMuSubdiff_iff_mem_radialRSubdiff hnb, sub_sub_cancel]
  have hsmul : HasDerivAt (fun r : ℝ ↦ r • u) u (1 : ℝ) := by
    simpa [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const u
  exact mem_radialRSubdiff_of_convexOn_hasDerivAt (fun r hr ↦ ⟨hnb (r • u), (hfin r hr).ne⟩) hconv
    (HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hfderiv hsmul (one_smul ℝ u).symm)

/-- If $\Lambda(s, y, \cdot)$ avoids $-\infty$, is finite near $r = 1$ along the ray $r u$, and
has Fréchet derivative $L$ at $u$, then every
$p \in \partial_\mu(\Lambda(s, y, u/\mu)\mu)|_{\mu=1}$ equals
$(\Lambda(s, y, u)).\mathrm{toReal} - L(u)$. -/
theorem eq_of_mem_radialMuSubdiff_of_hasFDerivAt
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {p : ℝ}
    (hnb : ∀ w : EuclideanSpace ℝ (Fin m), Λ s y w ≠ ⊥)
    (hfin : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), Λ s y (r • u) < ⊤)
    (hfderiv : HasFDerivAt (fun w ↦ (Λ s y w).toReal) L u)
    (hp : p ∈ radialMuSubdiff Λ s y u) :
    p = (Λ s y u).toReal - L u := by
  set q : ℝ := (Λ s y u).toReal - p
  have hq : q ∈ radialRSubdiff Λ s y u :=
    (mem_radialMuSubdiff_iff_mem_radialRSubdiff hnb).mp hp
  rw [mem_radialRSubdiff_iff] at hq
  let φ : ℝ → ℝ := fun r ↦ (Λ s y (r • u)).toReal - ((Λ s y u).toReal + (r - 1) * q)
  have hsmul : HasDerivAt (fun r : ℝ ↦ r • u) u (1 : ℝ) := by
    simpa [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const u
  have hderiv_lin : HasDerivAt (fun r : ℝ ↦ (Λ s y u).toReal + (r - 1) * q) q (1 : ℝ) := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).mul_const q).const_add
      (Λ s y u).toReal
  have hderiv_φ : HasDerivAt φ (L u - q) (1 : ℝ) :=
    (HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hfderiv hsmul (one_smul ℝ u).symm).sub hderiv_lin
  have hmin : IsLocalMin φ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1), hfin] with r hr hr_fin
    dsimp only [φ]
    simp only [one_smul, sub_self, zero_mul, add_zero]
    have hsub := hq.2.2 r hr
    have hu_val : ((Λ s y u).toReal : EReal) = Λ s y u := EReal.coe_toReal hq.2.1 hq.1
    have hr_val : ((Λ s y (r • u)).toReal : EReal) = Λ s y (r • u) :=
      EReal.coe_toReal hr_fin.ne (hnb (r • u))
    rw [← hu_val, ← hr_val, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    linarith
  linarith [hmin.hasDerivAt_eq_zero hderiv_φ]

end RadialDifferentiable

section SuperlinearityToG

variable {n m : ℕ}

private theorem radialMuSubdiff_le_of_superlinear_pointwise
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {Θ : ℝ → ℝ} {s : ℝ} {y : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    {r₀ C_K M p : ℝ} (hnb : ∀ w, Λ s y w ≠ ⊥) (hr₀ : 0 < r₀) (h2r₀ : 2 * r₀ ≤ ‖u‖)
    (hsuper_u : (Θ ‖u‖ : EReal) ≤ Λ s y u)
    (hθ_ratio : (max (C_K - min M 0) 1) / r₀ ≤ Θ ‖u‖ / ‖u‖)
    (hCK : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = r₀ → Λ s y w < ⊤ ∧ (Λ s y w).toReal ≤ C_K)
    (hfin : Λ s y u < ⊤) (hp : p ∈ radialMuSubdiff Λ s y u) : p ≤ M := by
  have hu_pos : 0 < ‖u‖ := by linarith
  set q : ℝ := (Λ s y u).toReal - p
  have hq : q ∈ radialRSubdiff Λ s y u :=
    (mem_radialMuSubdiff_iff_mem_radialRSubdiff hnb).mp hp
  rw [mem_radialRSubdiff_iff] at hq
  set w : EuclideanSpace ℝ (Fin m) := (r₀ / ‖u‖) • u
  have hw_norm : ‖w‖ = r₀ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₀.le hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']
  have hw_bound := hCK w hw_norm
  have hsub := hq.2.2 (r₀ / ‖u‖) (div_pos hr₀ hu_pos)
  have hu_val : ((Λ s y u).toReal : EReal) = Λ s y u := EReal.coe_toReal hfin.ne (hnb u)
  have hw_val : ((Λ s y w).toReal : EReal) = Λ s y w := EReal.coe_toReal hw_bound.1.ne (hnb w)
  rw [← hu_val, ← hw_val, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
  have hTheta_u : Θ ‖u‖ ≤ (Λ s y u).toReal := by
    rwa [← hu_val, EReal.coe_le_coe_iff] at hsuper_u
  have h_pos_factor : 0 < 1 - r₀ / ‖u‖ := by
    linarith [(div_le_iff₀ hu_pos).mpr (by linarith : r₀ ≤ 1 / 2 * ‖u‖)]
  have h_le_one : 1 - r₀ / ‖u‖ ≤ 1 := by linarith [div_nonneg hr₀.le hu_pos.le]
  have h_ineq : p * (1 - r₀ / ‖u‖) ≤ (Λ s y w).toReal - r₀ * ((Λ s y u).toReal / ‖u‖) := by
    have heq : (Λ s y u).toReal + (r₀ / ‖u‖ - 1) * q =
        r₀ * ((Λ s y u).toReal / ‖u‖) + p * (1 - r₀ / ‖u‖) := by
      dsimp only [q]; field_simp [hu_pos.ne']; ring
    linarith
  have h_bound_rhs : (Λ s y w).toReal - r₀ * ((Λ s y u).toReal / ‖u‖) ≤ min M 0 := by
    have h2 : max (C_K - min M 0) 1 ≤ r₀ * (Θ ‖u‖ / ‖u‖) := by
      have := mul_le_mul_of_nonneg_left hθ_ratio hr₀.le
      rwa [mul_div_cancel₀ _ hr₀.ne'] at this
    have h4 : r₀ * (Θ ‖u‖ / ‖u‖) ≤ r₀ * ((Λ s y u).toReal / ‖u‖) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTheta_u hu_pos.le) hr₀.le
    linarith [hw_bound.2, le_max_left (C_K - min M 0) 1]
  have hp_nonpos : p ≤ 0 :=
    nonpos_of_mul_nonpos_left (h_ineq.trans (h_bound_rhs.trans (min_le_right M 0))) h_pos_factor
  calc p = p * 1 := (mul_one p).symm
    _ ≤ p * (1 - r₀ / ‖u‖) := mul_le_mul_of_nonpos_left h_le_one hp_nonpos
    _ ≤ min M 0 := h_ineq.trans h_bound_rhs
    _ ≤ M := min_le_left M 0

/-- If $\Lambda$ avoids $-\infty$, satisfies the superlinear lower bound
$\Lambda(s, y, u) \ge \Theta(\|u\|)$ for all $s \in [t_0, T]$, and is uniformly bounded above on
every sphere $\|w\| = r_0$ ($r_0 > 0$) over bounded state balls $\|y\| \le K$, then $\Lambda$
satisfies Condition `(G)`. -/
theorem conditionG_of_superlinear {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Θ : ℝ → ℝ}
    (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hsuper_all : ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        u ∈ U → (Θ ‖u‖ : EReal) ≤ Λ s y u)
    (htend : Tendsto (fun r ↦ Θ r / r) atTop atTop) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ K : ℝ, 0 ≤ K → ∃ C_K : ℝ, ∀ s ∈ Icc t₀ T,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
      ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = r₀ → Λ s y w < ⊤ ∧ (Λ s y w).toReal ≤ C_K) :
    ConditionG t₀ T Λ U := by
  rw [conditionG_iff]
  intro K hK M
  obtain ⟨C_K, hCK⟩ := hbound K hK
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (tendsto_atTop.mp htend ((max (C_K - min M 0) 1) / r₀))
  refine ⟨max (2 * r₀) R₁, by positivity, fun s hs y hy u hu huR hfin p hp ↦ ?_⟩
  exact radialMuSubdiff_le_of_superlinear_pointwise (hnb s y) hr₀
    ((le_max_left _ _).trans huR) (hsuper_all s hs y u hu)
    (hR₁ ‖u‖ ((le_max_right _ _).trans huR)) (hCK s hs y hy) hfin hp

/-- Almost-everywhere superlinearity (`IsSuperlinear`) combined with uniform boundedness on a
sphere $\|w\| = r_0$ yields the Condition `(G)` radial-subgradient bound for a.e.
$s \in [t_0, T]$. -/
theorem conditionG_ae_of_isSuperlinear {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Θ : ℝ → ℝ}
    (hnb : ∀ s y w, Λ s y w ≠ ⊥) (hsuper : IsSuperlinear t₀ T Λ U Θ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ K : ℝ, 0 ≤ K → ∃ C_K : ℝ, ∀ s ∈ Icc t₀ T,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
      ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = r₀ → Λ s y w < ⊤ ∧ (Λ s y w).toReal ≤ C_K) :
    ∀ K : ℝ, 0 ≤ K → ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ᵐ s ∂volume.restrict (Icc t₀ T),
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
        ∀ u ∈ U, R ≤ ‖u‖ → Λ s y u < ⊤ → ∀ p ∈ radialMuSubdiff Λ s y u, p ≤ M := by
  rw [isSuperlinear_iff] at hsuper
  intro K hK M
  obtain ⟨C_K, hCK⟩ := hbound K hK
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (tendsto_atTop.mp hsuper.2 ((max (C_K - min M 0) 1) / r₀))
  refine ⟨max (2 * r₀) R₁, by positivity, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hsuper_ae := (ae_restrict_iff' measurableSet_Icc).mp hsuper.1
  filter_upwards [hsuper_ae] with s hs_super hs y hy u hu huR hfin p hp
  exact radialMuSubdiff_le_of_superlinear_pointwise (hnb s y) hr₀
    ((le_max_left _ _).trans huR) (hs_super hs y u hu)
    (hR₁ ‖u‖ ((le_max_right _ _).trans huR)) (hCK s hs y hy) hfin hp

end SuperlinearityToG

section IntegralEstimates

variable {n m : ℕ}

/-- For a Lebesgue--Borel measurable Lagrangian $\Lambda$, continuous trajectory $y$, and
a.e.-measurable control $u$ on $[t, T]$, the composite $s \mapsto \Lambda(s, y(s), u(s))$ is
a.e.-measurable with respect to `volume.restrict (Icc t T)`. -/
theorem aeMeasurable_comp_pair {t T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    (hmeas : LebesgueBorelMeasurable Λ)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Icc t T)) (hu : AEMeasurable u (volume.restrict (Icc t T))) :
    AEMeasurable (fun s ↦ Λ s (y s) (u s)) (volume.restrict (Icc t T)) := by
  obtain ⟨g, N, hg, _, hN0, heq⟩ :=
    lebesgueBorel_ae_eq_borel ((lebesgueBorelMeasurable_iff Λ).mp hmeas)
  have hcomp : AEMeasurable (fun s ↦ g (s, y s, u s)) (volume.restrict (Icc t T)) :=
    hg.comp_aemeasurable (aemeasurable_id.prodMk ((hy.aemeasurable measurableSet_Icc).prodMk hu))
  refine hcomp.congr ?_
  have hN_res : (volume.restrict (Icc t T)) N = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ N).trans (by simp [hN0])) bot_le
  have hae : ∀ᵐ s ∂volume.restrict (Icc t T), s ∉ N := ae_iff.mpr (by simpa using hN_res)
  filter_upwards [hae] with s hs
  exact (heq s hs (y s, u s)).symm

/-- Under linear growth from below and nonnegativity/integrability of $(\kappa, A, \gamma)$, every
admissible pair $(y, u)$ on $[t, T]$ ($t \in [t_0, T)$) with running cost at most $B$ has
a.e.-finite integrable Lagrangian and control norm, satisfies
$\int_t^T \|u(s)\|\,ds \le (T - t)\,c_t(B)$, attains $\|u(s)\| < c$ on a positive-measure subset
whenever $c > c_t(B)$, and satisfies
$\int_t^T (\kappa (\Lambda(s, y(s), u(s))).\mathrm{toReal} + A \|u(s)\| + \gamma(s))\,ds
\le \Phi(B)$. -/
theorem prop_role_phi_c {t₀ T t : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {α d κ A : ℝ} {γ : ℝ → ℝ} {B : ℝ}
    (ht₀t : t₀ ≤ t) (htT : t < T)
    (hnb : ∀ s y w, Λ s y w ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hγ : IntegrableOn γ (Icc t₀ T) volume)
    {x : EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm : IsBolzaAdmissible t T Λ b U S g x y u)
    (hintB : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T ≤ (B : EReal)) :
    (∀ᵐ s ∂volume.restrict (Icc t T), Λ s (y s) (u s) < ⊤) ∧
      IntegrableOn (fun s ↦ (Λ s (y s) (u s)).toReal) (Icc t T) volume ∧
      IntegrableOn (fun s ↦ ‖u s‖) (Icc t T) volume ∧
      (∫ s in Icc t T, ‖u s‖ ∂volume) ≤ (T - t) * cParam t T α d B ∧
      (∀ c : ℝ, cParam t T α d B < c → 0 < volume {s ∈ Icc t T | ‖u s‖ < c}) ∧
      (∫ s in Icc t T, (κ * (Λ s (y s) (u s)).toReal + A * ‖u s‖ + γ s) ∂volume) ≤
        phiParam t₀ T κ A α d γ B := by
  rcases (hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg with ⟨hα, hd, hlg_ae0⟩
  rcases (isBolzaAdmissible_iff t T Λ b U S g x y u).mp hadm with
    ⟨hy_w11, hu_meas, _, _, hu_U, _, _⟩
  have hsubI : Icc t T ⊆ Icc t₀ T := Icc_subset_Icc_left ht₀t
  have hlg_ae : ∀ᵐ s ∂volume.restrict (Icc t T),
      ((α * ‖u s‖ - d : ℝ) : EReal) ≤ Λ s (y s) (u s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI hlg_ae0, hu_U] with s hs hu
    exact hs (y s) (u s) hu
  have hneg_lt : ∫⁻ s in Icc t T, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ := by
    have hle : ∫⁻ s in Icc t T, (-Λ s (y s) (u s)).toENNReal ∂volume ≤
        ∫⁻ _ in Icc t T, ENNReal.ofReal d ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hlg_ae] with s hs
      have hbd : ((-d : ℝ) : EReal) ≤ Λ s (y s) (u s) :=
        (EReal.coe_le_coe_iff.mpr (by linarith [mul_nonneg hα.le (norm_nonneg (u s))])).trans hs
      have hneg : -Λ s (y s) (u s) ≤ (d : EReal) := by
        simpa [EReal.neg_le_neg_iff] using EReal.neg_le_neg_iff.mpr hbd
      simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hbot_ae : ∀ᵐ s ∂volume.restrict (Icc t T), Λ s (y s) (u s) ≠ ⊥ :=
    Filter.Eventually.of_forall fun s ↦ hnb s (y s) (u s)
  have hfin_int : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T < ⊤ :=
    lt_of_le_of_lt hintB (EReal.coe_lt_top B)
  obtain ⟨hae_top, hintL, heqL⟩ := erealSetIntegral_lt_top_implies_integrableOn
    (aeMeasurable_comp_pair hmeas hy_w11.continuousOn hu_meas) hbot_ae hneg_lt hfin_int
  have hreal_B : (∫ s in Icc t T, (Λ s (y s) (u s)).toReal ∂volume) ≤ B := by
    rw [← heqL]
    have h_coe := EReal.coe_toReal hfin_int.ne (erealSetIntegral_ne_bot hneg_lt)
    exact EReal.coe_le_coe_iff.mp (h_coe ▸ hintB)
  have hlg_real : ∀ᵐ s ∂volume.restrict (Icc t T),
      α * ‖u s‖ - d ≤ (Λ s (y s) (u s)).toReal := by
    filter_upwards [hlg_ae, hbot_ae, hae_top] with s hs hsb hst
    rwa [← EReal.coe_toReal hst.ne hsb, EReal.coe_le_coe_iff] at hs
  have hint_norm : IntegrableOn (fun s ↦ ‖u s‖) (Icc t T) volume := by
    have hdom : Integrable (fun s ↦ ((Λ s (y s) (u s)).toReal + d) / α)
        (volume.restrict (Icc t T)) := (hintL.integrable.add (integrable_const d)).div_const α
    refine hdom.mono' hu_meas.norm.aestronglyMeasurable ?_
    filter_upwards [hlg_real] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _), le_div_iff₀ hα]
    linarith
  have heq_c : (T - t) * cParam t T α d B = (B + d * (T - t)) / α := by
    simp only [cParam_apply]; field_simp [hα.ne', (sub_pos.mpr htT).ne']
  have h_u_int : (∫ s in Icc t T, ‖u s‖ ∂volume) ≤ (T - t) * cParam t T α d B := by
    have hmono : ∫ s in Icc t T, (α * ‖u s‖ - d) ∂volume ≤
        ∫ s in Icc t T, (Λ s (y s) (u s)).toReal ∂volume :=
      integral_mono_ae ((hint_norm.integrable.const_mul α).sub (integrable_const d)) hintL
        hlg_real
    rw [integral_sub (hint_norm.integrable.const_mul α) (integrable_const d), integral_const_mul,
      setIntegral_const, Real.volume_real_Icc_of_le htT.le, smul_eq_mul,
      mul_comm (T - t) d] at hmono
    exact heq_c ▸ (le_div_iff₀' hα).mpr (by linarith)
  have h_nonneg_set : ∀ c : ℝ, cParam t T α d B < c → 0 < volume {s ∈ Icc t T | ‖u s‖ < c} := by
    intro c hc
    by_contra! hzero
    have hvol0 : volume {s ∈ Icc t T | ‖u s‖ < c} = 0 := le_antisymm hzero bot_le
    have hae_ge : ∀ᵐ s ∂volume.restrict (Icc t T), c ≤ ‖u s‖ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hcompl : ∀ᵐ s ∂volume, s ∉ {s ∈ Icc t T | ‖u s‖ < c} := by
        rw [ae_iff]; convert hvol0 using 2; ext s; simp [and_assoc]
      filter_upwards [hcompl] with s hs hmem
      exact not_lt.mp fun hlt ↦ hs ⟨hmem, hlt⟩
    have hconst_le : ∫ _ in Icc t T, c ∂volume ≤ ∫ s in Icc t T, ‖u s‖ ∂volume :=
      integral_mono_ae (integrable_const c) hint_norm hae_ge
    rw [setIntegral_const, Real.volume_real_Icc_of_le htT.le, smul_eq_mul] at hconst_le
    linarith [mul_lt_mul_of_pos_left hc (sub_pos.mpr htT)]
  have h_phi : (∫ s in Icc t T, (κ * (Λ s (y s) (u s)).toReal + A * ‖u s‖ + γ s) ∂volume) ≤
      phiParam t₀ T κ A α d γ B := by
    have hγ_sub : IntegrableOn γ (Icc t T) volume := hγ.mono_set hsubI
    have hf1 : Integrable (fun s ↦ κ * (Λ s (y s) (u s)).toReal) (volume.restrict (Icc t T)) :=
      hintL.integrable.const_mul κ
    have hf2 : Integrable (fun s ↦ A * ‖u s‖) (volume.restrict (Icc t T)) :=
      hint_norm.integrable.const_mul A
    have hf12 : Integrable (fun s ↦ κ * (Λ s (y s) (u s)).toReal + A * ‖u s‖)
        (volume.restrict (Icc t T)) := hf1.add hf2
    rw [integral_add hf12 hγ_sub.integrable, integral_add hf1 hf2,
      integral_const_mul, integral_const_mul]
    have h1 : κ * (∫ s in Icc t T, (Λ s (y s) (u s)).toReal ∂volume) ≤ κ * B :=
      mul_le_mul_of_nonneg_left hreal_B hκ
    have hBd : B + d * (T - t) ≤ B + d * (T - t₀) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left ht₀t T) hd)
    have h2 : A * (∫ s in Icc t T, ‖u s‖ ∂volume) ≤ (A / α) * (B + d * (T - t₀)) := by
      calc A * (∫ s in Icc t T, ‖u s‖ ∂volume)
          ≤ A * ((B + d * (T - t)) / α) := heq_c ▸ mul_le_mul_of_nonneg_left h_u_int hA
        _ = (A / α) * (B + d * (T - t)) := by ring
        _ ≤ (A / α) * (B + d * (T - t₀)) :=
            mul_le_mul_of_nonneg_left hBd (div_nonneg hA hα.le)
    have h3 : ∫ s in Icc t T, γ s ∂volume ≤ ∫ s in Icc t₀ T, |γ s| ∂volume :=
      (integral_mono hγ_sub.integrable hγ_sub.abs fun _ ↦ le_abs_self _).trans
        (setIntegral_mono_set hγ.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hsubI.eventuallySubset)
    rw [phiParam_def]; linarith
  exact ⟨hae_top, hintL, hint_norm, h_u_int, h_nonneg_set, h_phi⟩

end IntegralEstimates

section BoundsAndGImpliesH

variable {n m : ℕ}

/-- Under `ConditionHWitness`, for every $K \ge 0$ there exist $\overline{\nu} > 0$ and
$c > c_\delta(B)$ such that for all $\rho > 0$, the large-control supremum is strictly below
$+\infty$ and the small-control infimum is strictly above $-\infty$. -/
theorem inf_lowPValues_ne_bot_of_conditionHWitness {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))} {α d B δ : ℝ} {χ : DistKind}
    {κ A : ℝ} {γ : ℝ → ℝ} {ε_star : ℝ}
    (hH : ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star) {K : ℝ} (hK : 0 ≤ K) :
    ∃ νbar > 0, ∃ c > cParam δ T α d B, ∀ ρ > 0,
      sSup (highPValues t₀ T Λ U K νbar) < ⊤ ∧
        ⊥ < sInf (lowPValues t₀ T Λ U χ K c ρ) ∧
        sInf (lowPValues t₀ T Λ U χ K c ρ) ≠ ⊥ := by
  rw [conditionHWitness_iff] at hH
  obtain ⟨νbar, hνbar, c, hc, hgap⟩ := hH.2 K hK
  refine ⟨νbar, hνbar, c, hc, fun ρ hρ ↦ ?_⟩
  have hlt := hgap ρ hρ
  have hbot : ⊥ < sInf (lowPValues t₀ T Λ U χ K c ρ) := lt_of_le_of_lt bot_le hlt
  refine ⟨lt_top_iff_ne_top.mpr fun heq ↦ ?_, hbot, hbot.ne'⟩
  rw [heq, EReal.top_add_coe] at hlt
  exact not_top_lt hlt

/-- For $\chi \in \{\mathrm{euclid}, \mathrm{control}\}$, if $\Lambda$ avoids $-\infty$ and is
bounded on bounded subsets well-inside $\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_\chi$, then
every radial subgradient $q \in \partial_r \Lambda(s, y, r u)|_{r=1}$ is uniformly bounded on
bounded subsets of $\mathrm{Dom}(\Lambda)$ well-inside $\mathrm{Dom}(\Lambda)$. -/
theorem bound_radialRSubdiff_on_wellInside {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {χ : DistKind} (hχ : χ = .euclid ∨ χ = .control)
    (hnb : ∀ s y w, Λ s y w ≠ ⊥) (hbnd : IsBoundedOnWellInside t₀ T Λ χ)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → Λ s y u < ⊤ →
        ENNReal.ofReal ρ ≤ distChi Λ t₀ T χ (s, y, u) →
        ∀ q ∈ radialRSubdiff Λ s y u, |q| ≤ M := by
  rw [isBoundedOnWellInside_iff] at hbnd
  by_cases hC0 : C = 0
  · refine ⟨0, le_rfl, fun s _ y u hyu _ _ q hq ↦ ?_⟩
    have hu0 : u = 0 :=
      norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg y]) (norm_nonneg u))
    subst hu0
    rw [mem_radialRSubdiff_iff] at hq
    have h2 := hq.2.2 2 (by norm_num)
    have hh := hq.2.2 (1 / 2) (by norm_num)
    simp only [smul_zero] at h2 hh
    have hv : ((Λ s y 0).toReal : EReal) = Λ s y 0 := EReal.coe_toReal hq.2.1 hq.1
    rw [← hv, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2 hh
    simp [show q = 0 by linarith]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    set t : ℝ := min (1 / 2) (ρ / (2 * C))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hρ (by positivity))
    obtain ⟨M₁, hM₁, hM₁_spec⟩ := hbnd (2 * C) (ρ / 2) (by linarith) (by linarith)
    refine ⟨2 * M₁ / t, div_nonneg (mul_nonneg (by norm_num) hM₁) ht_pos.le,
      fun s hs y u hyu hfin hdist q hq ↦ ?_⟩
    have huC : ‖u‖ ≤ C := by linarith [norm_nonneg y]
    have htu_norm : ‖t • u‖ ≤ ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖u‖ ≤ (ρ / (2 * C)) * C :=
            mul_le_mul (min_le_right _ _) huC (norm_nonneg u) (by positivity)
        _ = ρ / 2 := by field_simp [hCpos.ne']
    have h_plus := distChi_half_of_perturbation (v := t • u) hχ hs hρ htu_norm hdist
    have h_minus := distChi_half_of_perturbation (v := (-t) • u) hχ hs hρ
      (by simpa [neg_smul, norm_neg] using htu_norm) hdist
    have h_plus_fin : Λ s y (u + t • u) < ⊤ :=
      ((mem_domLambda_iff t₀ T Λ (s, y, u + t • u)).mp h_plus.2).2
    have h_minus_fin : Λ s y (u + (-t) • u) < ⊤ :=
      ((mem_domLambda_iff t₀ T Λ (s, y, u + (-t) • u)).mp h_minus.2).2
    have h_bd0 : |(Λ s y u).toReal| ≤ M₁ :=
      hM₁_spec s hs y u (by linarith) hfin ((ENNReal.ofReal_le_ofReal (by linarith)).trans hdist)
    have ht_mul_half : t * ‖u‖ ≤ (1 / 2) * C :=
      mul_le_mul (min_le_left _ _) huC (norm_nonneg u) (by norm_num)
    have hyu_plus : ‖y‖ + ‖u + t • u‖ ≤ 2 * C := by
      have h1 := (norm_add_le u (t • u)).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le])
      linarith
    have hyu_minus : ‖y‖ + ‖u + (-t) • u‖ ≤ 2 * C := by
      have h1 := (norm_add_le u ((-t) • u)).trans_eq
        (by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos])
      linarith
    have h_bd_plus := hM₁_spec s hs y (u + t • u) hyu_plus h_plus_fin h_plus.1
    have h_bd_minus := hM₁_spec s hs y (u + (-t) • u) hyu_minus h_minus_fin h_minus.1
    rw [mem_radialRSubdiff_iff] at hq
    have hq_plus := hq.2.2 (1 + t) (by linarith)
    have hq_minus := hq.2.2 (1 - t) (by linarith [min_le_left (1 / 2) (ρ / (2 * C))])
    rw [show (1 + t) • u = u + t • u by rw [add_smul, one_smul]] at hq_plus
    rw [show (1 - t) • u = u + (-t) • u by rw [sub_eq_add_neg, add_smul, one_smul]] at hq_minus
    have hu_val := EReal.coe_toReal hq.2.1 hq.1
    have hp_val := EReal.coe_toReal h_plus_fin.ne (hnb _ _ _)
    have hm_val := EReal.coe_toReal h_minus_fin.ne (hnb _ _ _)
    rw [← hu_val, ← hp_val, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq_plus
    rw [← hu_val, ← hm_val, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq_minus
    have h_ub : q ≤ 2 * M₁ / t :=
      (le_div_iff₀ ht_pos).mpr (by linarith [(abs_le.mp h_bd0).1, (abs_le.mp h_bd_plus).2])
    have h_lb : -(2 * M₁ / t) ≤ q := by
      have hdiv : -q ≤ 2 * M₁ / t :=
        (le_div_iff₀ ht_pos).mpr (by linarith [(abs_le.mp h_bd0).1, (abs_le.mp h_bd_minus).2])
      linarith
    exact abs_le.mpr ⟨h_lb, h_ub⟩

/-- For $\chi \in \{\mathrm{euclid}, \mathrm{control}\}$, if $\Lambda$ avoids $-\infty$ and is
bounded on bounded subsets well-inside $\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_\chi$, then
`lowPValues` is bounded below by a finite real constant, so its infimum is strictly above
$-\infty$. -/
theorem inf_lowPValues_gt_bot {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))} {χ : DistKind}
    (hχ : χ = .euclid ∨ χ = .control) (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hbnd : IsBoundedOnWellInside t₀ T Λ χ) {K c ρ : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ L : ℝ, (L : EReal) ≤ sInf (lowPValues t₀ T Λ U χ K c ρ) ∧
      ⊥ < sInf (lowPValues t₀ T Λ U χ K c ρ) := by
  obtain ⟨M₁, _, hM₁⟩ := (isBoundedOnWellInside_iff t₀ T Λ χ).mp hbnd (K + c) ρ (by linarith) hρ
  obtain ⟨M₂, _, hM₂⟩ :=
    bound_radialRSubdiff_on_wellInside hχ hnb hbnd (C := K + c) (by linarith) hρ
  have hle : ((-(M₁ + M₂) : ℝ) : EReal) ≤ sInf (lowPValues t₀ T Λ U χ K c ρ) := by
    refine le_sInf fun q hq ↦ ?_
    rcases (mem_lowPValues_iff t₀ T Λ U χ K c ρ q).mp hq with
      ⟨s, hs, y, hy, u, _, huc, hfin, hdist, p, hp, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hyu : ‖y‖ + ‖u‖ ≤ K + c := add_le_add (by simpa [Metric.mem_closedBall] using hy) huc.le
    have hq_sub := (mem_radialMuSubdiff_iff_mem_radialRSubdiff (hnb s y)).mp hp
    linarith [(abs_le.mp (hM₁ s hs y u hyu hfin hdist)).1,
      (abs_le.mp (hM₂ s hs y u hyu hfin hdist _ hq_sub)).2]
  exact ⟨-(M₁ + M₂), hle, lt_of_lt_of_le (EReal.bot_lt_coe _) hle⟩

/-- Under pointwise strict star-shapedness of $\mathrm{Dom}(\Lambda)$ on $[t_0, T]$ and uniform
upper boundedness on $([t_0, T] \times \overline{B}_K^n \times \overline{B}_\nu^m) \cap
\mathrm{Dom}(\Lambda)$, the set `highPValues` is bounded above by the same real constant $C_1$,
so its supremum is strictly below $+\infty$. -/
theorem sup_highPValues_lt_top {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))} {K ν : ℝ}
    (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hstar_all : ∀ s ∈ Icc t₀ T, ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      Λ s y u < ⊤ → ∀ r : ℝ, 0 < r → r ≤ 1 → Λ s y (r • u) < ⊤)
    (hbnd_ball : ∃ C₁ : ℝ, ∀ s ∈ Icc t₀ T,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) ν,
        Λ s y w < ⊤ → (Λ s y w).toReal ≤ C₁)
    (hν : 0 < ν) :
    ∃ M : ℝ, sSup (highPValues t₀ T Λ U K ν) ≤ (M : EReal) ∧
      sSup (highPValues t₀ T Λ U K ν) < ⊤ := by
  obtain ⟨C₁, hC₁⟩ := hbnd_ball
  have hle : sSup (highPValues t₀ T Λ U K ν) ≤ (C₁ : EReal) := by
    refine sSup_le fun q' hq' ↦ ?_
    rcases (mem_highPValues_iff t₀ T Λ U K ν q').mp hq' with
      ⟨s, hs, y, hy, u, _, huν, hfin, p, hp, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hν huν
    set L₀ : ℝ := (Λ s y u).toReal
    set t : ℝ := min (ν / ‖u‖) ((p - C₁) / (2 * (|p - L₀| + 1)))
    have ht_pos : 0 < t := lt_min (div_pos hν hu_pos) (div_pos (sub_pos.mpr hlt) (by positivity))
    have ht_le_nu : t ≤ ν / ‖u‖ := min_le_left _ _
    have ht_le_one : t ≤ 1 := ht_le_nu.trans ((div_le_one hu_pos).mpr huν)
    have ht_le_eps : t ≤ (p - C₁) / (2 * (|p - L₀| + 1)) := min_le_right _ _
    set w : EuclideanSpace ℝ (Fin m) := t • u
    have hw_norm : ‖w‖ ≤ ν := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_right ht_le_nu (norm_nonneg u)).trans_eq
        (div_mul_cancel₀ _ hu_pos.ne')
    have hw_fin : Λ s y w < ⊤ := hstar_all s hs y u hfin t ht_pos ht_le_one
    have hCw : (Λ s y w).toReal ≤ C₁ :=
      hC₁ s hs y hy w (by simpa [Metric.mem_closedBall] using hw_norm) hw_fin
    have hp_sub := ((mem_radialMuSubdiff_iff ..).mp hp).2.2 t⁻¹ (inv_pos.mpr ht_pos)
    have hu_val : (L₀ : EReal) = Λ s y u := EReal.coe_toReal hfin.ne (hnb s y u)
    have hw_val : ((Λ s y (t • u)).toReal : EReal) = Λ s y (t • u) :=
      EReal.coe_toReal hw_fin.ne (hnb s y (t • u))
    rw [inv_inv, ← hu_val, ← hw_val, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hp_sub
    have hmul : t * (L₀ + (t⁻¹ - 1) * p) ≤ t * ((Λ s y w).toReal * t⁻¹) :=
      mul_le_mul_of_nonneg_left hp_sub ht_pos.le
    have hlhs : t * (L₀ + (t⁻¹ - 1) * p) = p - t * (p - L₀) := by
      field_simp [ht_pos.ne']; ring
    have hrhs : t * ((Λ s y w).toReal * t⁻¹) = (Λ s y w).toReal := by
      field_simp [ht_pos.ne']
    rw [hlhs, hrhs] at hmul
    have h_diff_lt : t * (p - L₀) < (p - C₁) / 2 := by
      have h1 : t * (p - L₀) ≤ t * |p - L₀| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
      have h2 : t * |p - L₀| ≤ (p - C₁) / (2 * (|p - L₀| + 1)) * |p - L₀| :=
        mul_le_mul_of_nonneg_right ht_le_eps (abs_nonneg _)
      have h3 : (p - C₁) / (2 * (|p - L₀| + 1)) * |p - L₀| =
          ((p - C₁) / 2) * (|p - L₀| / (|p - L₀| + 1)) := by field_simp
      have h4 : |p - L₀| / (|p - L₀| + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h5 : ((p - C₁) / 2) * (|p - L₀| / (|p - L₀| + 1)) < (p - C₁) / 2 :=
        mul_lt_of_lt_one_right (by linarith) h4
      linarith
    linarith
  exact ⟨C₁, hle, lt_of_le_of_lt hle (EReal.coe_lt_top _)⟩

/-- Fixed-radius gap helper: for $\chi \in \{\mathrm{euclid}, \mathrm{control}\}$, $K \ge 0$,
$c > 0$, and fixed $\rho > 0$, Condition `(G)` together with `IsBoundedOnWellInside` yields a
threshold $\overline{\nu} > 0$ depending on $\rho$ satisfying the `(H)`-gap inequality at radius
$\rho$. -/
theorem conditionH_gap_of_conditionG_for_rho {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))} {χ : DistKind}
    (hχ : χ = .euclid ∨ χ = .control) (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hbnd : IsBoundedOnWellInside t₀ T Λ χ) (hG : ConditionG t₀ T Λ U)
    {κ A α d B : ℝ} {γ : ℝ → ℝ} {K c ρ : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ νbar > 0,
      sSup (highPValues t₀ T Λ U K νbar) + (phiParam t₀ T κ A α d γ B : EReal) <
        sInf (lowPValues t₀ T Λ U χ K c ρ) := by
  obtain ⟨L, hL_le, _⟩ := inf_lowPValues_gt_bot hχ hnb hbnd hK hc hρ
  obtain ⟨νbar, hνbar, hG_spec⟩ :=
    (conditionG_iff t₀ T Λ U).mp hG K hK (L - phiParam t₀ T κ A α d γ B - 1)
  refine ⟨νbar, hνbar, ?_⟩
  have hsup : sSup (highPValues t₀ T Λ U K νbar) ≤
      ((L - phiParam t₀ T κ A α d γ B - 1 : ℝ) : EReal) := by
    refine sSup_le fun q hq ↦ ?_
    rcases (mem_highPValues_iff t₀ T Λ U K νbar q).mp hq with
      ⟨s, hs, y, hy, u, hu, huν, hfin, p, hp, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hG_spec s hs y hy u hu huν hfin p hp)
  have hlt : ((L - phiParam t₀ T κ A α d γ B - 1 : ℝ) : EReal) +
      (phiParam t₀ T κ A α d γ B : EReal) < (L : EReal) := by
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  exact lt_of_le_of_lt (add_le_add hsup le_rfl) (lt_of_lt_of_le hlt hL_le)

/-- Extended-valued `(G) \implies (H_B^\delta(\chi))` for $\chi \in \{\mathrm{euclid},
\mathrm{control}\}$: if $\Lambda$ avoids $-\infty$, satisfies `ConditionSWitness`,
`IsBoundedOnWellInside`, and `ConditionG`, and for each $K \ge 0$ there exist $c > c_\delta(B)$
and $\rho_0 > 0$ such that every $(s, y, u) \in \mathrm{Dom}(\Lambda)$ with $|y| \le K$,
$u \in \mathcal{U}$, and $|u| < c$ lies at $\mathrm{dist}_\chi$-distance at least $\rho_0$ from
$\mathrm{Dom}(\Lambda)^c$, then `ConditionHWitness` holds. -/
theorem conditionH_of_conditionG_of_uniform_dist {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {κ A : ℝ} {γ : ℝ → ℝ} {ε_star α d B δ : ℝ} {χ : DistKind}
    (hχ : χ = .euclid ∨ χ = .control) (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hbnd : IsBoundedOnWellInside t₀ T Λ χ)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star) (hG : ConditionG t₀ T Λ U)
    (hdist_unif : ∀ K : ℝ, 0 ≤ K → ∃ c > cParam δ T α d B, ∃ ρ₀ > 0,
      ∀ s ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
        ∀ u ∈ U, ‖u‖ < c → Λ s y u < ⊤ → ENNReal.ofReal ρ₀ ≤ distChi Λ t₀ T χ (s, y, u)) :
    ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star := by
  rw [conditionHWitness_iff]
  refine ⟨hS, fun K hK ↦ ?_⟩
  obtain ⟨c, hc_gt, ρ₀, hρ₀, hdist₀⟩ := hdist_unif K hK
  rcases le_or_gt c 0 with hc_nonpos | hc_pos
  · obtain ⟨νbar, hνbar, hG_spec⟩ := (conditionG_iff t₀ T Λ U).mp hG K hK 0
    refine ⟨νbar, hνbar, c, hc_gt, fun ρ _ ↦ ?_⟩
    have hlow_empty : lowPValues t₀ T Λ U χ K c ρ = ∅ := by
      ext q
      simp only [mem_lowPValues_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s _ y _ u _ huc
      linarith [norm_nonneg u]
    have hsup : sSup (highPValues t₀ T Λ U K νbar) ≤ (0 : EReal) := by
      refine sSup_le fun q hq ↦ ?_
      rcases (mem_highPValues_iff t₀ T Λ U K νbar q).mp hq with
        ⟨s, hs, y, hy, u, hu, huν, hfin, p, hp, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hG_spec s hs y hy u hu huν hfin p hp)
    rw [hlow_empty, sInf_empty]
    have hlt_top : (0 : EReal) + (phiParam t₀ T κ A α d γ B : EReal) < ⊤ := by
      rw [zero_add]; exact EReal.coe_lt_top _
    exact lt_of_le_of_lt (add_le_add hsup le_rfl) hlt_top
  · obtain ⟨νbar, hνbar, hgap⟩ :=
      conditionH_gap_of_conditionG_for_rho (κ := κ) (A := A) (α := α) (d := d) (B := B)
        (γ := γ) hχ hnb hbnd hG hK hc_pos hρ₀
    refine ⟨νbar, hνbar, c, hc_gt, fun ρ _ ↦ hgap.trans_le (sInf_le_sInf fun q hq ↦ ?_)⟩
    rcases (mem_lowPValues_iff t₀ T Λ U χ K c ρ q).mp hq with
      ⟨s, hs, y, hy, u, hu, huc, hfin, _, p, hp, rfl⟩
    exact (mem_lowPValues_iff t₀ T Λ U χ K c ρ₀ (p : EReal)).mpr
      ⟨s, hs, y, hy, u, hu, huc, hfin, hdist₀ s hs y hy u hu huc hfin, p, hp, rfl⟩

/-- Extended-valued `(G) \implies (H_B^\delta(u))` under small-control finiteness: if $\Lambda$
avoids $-\infty$, satisfies `ConditionSWitness`, `IsBoundedOnWellInside .control`, and
`ConditionG`, and for each $K \ge 0$ is finite on $[t_0, T] \times \overline{B}_K^n \times
\overline{B}_{r_K}^m$ for some $r_K > \max(0, c_\delta(B))$, then `ConditionHWitness` holds for
$\chi = \mathrm{control}$. -/
theorem conditionH_of_conditionG_of_smallControl_finite {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {κ A : ℝ} {γ : ℝ → ℝ} {ε_star α d B δ : ℝ}
    (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hbnd : IsBoundedOnWellInside t₀ T Λ .control)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star) (hG : ConditionG t₀ T Λ U)
    (hfin_ball : ∀ K : ℝ, 0 ≤ K → ∃ r_K > cParam δ T α d B, 0 < r_K ∧
      ∀ s ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
        ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r_K, Λ s y w < ⊤) :
    ConditionHWitness t₀ T Λ U α d B δ .control κ A γ ε_star := by
  refine conditionH_of_conditionG_of_uniform_dist (Or.inr rfl) hnb hbnd hS hG fun K hK ↦ ?_
  obtain ⟨r_K, hr_gt, hr_pos, hr_fin⟩ := hfin_ball K hK
  set c : ℝ := (max 0 (cParam δ T α d B) + r_K) / 2
  have hc_gt : cParam δ T α d B < c := by
    dsimp only [c]; linarith [le_max_right (0 : ℝ) (cParam δ T α d B)]
  have hc_lt : c < r_K := by
    dsimp only [c]; linarith [max_lt_iff.mpr ⟨hr_pos, hr_gt⟩]
  refine ⟨c, hc_gt, (r_K - c) / 2, by linarith, fun s hs y hy u _ huc _ ↦ ?_⟩
  rw [le_distChi_control_iff hs]
  intro v hv
  rw [mem_domLambda_iff]
  refine ⟨hs, hr_fin s hs y hy (u + v) ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ ≤ r_K := by linarith

/-- When $\Lambda$ avoids $-\infty$, is finite everywhere on $[t_0, T]$, and is bounded on bounded
sets, `ConditionSWitness` and `ConditionG` imply `ConditionHWitness` for every $B, \delta \in
\mathbb{R}$ and $\chi \in \{\mathrm{euclid}, \mathrm{control}\}$. -/
theorem conditionH_of_conditionG_of_finite {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {κ A : ℝ} {γ : ℝ → ℝ} {ε_star α d B δ : ℝ} {χ : DistKind}
    (hχ : χ = .euclid ∨ χ = .control) (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hfin_all : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd_all : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star) (hG : ConditionG t₀ T Λ U) :
    ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star := by
  have hBWI : IsBoundedOnWellInside t₀ T Λ χ := by
    rw [isBoundedOnWellInside_iff]
    intro C _ hC _
    obtain ⟨M, hM, hM_spec⟩ := hbnd_all C hC
    exact ⟨M, hM, fun s hs y u hyu _ _ ↦ hM_spec s hs y u hyu⟩
  refine conditionH_of_conditionG_of_uniform_dist hχ hnb hBWI hS hG fun _ _ ↦
    ⟨max 1 (cParam δ T α d B + 1), lt_of_lt_of_le (lt_add_one _) (le_max_right _ _),
      1, zero_lt_one, fun s _ y _ u _ _ _ ↦ ?_⟩
  rw [distChi_eq_top_of_finite hfin_all χ (s, y, u)]
  exact le_top

/-- When $\Lambda$ avoids $-\infty$, is finite everywhere on $[t_0, T]$, and is bounded on bounded
sets, `ConditionSWitness` and `ConditionG` imply `ConditionHWitness` for every $B, \delta \in
\mathbb{R}$ and **every** $\chi \in \{\mathrm{euclid}, \mathrm{control}, \mathrm{infty}\}$. -/
theorem conditionH_of_conditionG_of_finite_any {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {κ A : ℝ} {γ : ℝ → ℝ} {ε_star α d B δ : ℝ} (χ : DistKind)
    (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hfin_all : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd_all : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hS : ConditionSWitness t₀ T Λ κ A γ ε_star) (hG : ConditionG t₀ T Λ U) :
    ConditionHWitness t₀ T Λ U α d B δ χ κ A γ ε_star := by
  have heuclid := conditionH_of_conditionG_of_finite (Or.inl rfl) hnb hfin_all hbnd_all hS hG
    (α := α) (d := d) (B := B) (δ := δ)
  rcases (conditionHWitness_iff ..).mp heuclid with ⟨_, hgap⟩
  refine (conditionHWitness_iff ..).mpr ⟨hS, fun K hK ↦ ?_⟩
  rcases hgap K hK with ⟨νbar, hν, c, hc, hρ⟩
  refine ⟨νbar, hν, c, hc, fun ρ hρpos ↦ ?_⟩
  have hlow_eq : lowPValues t₀ T Λ U χ K c ρ = lowPValues t₀ T Λ U .euclid K c ρ := by
    ext q
    simp only [mem_lowPValues_iff, distChi_eq_top_of_finite hfin_all]
  rw [hlow_eq]
  exact hρ ρ hρpos

/-- Literal-`(S)` finite-valued version of Proposition 3.18 across all
$\chi \in \{\mathrm{euclid}, \mathrm{control}, \mathrm{infty}\}$. -/
theorem conditionHLiteral_of_conditionG_of_finite {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {κ A : ℝ} {γ : ℝ → ℝ} {ε_star α d B δ : ℝ} (χ : DistKind)
    (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hfin_all : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd_all : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hS : ConditionSLiteralWitness t₀ T Λ κ A γ ε_star) (hG : ConditionG t₀ T Λ U) :
    ConditionHLiteralWitness t₀ T Λ U α d B δ χ κ A γ ε_star := by
  have hS' : ConditionSWitness t₀ T Λ κ A γ ε_star :=
    (conditionSWitness_iff_literal_of_finite hfin_all κ A γ ε_star).mpr hS
  exact (conditionHWitness_iff_literal_of_finite hfin_all U α d B δ χ κ A γ ε_star).mp
    (conditionH_of_conditionG_of_finite_any χ hnb hfin_all hbnd_all hS' hG)

end BoundsAndGImpliesH

end Papers.arxiv_2201_06158

end
