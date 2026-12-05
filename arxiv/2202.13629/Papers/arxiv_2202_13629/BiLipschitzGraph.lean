module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cheng, Jiahui Hong, "Local strict
   singular characteristics II: existence for stationary equation on $\mathbb{R}^2$",
   arXiv:2202.13629, https://arxiv.org/abs/2202.13629. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13629.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Bi-Lipschitz Homeomorphism of the Superdifferential Graph

Formalization of Section 3.1 ("A bi-Lipschitz homeomorphism", Lemmas 3.1–3.5) of Wei Cheng and
Jiahui Hong, *Local strict singular characteristics II: existence for stationary equation on
$\mathbb{R}^2$* (`arXiv:2202.13629`), under standard Lean axioms:

1. **Quadratic / $C^2$ shift invariance and uniform concavity reduction (Lemma 3.1)**:
   `quadShiftHamiltonian`, `quadShiftSol`, preservation of $C^1$ regularity, strict convexity in
   $p$, viscosity solution status, translation of $D^+u(x)$, $D^*u(x)$, and $p^\#(x)$ by
   $-\nabla f(x)$, invariance of the singular set $\Sigma(u)$ and minimal characteristic velocity
   $v^\#(x)$, and local reduction `exists_ball_uniformly_concave_shift` to $(-1)$-uniformly
   concave functions.
2. **Properties of $(-1)$-uniformly concave functions (Lemma 3.2)**:
   strong monotonicity `inner_supergrad_sub_le_neg_norm_sq` and exposed-face inclusion of limits
   along unit secants `mem_exposedFace_of_tendsto_unit_secant`.
3. **Graph projection $\varphi$ (Lemma 3.3)**:
   `superdiffGraph`, `superdiffProj`, injectivity `injOn_superdiffProj`, $1$-Lipschitz continuity
   `lipschitzWith_one_superdiffProj`, and open-image neighborhood inclusion
   `superdifferentialSet_add_ball_subset_image`.
4. **Bi-Lipschitz inverse $x(p)$ (Lemma 3.4)**:
   `invSuperdiffProjX`, $1$-Lipschitz bound `norm_invSuperdiffProjX_sub_le`, $2$-Lipschitz bound for
   $\varphi^{-1}(p) = (x(p), p)$ (`lipschitzOnWith_two_invSuperdiffProj`), and openness of
   $\mathrm{Im}(\varphi)$ (`isOpen_image_superdiffProj`).
5. **Singular supergradient locus $A^\#$ (Lemma 3.5)**:
   `singularSupergradLocus`, identification `image_invSuperdiffProjX_singularSupergradLocus` of
   $x(A^\#)$ with $\Sigma(u) \cap U$, and openness `isOpen_singularSupergradLocus`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2202_13629

/-! ### Lemma 3.1: Translation by a $C^2$ Function and Uniform Concavity Reduction -/

section QuadShift

variable {n : ℕ}

/-- The translated Hamiltonian $\tilde{H}(x, p, w) = H(x, p + \nabla f(x), w + f(x))$. -/
noncomputable def quadShiftHamiltonian
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  H (q.1, q.2.1 + gradient f q.1, q.2.2 + f q.1)

/-- Definitional unfolding of `quadShiftHamiltonian`. -/
theorem quadShiftHamiltonian_def
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    quadShiftHamiltonian H f q = H (q.1, q.2.1 + gradient f q.1, q.2.2 + f q.1) := rfl

/-- Evaluation lemma for `quadShiftHamiltonian`. -/
@[simp]
theorem quadShiftHamiltonian_apply
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    quadShiftHamiltonian H f (x, p, w) = H (x, p + gradient f x, w + f x) := rfl

/-- The shifted function $w(x) = u(x) - f(x)$. -/
def quadShiftSol (u f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u x - f x

/-- Definitional unfolding of `quadShiftSol`. -/
theorem quadShiftSol_def (u f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadShiftSol u f x = u x - f x := rfl

/-- Evaluation lemma for `quadShiftSol`. -/
@[simp]
theorem quadShiftSol_apply (u f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadShiftSol u f x = u x - f x := rfl

private lemma contDiff_one_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    (hf.fderiv_right (m := 1) le_rfl)

/-- **Lemma 3.1(1)** ($C^1$ regularity of $\tilde{H}$): if `H` is $C^1$ and `f` is $C^2$, then
`quadShiftHamiltonian H f` is $C^1$. -/
theorem contDiff_one_quadShiftHamiltonian
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (quadShiftHamiltonian H f) := by
  have hmap : ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        (q.1, q.2.1 + gradient f q.1, q.2.2 + f q.1)) :=
    contDiff_fst.prodMk
      ((contDiff_snd.fst.add ((contDiff_one_gradient hf).comp contDiff_fst)).prodMk
        (contDiff_snd.snd.add ((hf.of_le one_le_two).comp contDiff_fst)))
  exact hH.comp hmap

/-- **Lemma 3.1(1)** (strict convexity in $p$): if `H` satisfies (H1), then so does
`quadShiftHamiltonian H f`. -/
theorem isHamiltonianStrictConvexP_quadShiftHamiltonian
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHconv : IsHamiltonianStrictConvexP H) :
    IsHamiltonianStrictConvexP (quadShiftHamiltonian H f) := by
  rw [isHamiltonianStrictConvexP_def] at hHconv ⊢
  intro x w
  refine ⟨convex_univ, fun p₁ _ p₂ _ hne a b ha hb hab ↦ ?_⟩
  have hne' : p₁ + gradient f x ≠ p₂ + gradient f x := fun h ↦ hne (add_right_cancel h)
  have hlin : (a • p₁ + b • p₂) + gradient f x =
      a • (p₁ + gradient f x) + b • (p₂ + gradient f x) := by
    calc (a • p₁ + b • p₂) + gradient f x
        = (a • p₁ + b • p₂) + (a + b) • gradient f x := by rw [hab, one_smul]
      _ = a • (p₁ + gradient f x) + b • (p₂ + gradient f x) := by module
  simp only [quadShiftHamiltonian_apply, hlin]
  exact (hHconv x (w + f x)).2 (Set.mem_univ _) (Set.mem_univ _) hne' ha hb hab

/-- **Lemma 3.1(1)** (translation of $D^+u(x)$): for $C^2$ `f`,
$D^+(u - f)(x) = D^+u(x) - \nabla f(x)$. -/
theorem superdifferentialSet_quadShiftSol
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    superdifferentialSet Ω (quadShiftSol u f) x =
      (fun p ↦ p - gradient f x) '' superdifferentialSet Ω u x := by
  have hfg : HasGradientAt f (gradient f x) x := (hf.differentiable two_ne_zero x).hasGradientAt
  ext q
  simp only [mem_image, mem_superdifferentialSet_iff, quadShiftSol_apply]
  refine ⟨fun hq ↦ ⟨q + gradient f x, fun ε hε ↦ ?_, add_sub_cancel_right q (gradient f x)⟩, ?_⟩
  · filter_upwards [hq (ε / 2) (half_pos hε),
      (hasGradientAt_iff_isLittleO.1 hfg).bound (half_pos hε)] with y hyu hyf hyΩ
    have hyu' := hyu hyΩ
    have hyf' := (abs_le.1 (Real.norm_eq_abs _ ▸ hyf)).2
    have hlin : u y - u x - ⟪q + gradient f x, y - x⟫_ℝ =
        (u y - f y - (u x - f x) - ⟪q, y - x⟫_ℝ) +
          (f y - f x - ⟪gradient f x, y - x⟫_ℝ) := by
      rw [inner_add_left]; ring
    linarith [show (ε / 2) * ‖y - x‖ + (ε / 2) * ‖y - x‖ = ε * ‖y - x‖ by ring]
  · rintro ⟨p, hp, rfl⟩ ε hε
    filter_upwards [hp (ε / 2) (half_pos hε),
      (hasGradientAt_iff_isLittleO.1 hfg).bound (half_pos hε)] with y hyu hyf hyΩ
    have hyu' := hyu hyΩ
    have hyf' := (abs_le.1 (Real.norm_eq_abs _ ▸ hyf)).1
    have hlin : u y - f y - (u x - f x) - ⟪p - gradient f x, y - x⟫_ℝ =
        (u y - u x - ⟪p, y - x⟫_ℝ) - (f y - f x - ⟪gradient f x, y - x⟫_ℝ) := by
      rw [inner_sub_left]; ring
    linarith [show (ε / 2) * ‖y - x‖ + (ε / 2) * ‖y - x‖ = ε * ‖y - x‖ by ring]

private lemma gradient_sub_of_differentiableAt {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ u y)
    (hdf : DifferentiableAt ℝ f y) :
    gradient (fun z ↦ u z - f z) y = gradient u y - gradient f y := by
  have h : HasGradientAt (fun z ↦ u z - f z) (gradient u y - gradient f y) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact hdu.hasGradientAt.hasFDerivAt.sub hdf.hasGradientAt.hasFDerivAt
  exact h.gradient

/-- **Lemma 3.1(1)** (translation of $D^*u(x)$): for $C^2$ `f`,
$D^*(u - f)(x) = D^*u(x) - \nabla f(x)$. -/
theorem reachableGradients_quadShiftSol
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    reachableGradients Ω (quadShiftSol u f) x =
      (fun p ↦ p - gradient f x) '' reachableGradients Ω u x := by
  have hgf_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv two_ne_zero)
  have hgrad_sub : ∀ y, DifferentiableAt ℝ u y →
      gradient (quadShiftSol u f) y = gradient u y - gradient f y := fun y hdu ↦
    gradient_sub_of_differentiableAt hdu (hf.differentiable two_ne_zero y)
  ext q
  simp only [mem_image, mem_reachableGradients_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨seq, hseq, hxlim, hglim⟩
    refine ⟨q + gradient f x, ⟨seq, fun k ↦ ?_, hxlim, ?_⟩, add_sub_cancel_right _ _⟩
    · refine ⟨(hseq k).1, (hseq k).2.1, ?_⟩
      have hsub := (hseq k).2.2.add (hf.differentiable two_ne_zero (seq k))
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [quadShiftSol])
    · have hdu : ∀ k, DifferentiableAt ℝ u (seq k) := fun k ↦ by
        have hsub := (hseq k).2.2.add (hf.differentiable two_ne_zero (seq k))
        exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [quadShiftSol])
      have hrew : (fun k ↦ gradient u (seq k)) =
          (fun k ↦ gradient (quadShiftSol u f) (seq k) + gradient f (seq k)) :=
        funext fun k ↦ by rw [hgrad_sub (seq k) (hdu k), sub_add_cancel]
      rw [hrew]
      exact hglim.add (hgf_cont.continuousAt.tendsto.comp hxlim)
  · rintro ⟨p, ⟨seq, hseq, hxlim, hglim⟩, rfl⟩
    refine ⟨seq, fun k ↦ ⟨(hseq k).1, (hseq k).2.1,
      (hseq k).2.2.sub (hf.differentiable two_ne_zero (seq k))⟩, hxlim, ?_⟩
    have hrew : (fun k ↦ gradient (quadShiftSol u f) (seq k)) =
        (fun k ↦ gradient u (seq k) - gradient f (seq k)) :=
      funext fun k ↦ hgrad_sub (seq k) (hseq k).2.2
    rw [hrew]
    exact hglim.sub (hgf_cont.continuousAt.tendsto.comp hxlim)

private lemma isSemiConcaveOn_ball_of_contDiff_two {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ TauCeti.IsSemiConcaveOn K (Metric.ball z r) f ∧
      TauCeti.IsSemiConvexOn K (Metric.ball z r) f := by
  have hf1 : ContDiff ℝ 1 (gradient f) := contDiff_one_gradient hf
  obtain ⟨M, hM⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    ((hf1.continuous_fderiv one_ne_zero).norm.continuousOn)
  set K : ℝ≥0 := Real.toNNReal (max M 0)
  have hbound : ∀ x ∈ Metric.ball z r, ‖fderiv ℝ (gradient f) x‖₊ ≤ K := fun x hx ↦ by
    have hM_x : ‖fderiv ℝ (gradient f) x‖ ≤ M := by
      simpa [Real.norm_eq_abs] using hM x (Metric.ball_subset_closedBall hx)
    exact (Real.le_toNNReal_iff_coe_le (le_max_right M 0)).2 (hM_x.trans (le_max_left M 0))
  have hlip : LipschitzOnWith K (gradient f) (Metric.ball z r) :=
    (convex_ball z r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hf1.differentiable one_ne_zero x) hbound
  have hgrad_neg : gradient (-f) = -gradient f := funext fun x ↦ by
    have h : HasGradientAt (-f) (-gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hf.differentiable two_ne_zero x).hasGradientAt.hasFDerivAt.neg
    exact h.gradient
  have hlip_neg : LipschitzOnWith K (gradient (-f)) (Metric.ball z r) := by
    rw [hgrad_neg]; exact hlip.neg
  refine ⟨(K : ℝ), K.coe_nonneg,
    TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient (convex_ball z r)
      (fun x _ ↦ hf.differentiable two_ne_zero x) hlip, ?_⟩
  rw [TauCeti.isSemiConvexOn_iff]
  exact TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient (convex_ball z r)
    (fun x _ ↦ (hf.differentiable two_ne_zero x).neg) hlip_neg

/-- **Lemma 3.1(1)** (local semiconcavity preservation): subtracting a $C^2$ function preserves
local semiconcavity on `Ω`. -/
theorem isLocallySemiConcaveOn_quadShiftSol
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsLocallySemiConcaveOn Ω u) (hf : ContDiff ℝ 2 f) :
    IsLocallySemiConcaveOn Ω (quadShiftSol u f) := by
  rw [isLocallySemiConcaveOn_def] at hu ⊢
  intro x hx
  obtain ⟨r, hr, hball, C, hsemi⟩ := hu x hx
  obtain ⟨K, _, _, hf_scvx⟩ := isSemiConcaveOn_ball_of_contDiff_two hf x r
  refine ⟨r, hr, hball, C + K, ?_⟩
  exact hsemi.sub_isSemiConvexOn hf_scvx

/-- **Lemma 3.1(1)** (viscosity solution preservation): if `u` is a locally semiconcave viscosity
solution of $H(x, Du, u) = 0$ on `Ω` and `f` is $C^2$, then $w = u - f$ is a locally semiconcave
viscosity solution of $\tilde{H}(x, Dw, w) = 0$ on `Ω`. -/
theorem isSemiconcaveViscositySol_quadShiftSol
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsSemiconcaveViscositySol H Ω u) (hf : ContDiff ℝ 2 f) :
    IsSemiconcaveViscositySol (quadShiftHamiltonian H f) Ω (quadShiftSol u f) := by
  rw [isSemiconcaveViscositySol_def] at hu ⊢
  refine ⟨hu.1, isLocallySemiConcaveOn_quadShiftSol hu.2.1 hf, ?_⟩
  filter_upwards [hu.2.2] with x hx hxΩ
  obtain ⟨hdu, hH0⟩ := hx hxΩ
  have hdw : DifferentiableAt ℝ (quadShiftSol u f) x :=
    hdu.sub (hf.differentiable two_ne_zero x)
  have hgw : gradient (quadShiftSol u f) x = gradient u x - gradient f x :=
    gradient_sub_of_differentiableAt hdu (hf.differentiable two_ne_zero x)
  refine ⟨hdw, ?_⟩
  simp only [quadShiftHamiltonian_apply, quadShiftSol_apply, hgw, sub_add_cancel, hH0]

/-- **Lemma 3.1(2)** (singular set invariance): $\Sigma(u - f) = \Sigma(u)$ for $C^2$ `f`. -/
theorem singularSet_quadShiftSol
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    singularSet Ω (quadShiftSol u f) = singularSet Ω u := by
  ext x
  simp only [mem_singularSet_iff, superdifferentialSet_quadShiftSol hf x]
  refine and_congr_right fun _ ↦ not_congr ?_
  exact ⟨fun h p₁ hp₁ p₂ hp₂ ↦
    sub_left_injective (h (mem_image_of_mem _ hp₁) (mem_image_of_mem _ hp₂)), fun h ↦ h.image _⟩

/-- **Lemma 3.1(3)** (minimal supergradient shift):
$\tilde{p}^\#(x) = p^\#(x) - \nabla f(x)$ for $x \in \Omega$. -/
theorem minimalSupergrad_quadShiftSol
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hHconv : IsHamiltonianStrictConvexP H) (hu : IsSemiconcaveViscositySol H Ω u)
    (hf : ContDiff ℝ 2 f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    minimalSupergrad (quadShiftHamiltonian H f) Ω (quadShiftSol u f) x =
      minimalSupergrad H Ω u x - gradient f x := by
  have hmem : minimalSupergrad H Ω u x - gradient f x ∈
      superdifferentialSet Ω (quadShiftSol u f) x := by
    rw [superdifferentialSet_quadShiftSol hf x]
    exact ⟨minimalSupergrad H Ω u x, minimalSupergrad_mem hHconv hu hx, rfl⟩
  refine minimalSupergrad_eq_of_isMinOn
    (isHamiltonianStrictConvexP_quadShiftHamiltonian hHconv)
    (isSemiconcaveViscositySol_quadShiftSol hu hf) hx hmem fun q hq ↦ ?_
  rw [superdifferentialSet_quadShiftSol hf x] at hq
  obtain ⟨p, hp, hq_eq⟩ := hq
  have h1 : quadShiftHamiltonian H f (x, minimalSupergrad H Ω u x - gradient f x,
      quadShiftSol u f x) = H (x, minimalSupergrad H Ω u x, u x) := by
    simp only [quadShiftHamiltonian_apply, quadShiftSol_apply, sub_add_cancel]
  have h2 : quadShiftHamiltonian H f (x, q, quadShiftSol u f x) = H (x, p, u x) := by
    rw [← hq_eq]
    simp only [quadShiftHamiltonian_apply, quadShiftSol_apply, sub_add_cancel]
  change quadShiftHamiltonian H f (x, minimalSupergrad H Ω u x - gradient f x,
      quadShiftSol u f x) ≤ quadShiftHamiltonian H f (x, q, quadShiftSol u f x)
  rw [h1, h2]
  exact minimalSupergrad_isMinOn hHconv hu hx hp

private lemma gradient_add_right_of_contDiff_one
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (x p g : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    gradient (fun q ↦ H (x, q + g, w)) p = partialGradP H x (p + g) w := by
  rw [partialGradP_def]
  have h1 : HasGradientAt (fun q ↦ H (x, q, w)) (gradient (fun q ↦ H (x, q, w)) (p + g)) (p + g) :=
    ((hH.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      one_ne_zero (p + g)).hasGradientAt
  have h2 : HasFDerivAt (fun q ↦ q + g) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p :=
    (hasFDerivAt_id p).add_const g
  have hcomp : HasGradientAt (fun q ↦ H (x, q + g, w))
      (gradient (fun q ↦ H (x, q, w)) (p + g)) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1.hasFDerivAt.comp p h2
  exact hcomp.gradient

/-- **Lemma 3.1(3)** (minimal characteristic velocity invariance):
$\tilde{v}^\#(x) = v^\#(x)$ for $x \in \Omega$. -/
theorem minimalCharVel_quadShiftSol
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Ω u) (hf : ContDiff ℝ 2 f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    minimalCharVel (quadShiftHamiltonian H f) Ω (quadShiftSol u f) x = minimalCharVel H Ω u x := by
  rw [minimalCharVel_def, partialGradP_def, minimalCharVel_def]
  have hfn : (fun q ↦ quadShiftHamiltonian H f (x, q, quadShiftSol u f x)) =
      (fun q ↦ H (x, q + gradient f x, u x)) := by
    ext q; simp only [quadShiftHamiltonian_apply, quadShiftSol_apply, sub_add_cancel]
  rw [hfn, gradient_add_right_of_contDiff_one hH,
    minimalSupergrad_quadShiftSol hHconv hu hf hx, sub_add_cancel]

private lemma contDiff_two_half_mul_norm_sq (a : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ a * ‖x‖ ^ 2) :=
  contDiff_const.mul (contDiff_id.norm_sq ℝ)

private lemma isSemiConcaveOn_neg_one_quadShiftSol {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {C₀ : ℝ}
    (hu : TauCeti.IsSemiConcaveOn C₀ U u) :
    TauCeti.IsSemiConcaveOn (-1) U
      (quadShiftSol u (fun x : EuclideanSpace ℝ (Fin n) ↦ ((C₀ + 1) / 2) * ‖x‖ ^ 2)) := by
  rw [TauCeti.isSemiConcaveOn_iff] at hu ⊢
  intro x hx
  obtain ⟨p, hp⟩ := hu x hx
  refine ⟨p - (C₀ + 1) • x, fun y hy ↦ ?_⟩
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have h := norm_add_sq_real x (y - x); rw [add_sub_cancel] at h; linarith
  have hin : ⟪p - (C₀ + 1) • x, y - x⟫_ℝ = ⟪p, y - x⟫_ℝ - (C₀ + 1) * ⟪x, y - x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  simp only [quadShiftSol_apply]
  rw [hnorm, hin]
  linarith [hp y hy]

/-- Restriction of a locally semiconcave viscosity solution to an open subset. -/
theorem isSemiconcaveViscositySol_of_subset
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsSemiconcaveViscositySol H Ω u) (hUo : IsOpen U) (hUΩ : U ⊆ Ω) :
    IsSemiconcaveViscositySol H U u := by
  rw [isSemiconcaveViscositySol_def] at hu ⊢
  refine ⟨hUo, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hball, C, hsemi⟩ := hu.2.1 x (hUΩ hx)
    obtain ⟨r', hr', hballU⟩ := Metric.isOpen_iff.1 hUo x hx
    refine ⟨min r r', lt_min hr hr',
      (Metric.ball_subset_ball (min_le_right _ _)).trans hballU, C,
      hsemi.subset (Metric.ball_subset_ball (min_le_left _ _))⟩
  · filter_upwards [hu.2.2] with x hx hxU
    exact hx (hUΩ hxU)

/-- **Local uniform concavity reduction (Section 3.1, line 136)**: near any point `x₀ ∈ Ω` for a
locally semiconcave function `u`, there exist a closed ball `Metric.closedBall x₀ r ⊆ Ω` and
`C₀ > 0` such that subtracting `f(x) = ((C₀ + 1) / 2) * ‖x‖ ^ 2` yields a `(-1)`-semiconcave
function on `Metric.ball x₀ r`. -/
theorem exists_ball_uniformly_concave_shift
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hloc : IsLocallySemiConcaveOn Ω u) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, ∃ C₀ > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ((C₀ + 1) / 2) * ‖x‖ ^ 2
      ContDiff ℝ 2 f ∧ TauCeti.IsSemiConcaveOn (-1) (Metric.ball x₀ r) (quadShiftSol u f) := by
  obtain ⟨r₀, hr₀, hball₀, C, hsemi₀⟩ := hloc x₀ hx₀
  refine ⟨r₀ / 2, half_pos hr₀, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀, ?_⟩
  dsimp only
  refine ⟨contDiff_two_half_mul_norm_sq _, ?_⟩
  exact isSemiConcaveOn_neg_one_quadShiftSol
    ((hsemi₀.mono (le_max_left C 1)).subset (Metric.ball_subset_ball (half_lt_self hr₀).le))

/-- Local uniform concavity reduction for a locally semiconcave viscosity solution of
$H(x, Du, u) = 0$. -/
theorem exists_ball_uniformly_concave_viscosity_shift
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsSemiconcaveViscositySol H Ω u) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, ∃ C₀ > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ((C₀ + 1) / 2) * ‖x‖ ^ 2
      ContDiff ℝ 2 f ∧
        TauCeti.IsSemiConcaveOn (-1) (Metric.ball x₀ r) (quadShiftSol u f) ∧
        IsSemiconcaveViscositySol (quadShiftHamiltonian H f)
          (Metric.ball x₀ r) (quadShiftSol u f) := by
  obtain ⟨r, hr, C₀, hC₀, hcb, hf2, hsemi⟩ := exists_ball_uniformly_concave_shift hu.2.1 hx₀
  refine ⟨r, hr, C₀, hC₀, hcb, hf2, hsemi, ?_⟩
  exact isSemiconcaveViscositySol_quadShiftSol
    (isSemiconcaveViscositySol_of_subset hu Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hcb)) hf2

end QuadShift

/-! ### Lemma 3.2: Properties of Uniformly Concave Functions -/

section UniformlyConcave

variable {n : ℕ}

/-- **Lemma 3.2(1)**: for a `(-1)`-semiconcave function `u` on a convex set `U`,
$\langle p_2 - p_1, x_2 - x_1 \rangle \le -|x_2 - x_1|^2$ for all $p_i \in D^+u(x_i)$. -/
theorem inner_supergrad_sub_le_neg_norm_sq
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u)
    {x₁ x₂ p₁ p₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U)
    (hp₁ : p₁ ∈ superdifferentialSet U u x₁) (hp₂ : p₂ ∈ superdifferentialSet U u x₂) :
    ⟪p₂ - p₁, x₂ - x₁⟫_ℝ ≤ -‖x₂ - x₁‖ ^ 2 := by
  have h := inner_sub_le_of_mem_superdifferentialSet hUc hu hx₁ hx₂ hp₁ hp₂
  linarith [show (-1 : ℝ) * ‖x₂ - x₁‖ ^ 2 = -‖x₂ - x₁‖ ^ 2 by ring]

/-- **Lemma 3.2(2)**: if $x_i \to x$ in `U` with $(x_i - x)/|x_i - x| \to \theta$ and
$p_i \in D^+u(x_i)$ converges to $p$, then $p \in \mathrm{epf}(D^+u(x), \theta)$. -/
theorem mem_exposedFace_of_tendsto_unit_secant
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u)
    {x θ p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    {xi pi : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxi : ∀ i, xi i ∈ U ∧ xi i ≠ x ∧ pi i ∈ superdifferentialSet U u (xi i))
    (hxlim : Tendsto xi atTop (𝓝 x))
    (hdir : Tendsto (fun i ↦ (‖xi i - x‖)⁻¹ • (xi i - x)) atTop (𝓝 θ))
    (hplim : Tendsto pi atTop (𝓝 p)) :
    p ∈ exposedFace (superdifferentialSet U u x) θ := by
  have hcont_U : ContinuousOn u U :=
    ((contDiff_two_half_mul_norm_sq (-1 / 2 : ℝ)).continuous.continuousOn.sub
      ((hu.convexOn_half_mul_norm_sq_sub hUc).continuousOn hUo)).congr fun y _ ↦ by
        simp only [Pi.sub_apply]; ring
  rw [mem_exposedFace_iff]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [mem_superdifferentialSet_iff_paraboloid hUc hu hx]
    intro y hy
    have hu_lim : Tendsto (fun i ↦ u (xi i)) atTop (𝓝 (u x)) :=
      (hcont_U.continuousAt (hUo.mem_nhds hx)).tendsto.comp hxlim
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hu_lim.add (hplim.inner (tendsto_const_nhds.sub hxlim))).add
        (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hxlim).norm).pow 2)))
      (Eventually.of_forall fun i ↦ ?_)
    exact (mem_superdifferentialSet_iff_paraboloid hUc hu (hxi i).1).1 (hxi i).2.2 y hy
  · have hstep : ∀ i, ⟪pi i - q, (‖xi i - x‖)⁻¹ • (xi i - x)⟫_ℝ ≤ 0 := fun i ↦ by
      rw [real_inner_smul_right]
      have hmono := inner_supergrad_sub_le_neg_norm_sq hUc hu hx (hxi i).1 hq (hxi i).2.2
      have hle0 : ⟪pi i - q, xi i - x⟫_ℝ ≤ 0 := by linarith [sq_nonneg ‖xi i - x‖]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) hle0
    have hlim_in : Tendsto (fun i ↦ ⟪pi i - q, (‖xi i - x‖)⁻¹ • (xi i - x)⟫_ℝ) atTop
        (𝓝 ⟪p - q, θ⟫_ℝ) :=
      (hplim.sub tendsto_const_nhds).inner hdir
    have hnonpos : ⟪p - q, θ⟫_ℝ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_in tendsto_const_nhds (Eventually.of_forall hstep)
    rw [inner_sub_left] at hnonpos
    linarith

end UniformlyConcave

/-! ### Lemma 3.3: Properties of the Superdifferential Graph Projection $\varphi$ -/

section GraphProjection

variable {n : ℕ}

/-- The graph $\mathrm{gra}(D^+u|_U) = \{(x, p) : x \in U,\ p \in D^+u(x)\}$. -/
def superdiffGraph (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {q | q.1 ∈ U ∧ q.2 ∈ superdifferentialSet U u q.1}

/-- Definitional unfolding of `superdiffGraph`. -/
theorem superdiffGraph_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    superdiffGraph U u = {q | q.1 ∈ U ∧ q.2 ∈ superdifferentialSet U u q.1} := rfl

/-- Membership characterization for `superdiffGraph`. -/
@[simp]
theorem mem_superdiffGraph_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    q ∈ superdiffGraph U u ↔ q.1 ∈ U ∧ q.2 ∈ superdifferentialSet U u q.1 := Iff.rfl

/-- The projection $\varphi(x, p) = p$ on $\mathbb{R}^n \times \mathbb{R}^n$. -/
def superdiffProj (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  q.2

/-- Definitional unfolding of `superdiffProj`. -/
theorem superdiffProj_def (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    superdiffProj q = q.2 := rfl

/-- Evaluation lemma for `superdiffProj`. -/
@[simp]
theorem superdiffProj_apply (x p : EuclideanSpace ℝ (Fin n)) :
    superdiffProj (x, p) = p := rfl

/-- **Lemma 3.3(1)** (injectivity of $\varphi$): on `superdiffGraph U u` for a `(-1)`-semiconcave
function `u` on convex `U`, `superdiffProj` is injective. -/
theorem injOn_superdiffProj {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u) :
    Set.InjOn (superdiffProj (n := n)) (superdiffGraph U u) := by
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [superdiffProj_def] at heq
  have hmono := inner_supergrad_sub_le_neg_norm_sq hUc hu hq₁.1 hq₂.1 hq₁.2 hq₂.2
  rw [heq, sub_self, inner_zero_left] at hmono
  have hnorm0 : ‖q₂.1 - q₁.1‖ = 0 := by nlinarith [norm_nonneg (q₂.1 - q₁.1)]
  have hx_eq : q₁.1 = q₂.1 := (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm
  exact Prod.ext hx_eq heq

/-- **Lemma 3.3(2)** ($1$-Lipschitz continuity of $\varphi$). -/
theorem lipschitzWith_one_superdiffProj : LipschitzWith 1 (superdiffProj (n := n)) :=
  LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    simp only [superdiffProj_def, NNReal.coe_one, one_mul, Prod.dist_eq]
    exact le_max_right _ _

/-- **Lemma 3.3(3)** (open neighborhood around $D^+u(x)$ in $\mathrm{Im}(\varphi)$): for every
`x ∈ U`, there exists `δ > 0` such that $D^+u(x) + B_\delta \subseteq \mathrm{Im}(\varphi)$. -/
theorem superdifferentialSet_add_ball_subset_image {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ δ > 0, ∀ q ∈ superdifferentialSet U u x,
      Metric.ball q δ ⊆ superdiffProj '' superdiffGraph U u := by
  obtain ⟨ε, hε, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx)
  refine ⟨ε / 4, by positivity, fun q hq p hp ↦ ?_⟩
  set K := superdifferentialSet U u x
  have hKne : K.Nonempty := superdifferentialSet_nonempty hUo hUc hu hx
  have hKc : IsCompact K := isCompact_superdifferentialSet hUo hUc hu hx
  have hKconv : Convex ℝ K := convex_superdifferentialSet hUc hu hx
  obtain ⟨p', hp'K, hp'_min⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hKconv p
  have hp'_dist : ‖p' - p‖ ≤ ε / 4 := by
    have hle_q : (⨅ w : K, ‖p - w‖) ≤ ‖p - q‖ :=
      ciInf_le (f := fun w : K ↦ ‖p - w‖)
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq⟩
    have hq_le : ‖p - q‖ ≤ ε / 4 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hp).le
    rw [norm_sub_rev, hp'_min]
    exact hle_q.trans hq_le
  have hcont_U : ContinuousOn u U :=
    ((contDiff_two_half_mul_norm_sq (-1 / 2 : ℝ)).continuous.continuousOn.sub
      ((hu.convexOn_half_mul_norm_sq_sub hUc).continuousOn hUo)).congr fun y _ ↦ by
        simp only [Pi.sub_apply]; ring
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u y - ⟪p, y⟫_ℝ
  have hφ_cont : ContinuousOn φ (Metric.closedBall x ε) :=
    (hcont_U.mono hcb).sub (continuous_const.inner continuous_id).continuousOn
  obtain ⟨z, hz_cb, hz_max⟩ :=
    (isCompact_closedBall x ε).exists_isMaxOn (Metric.nonempty_closedBall.2 hε.le) hφ_cont
  have hφ_bound : ∀ y ∈ U, φ y - φ x ≤ (ε / 4) * ‖y - x‖ - (1 / 2 : ℝ) * ‖y - x‖ ^ 2 :=
    fun y hy ↦ by
      have hpar := (mem_superdifferentialSet_iff_paraboloid hUc hu hx).1 hp'K y hy
      have hdecomp : φ y - φ x = (u y - u x - ⟪p', y - x⟫_ℝ) + ⟪p' - p, y - x⟫_ℝ := by
        simp only [φ, inner_sub_left, inner_sub_right]; ring
      have hcs : ⟪p' - p, y - x⟫_ℝ ≤ (ε / 4) * ‖y - x‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp'_dist (norm_nonneg _))
      linarith
  have hz_ball : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra hnot
    push Not at hnot
    have hzeq : ‖z - x‖ = ε := le_antisymm (by simpa [dist_eq_norm] using hz_cb) hnot
    have hlt : φ z < φ x := by
      have hb := hφ_bound z (hcb hz_cb)
      rw [hzeq] at hb
      nlinarith
    exact hlt.not_ge (hz_max (Metric.mem_closedBall_self hε.le))
  refine ⟨(z, p), ⟨hcb hz_cb, ?_⟩, rfl⟩
  rw [mem_superdifferentialSet_iff]
  intro ε' hε'
  filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with y hyB _
  have hle0 : φ y - φ z ≤ 0 := sub_nonpos.2 (hz_max (Metric.ball_subset_closedBall hyB))
  have heq_sub : u y - u z - ⟪p, y - z⟫_ℝ = φ y - φ z := by
    simp only [φ, inner_sub_right]; ring
  rw [heq_sub]
  exact hle0.trans (mul_nonneg hε'.le (norm_nonneg _))

end GraphProjection

/-! ### Lemma 3.4: Bi-Lipschitz Inverse $x(p)$ and Openness of $\mathrm{Im}(\varphi)$ -/

section InverseProjection

variable {n : ℕ}

/-- The first coordinate $x(p)$ of $\varphi^{-1}(p) = (x(p), p)$ for $p \in \mathrm{Im}(\varphi)$,
and `0` otherwise. -/
noncomputable def invSuperdiffProjX (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : p ∈ superdiffProj '' superdiffGraph U u then (Classical.choose h).1 else 0

/-- Definitional unfolding of `invSuperdiffProjX`. -/
theorem invSuperdiffProjX_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    invSuperdiffProjX U u p = by
      classical
      exact if h : p ∈ superdiffProj '' superdiffGraph U u then (Classical.choose h).1 else 0 :=
  rfl

/-- For $p \in \mathrm{Im}(\varphi)$, $x(p) \in U$ and $p \in D^+u(x(p))$. -/
theorem invSuperdiffProjX_mem_and_supergrad {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ superdiffProj '' superdiffGraph U u) :
    invSuperdiffProjX U u p ∈ U ∧ p ∈ superdifferentialSet U u (invSuperdiffProjX U u p) := by
  classical
  have h1 : invSuperdiffProjX U u p = (Classical.choose hp).1 := dite_eq_left hp
  rw [h1]
  obtain ⟨hqG, hqp⟩ := Classical.choose_spec hp
  have h2 : (Classical.choose hp).2 ∈ superdifferentialSet U u (Classical.choose hp).1 := hqG.2
  rw [show (Classical.choose hp).2 = p from hqp] at h2
  exact ⟨hqG.1, h2⟩

/-- Whenever $x \in U$ and $p \in D^+u(x)$, $x(p) = x$. -/
theorem invSuperdiffProjX_eq_of_mem {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u)
    {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hp : p ∈ superdifferentialSet U u x) :
    invSuperdiffProjX U u p = x := by
  have him : p ∈ superdiffProj '' superdiffGraph U u := ⟨(x, p), ⟨hx, hp⟩, rfl⟩
  obtain ⟨hx'U, hp'⟩ := invSuperdiffProjX_mem_and_supergrad him
  have heq := injOn_superdiffProj hUc hu
    (show (invSuperdiffProjX U u p, p) ∈ superdiffGraph U u from ⟨hx'U, hp'⟩)
    (show (x, p) ∈ superdiffGraph U u from ⟨hx, hp⟩) rfl
  exact congrArg Prod.fst heq

/-- **Lemma 3.4(1)**: $|x(p_2) - x(p_1)| \le |p_2 - p_1|$ for all
$p_1, p_2 \in \mathrm{Im}(\varphi)$. -/
theorem norm_invSuperdiffProjX_sub_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u)
    {p₁ p₂ : EuclideanSpace ℝ (Fin n)}
    (hp₁ : p₁ ∈ superdiffProj '' superdiffGraph U u)
    (hp₂ : p₂ ∈ superdiffProj '' superdiffGraph U u) :
    ‖invSuperdiffProjX U u p₂ - invSuperdiffProjX U u p₁‖ ≤ ‖p₂ - p₁‖ := by
  obtain ⟨hx₁, hp₁'⟩ := invSuperdiffProjX_mem_and_supergrad hp₁
  obtain ⟨hx₂, hp₂'⟩ := invSuperdiffProjX_mem_and_supergrad hp₂
  set x₁ := invSuperdiffProjX U u p₁
  set x₂ := invSuperdiffProjX U u p₂
  rcases eq_or_ne x₂ x₁ with h | hne
  · simp [h]
  have hdx_pos : 0 < ‖x₂ - x₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hmono := inner_supergrad_sub_le_neg_norm_sq hUc hu hx₁ hx₂ hp₁' hp₂'
  have hcs : -‖p₂ - p₁‖ * ‖x₂ - x₁‖ ≤ ⟪p₂ - p₁, x₂ - x₁⟫_ℝ := by
    linarith [(abs_le.1 (abs_real_inner_le_norm (p₂ - p₁) (x₂ - x₁))).1]
  have hsq : ‖x₂ - x₁‖ * ‖x₂ - x₁‖ ≤ ‖p₂ - p₁‖ * ‖x₂ - x₁‖ := by nlinarith
  exact le_of_mul_le_mul_right hsq hdx_pos

/-- **Lemma 3.4(2)**: $\varphi^{-1}(p) = (x(p), p)$ is Lipschitz with constant $2$ on
$\mathrm{Im}(\varphi)$. -/
theorem lipschitzOnWith_two_invSuperdiffProj {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u) :
    LipschitzOnWith 2 (fun p ↦ (invSuperdiffProjX U u p, p))
      (superdiffProj '' superdiffGraph U u) := by
  refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have h1 := norm_invSuperdiffProjX_sub_le hUc hu hp₂ hp₁
  exact max_le (h1.trans (by linarith [norm_nonneg (p₁ - p₂)]))
    (by linarith [norm_nonneg (p₁ - p₂)])

/-- **Openness of $\mathrm{Im}(\varphi)$** (consequence of Lemma 3.3(3)). -/
theorem isOpen_image_superdiffProj {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hu : TauCeti.IsSemiConcaveOn (-1) U u) :
    IsOpen (superdiffProj '' superdiffGraph U u) := by
  rw [Metric.isOpen_iff]
  intro p hp
  obtain ⟨hxU, hp_sup⟩ := invSuperdiffProjX_mem_and_supergrad hp
  obtain ⟨δ, hδ, hsub⟩ := superdifferentialSet_add_ball_subset_image hUo hUc hu hxU
  exact ⟨δ, hδ, hsub p hp_sup⟩

end InverseProjection

/-! ### Lemma 3.5: The Singular Supergradient Locus $A^\#$ -/

section SingularLocus

variable {n : ℕ}

/-- The singular supergradient locus
$A^\# = \{p \in \mathrm{Im}(\varphi) : p \in D^+u(x(p)) \setminus D^*u(x(p))\}$. -/
def singularSupergradLocus (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ superdiffProj '' superdiffGraph U u |
    p ∈ superdifferentialSet U u (invSuperdiffProjX U u p) \
      reachableGradients U u (invSuperdiffProjX U u p)}

/-- Definitional unfolding of `singularSupergradLocus`. -/
theorem singularSupergradLocus_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    singularSupergradLocus U u =
      {p ∈ superdiffProj '' superdiffGraph U u |
        p ∈ superdifferentialSet U u (invSuperdiffProjX U u p) \
          reachableGradients U u (invSuperdiffProjX U u p)} := rfl

/-- Membership characterization for `singularSupergradLocus`. -/
@[simp]
theorem mem_singularSupergradLocus_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ singularSupergradLocus U u ↔
      p ∈ superdiffProj '' superdiffGraph U u ∧
        p ∈ superdifferentialSet U u (invSuperdiffProjX U u p) \
          reachableGradients U u (invSuperdiffProjX U u p) := Iff.rfl

private lemma hamiltonian_le_zero_of_mem_superdifferentialSet [NeZero n]
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u)
    {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hp : p ∈ superdifferentialSet U u x) :
    H (x, p, u x) ≤ 0 := by
  obtain ⟨r, hr, hball, C, hsemi⟩ := hu.2.1 x hx
  have hstruct := (structure_of_superdifferential hH hHconv hu hx).2
  have hreach_sub : reachableGradients (Metric.ball x r) u x ⊆ reachableGradients U u x := by
    intro q ⟨s, hs, hxlim, hglim⟩
    exact ⟨s, fun k ↦ ⟨hball (hs k).1, (hs k).2⟩, hxlim, hglim⟩
  rw [superdifferentialSet_eq_of_isOpen hu.1 hx Metric.isOpen_ball (Metric.mem_ball_self hr)
    EventuallyEq.rfl,
    superdifferentialSet_eq_convexHull_reachableGradients Metric.isOpen_ball
      (convex_ball x r) hsemi (Metric.mem_ball_self hr)] at hp
  exact (convexHull_min (t := {q ∈ Set.univ | H (x, q, u x) ≤ 0})
    (fun q hq ↦ ⟨Set.mem_univ q, by
      have hq' : q ∈ reachableGradients U u x := hreach_sub hq
      rw [hstruct] at hq'; exact hq'.2.le⟩)
    ((hHconv x (u x)).convexOn.convex_le 0) hp).2

/-- **Lemma 3.5(1)**: $x(A^\#) = \Sigma(u) \cap U$. -/
theorem image_invSuperdiffProjX_singularSupergradLocus [NeZero n]
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u)
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) :
    invSuperdiffProjX U u '' singularSupergradLocus U u = singularSet U u := by
  ext x
  simp only [mem_image, mem_singularSupergradLocus_iff, mem_singularSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, ⟨hp_im, hp_sup, hp_not_reach⟩, rfl⟩
    obtain ⟨hxU, _⟩ := invSuperdiffProjX_mem_and_supergrad hp_im
    refine ⟨hxU, fun hsub ↦ hp_not_reach ?_⟩
    have hdiff := differentiableAt_of_subsingleton_superdifferentialSet hUo hUc hsemi hxU hsub
    have heq_p : p = gradient u (invSuperdiffProjX U u p) := by
      have hsing := superdifferentialSet_eq_singleton_of_hasGradientAt hUo hxU hdiff.hasGradientAt
      rw [hsing, mem_singleton_iff] at hp_sup
      exact hp_sup
    rw [(structure_of_superdifferential hH hHconv hu hxU).2]
    refine ⟨hp_sup, ?_⟩
    have hH0 := hamiltonian_eq_zero_of_differentiableAt hH.continuous hu hxU hdiff
    rwa [← heq_p] at hH0
  · rintro ⟨hxU, hnot_sub⟩
    set p := minimalSupergrad H U u x
    have hp_sup : p ∈ superdifferentialSet U u x := minimalSupergrad_mem hHconv hu hxU
    have hp_not_reach : p ∉ reachableGradients U u x :=
      minimalSupergrad_notMem_reachableGradients hH hHconv hu ⟨hxU, hnot_sub⟩
    have hx_eq : invSuperdiffProjX U u p = x := invSuperdiffProjX_eq_of_mem hUc hsemi hxU hp_sup
    refine ⟨p, ⟨⟨(x, p), ⟨hxU, hp_sup⟩, rfl⟩, ?_⟩, hx_eq⟩
    rw [hx_eq]
    exact ⟨hp_sup, hp_not_reach⟩

/-- **Lemma 3.5(2)**: $A^\#$ is open in $\mathbb{R}^n$. -/
theorem isOpen_singularSupergradLocus [NeZero n]
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u)
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) :
    IsOpen (singularSupergradLocus U u) := by
  set S := superdiffProj '' superdiffGraph U u
  have hS_open : IsOpen S := isOpen_image_superdiffProj hUo hUc hsemi
  have hchar : ∀ p ∈ S, p ∈ singularSupergradLocus U u ↔
      H (invSuperdiffProjX U u p, p, u (invSuperdiffProjX U u p)) < 0 := by
    intro p hpS
    obtain ⟨hxU, hp_sup⟩ := invSuperdiffProjX_mem_and_supergrad hpS
    have hiff : p ∈ singularSupergradLocus U u ↔
        H (invSuperdiffProjX U u p, p, u (invSuperdiffProjX U u p)) ≠ 0 := by
      rw [mem_singularSupergradLocus_iff, (structure_of_superdifferential hH hHconv hu hxU).2]
      exact ⟨fun h h0 ↦ h.2.2 ⟨hp_sup, h0⟩, fun hne ↦ ⟨hpS, hp_sup, fun h ↦ hne h.2⟩⟩
    have hle0 := hamiltonian_le_zero_of_mem_superdifferentialSet hH hHconv hu hxU hp_sup
    exact ⟨fun h ↦ lt_of_le_of_ne hle0 (hiff.1 h), fun hlt ↦ hiff.2 hlt.ne⟩
  have hcont_U : ContinuousOn u U :=
    ((contDiff_two_half_mul_norm_sq (-1 / 2 : ℝ)).continuous.continuousOn.sub
      ((hsemi.convexOn_half_mul_norm_sq_sub hUc).continuousOn hUo)).congr fun y _ ↦ by
        simp only [Pi.sub_apply]; ring
  have hx_lip : LipschitzOnWith 1 (invSuperdiffProjX U u) S :=
    LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact norm_invSuperdiffProjX_sub_le hUc hsemi hp₂ hp₁
  have hg_cont : ContinuousOn
      (fun p ↦ H (invSuperdiffProjX U u p, p, u (invSuperdiffProjX U u p))) S :=
    hH.continuous.comp_continuousOn
      (hx_lip.continuousOn.prodMk
        (continuousOn_id.prodMk
          (hcont_U.comp hx_lip.continuousOn fun p hp ↦ (invSuperdiffProjX_mem_and_supergrad hp).1)))
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  have hp₀S : p₀ ∈ S := hp₀.1
  have hlt₀ : H (invSuperdiffProjX U u p₀, p₀, u (invSuperdiffProjX U u p₀)) < 0 :=
    (hchar p₀ hp₀S).1 hp₀
  have hev_lt : ∀ᶠ p in 𝓝 p₀,
      H (invSuperdiffProjX U u p, p, u (invSuperdiffProjX U u p)) < 0 :=
    (hg_cont.continuousAt (hS_open.mem_nhds hp₀S)).eventually (Iio_mem_nhds hlt₀)
  filter_upwards [hS_open.mem_nhds hp₀S, hev_lt] with p hpS hp_lt
  exact (hchar p hpS).2 hp_lt

end SingularLocus

end Papers.arxiv_2202_13629
