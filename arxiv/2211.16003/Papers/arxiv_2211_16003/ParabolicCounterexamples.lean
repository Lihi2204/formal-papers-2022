module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.ParabolicMain
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Counterexamples for Parabolic Double Phase Formulation Boundary Cases

Formalizes under standard Lean axioms explicit planar counterexamples ($N = 2$) satisfying all
standing hypotheses of `main.tex` (`arXiv:2211.16003`) for the two
parabolic boundary and stationary-point discrepancies documented in
`Papers/arxiv_2211_16003/README.md`.

## Main declarations

* `Papers.arxiv_2211_16003.SatisfiesUnreducedParabolicAMVP`: unreduced parabolic asymptotic
  mean value predicate allowing stationary test functions $\nabla_x \phi(x, t) = 0$ without the
  $D^2_x \phi(x, t) = 0$ condition, matching the literal phrasing of `main.tex:544`.
* `Papers.arxiv_2211_16003.parabolic_equalExponents_counterexample`: planar witness
  $u(x, t) = \|x\|^2 + 8t$, $a(x, t) \equiv 1$, $p = q = 2$ on $B_1(0) \times (0, 2)$ satisfying
  `IsReducedParabolicDoublePhaseViscositySolution`,
  `IsRepairedParabolicDoublePhaseViscositySolution`, and `SatisfiesParabolicAMVP` while violating
  the literal `IsParabolicDoublePhaseViscositySolution` at $(0, 1)$ due to the omitted
  $(1 + a(x, t))$ factor in the $\nabla_x \phi = 0$ branch of Definition 4.1.
* `Papers.arxiv_2211_16003.parabolic_unreducedAMVP_counterexample`: planar witness
  $u(x, t) = x_0^2 + 6t$, $a(x, t) \equiv 0$, $p = 4$ (and any $q \ge 4$) on $B_1(0) \times (0, 2)$
  satisfying both the normalized parabolic $p$-Laplace and parabolic double phase viscosity solution
  conditions while failing `SatisfiesUnreducedParabolicAMVP` at $(0, 1)$ when tested from above by
  $\phi(y, s) = y_0^2 + 6s + \|y\|^4 + (s - 1)^2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Sections 1 and 4:
* , , , `main.tex:645`:
  `parabolic_equalExponents_counterexample`.
* `main.tex:544`, :
  `SatisfiesUnreducedParabolicAMVP`, `parabolic_unreducedAMVP_counterexample`.

## Formalization notes

All items here construct explicit counterexamples on canonical open, connected, bounded planar
domains to the two parabolic formulation discrepancies documented under `## Formalization Notes`
in `Papers/arxiv_2211_16003/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient Laplacian

section UnreducedDefinition

variable {N : ℕ}

/-- Unreduced parabolic asymptotic mean value property allowing arbitrary $C^2$ test functions with
$\nabla_x \phi(x, t) = 0$ without the $D^2_x \phi(x, t) = 0$ restriction, matching the literal
wording of `main.tex:544`. -/
def SatisfiesUnreducedParabolicAMVP (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
    ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
      TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
      ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε ≤ 0) ∧
  (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
    ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
      TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
      ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
        ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
          ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
            0 ≤ parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε)

theorem satisfiesUnreducedParabolicAMVP_def
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T p q : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    SatisfiesUnreducedParabolicAMVP Ω T p q a u =
      ((∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
        ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
          TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
          ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
            ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
              ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
                parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε ≤ 0) ∧
      (∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
        ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
          TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
          ∀ A B : ℝ, ParabolicLagCondition p q (a (x, t)) (spaceGrad φ x t) A B →
            ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
              ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
                0 ≤ parabolicAMVPRHS p q (a (x, t)) (spaceGrad a x t) φ x t A B ε + g ε)) := by
  rw [SatisfiesUnreducedParabolicAMVP]

end UnreducedDefinition

section PlanarCalculusHelpers

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def errOmega : Set Plane := Metric.ball (0 : Plane) 1

private lemma planar_laplacian_eq_sum_hessian (φ : Plane → ℝ) (x : Plane) :
    Δ φ x = ∑ i : Fin 2, ⟪TauCeti.hessianOperator φ x (EuclideanSpace.basisFun (Fin 2) ℝ i),
      EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ := by
  rw [congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 2) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← TauCeti.inner_hessianOperator_left]

private lemma planar_spaceLaplacian_eq_sum (φ : Plane × ℝ → ℝ) (x : Plane) (t : ℝ) :
    spaceLaplacian φ x t =
      ∑ i : Fin 2, ⟪spaceHessian φ x t (EuclideanSpace.basisFun (Fin 2) ℝ i),
        EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ := by
  rw [spaceLaplacian_def, spaceHessian_def]
  exact planar_laplacian_eq_sum_hessian (spaceSlice φ t) x

private lemma touchesFromBelow_semijet_and_timeDeriv
    {Ω : Set Plane} (hΩ : IsOpen Ω) {T : ℝ} {u φ : Plane × ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hφ : ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T))
    {x : Plane} {t : ℝ} (hxt : (x, t) ∈ spaceTimeCylinder Ω T)
    (htouch : TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t)) :
    spaceGrad φ x t = spaceGrad u x t ∧
      (∀ v : Plane, ⟪spaceHessian φ x t v, v⟫_ℝ ≤ ⟪spaceHessian u x t v, v⟫_ℝ) ∧
      timeDeriv φ x t = timeDeriv u x t := by
  have hU_open : IsOpen (spaceTimeCylinder Ω T) := by
    rw [spaceTimeCylinder_def]; exact hΩ.prod isOpen_Ioo
  have hxt' : x ∈ Ω ∧ t ∈ Set.Ioo 0 T := by simpa [spaceTimeCylinder_def] using hxt
  have hφ_at : ContDiffAt ℝ 2 φ (x, t) := hφ.contDiffAt (hU_open.mem_nhds hxt)
  have hu_at : ContDiffAt ℝ 2 u (x, t) := (hu.of_le le_top).contDiffAt
  have htouch' := htouch.touchesFromBelowOn
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch'
  obtain ⟨_, huφ_eq, hle_ev⟩ := htouch'
  have hle_nhds : ∀ᶠ p in 𝓝 (x, t), φ p ≤ u p := by
    rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hxt)] at hle_ev
  have hspace_touch : TauCeti.PDE.TouchesFromBelowOn Ω (spaceSlice u t) (spaceSlice φ t) x := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨hxt'.1, ?_, ?_⟩
    · simpa [spaceSlice_def] using huφ_eq
    · rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hxt'.1)]
      simpa [spaceSlice_eq] using
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle_nhds
  have hφ_slice : ContDiffAt ℝ 2 (spaceSlice φ t) x := by
    rw [spaceSlice_eq]; exact hφ_at.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hu_slice : ContDiffAt ℝ 2 (spaceSlice u t) x := by
    rw [spaceSlice_eq]; exact hu_at.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hq := TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ_slice hspace_touch
  obtain ⟨hgrad_eq, hhess_le⟩ :=
    TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hΩ hu_slice hq
  have hmin : IsLocalMin (fun s ↦ timeSlice u x s - timeSlice φ x s) t := by
    have hts := ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle_nhds
    filter_upwards [hts] with s hs
    have h1 : φ (x, s) ≤ u (x, s) := hs
    have h2 : u (x, t) = φ (x, t) := huφ_eq
    simp only [timeSlice_def]
    linarith
  have hd_u : HasDerivAt (timeSlice u x) (timeDeriv u x t) t := by
    have h := (hu_at.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    have hts : timeSlice u x = u ∘ Prod.mk x := by
      ext s; rw [timeSlice_def]; rfl
    rw [← hts] at h
    rw [timeDeriv_def]; exact h.hasDerivAt
  have hd_φ : HasDerivAt (timeSlice φ x) (timeDeriv φ x t) t := by
    have h := (hφ_at.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    have hts : timeSlice φ x = φ ∘ Prod.mk x := by
      ext s; rw [timeSlice_def]; rfl
    rw [← hts] at h
    rw [timeDeriv_def]; exact h.hasDerivAt
  have htd_eq : timeDeriv u x t - timeDeriv φ x t = 0 :=
    hmin.hasDerivAt_eq_zero (hd_u.sub hd_φ)
  refine ⟨?_, ?_, ?_⟩
  · rw [spaceGrad_def, spaceGrad_def, hgrad_eq]
  · intro v; rw [spaceHessian_def, spaceHessian_def]; exact hhess_le v
  · linarith

private lemma touchesFromAbove_semijet_and_timeDeriv
    {Ω : Set Plane} (hΩ : IsOpen Ω) {T : ℝ} {u φ : Plane × ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hφ : ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T))
    {x : Plane} {t : ℝ} (hxt : (x, t) ∈ spaceTimeCylinder Ω T)
    (htouch : TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t)) :
    spaceGrad φ x t = spaceGrad u x t ∧
      (∀ v : Plane, ⟪spaceHessian u x t v, v⟫_ℝ ≤ ⟪spaceHessian φ x t v, v⟫_ℝ) ∧
      timeDeriv φ x t = timeDeriv u x t := by
  have hneg_touch :
      TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) (-u) (-φ) (x, t) :=
    TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mpr (by simpa using htouch)
  obtain ⟨hg, hh, ht⟩ :=
    touchesFromBelow_semijet_and_timeDeriv hΩ hu.neg hφ.neg hxt hneg_touch
  have hg' : spaceGrad (-φ) x t = spaceGrad (-u) x t := hg
  have hh' : ∀ v : Plane, ⟪spaceHessian (-φ) x t v, v⟫_ℝ ≤ ⟪spaceHessian (-u) x t v, v⟫_ℝ := hh
  have ht' : timeDeriv (-φ) x t = timeDeriv (-u) x t := ht
  refine ⟨?_, ?_, ?_⟩
  · rw [spaceGrad_neg, spaceGrad_neg, neg_inj] at hg'; exact hg'
  · intro v
    have hv := hh' v
    rw [spaceHessian_neg, spaceHessian_neg, neg_apply, neg_apply, inner_neg_left,
      inner_neg_left] at hv
    linarith
  · rw [timeDeriv_neg, timeDeriv_neg, neg_inj] at ht'; exact ht'

private lemma gradient_add_of_contDiffAt {f g : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ∇ (f + g) x = ∇ f x + ∇ g x := by
  have hdf : HasFDerivAt f ((InnerProductSpace.toDual ℝ Plane) (∇ f x)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp
      ((hf.differentiableAt (by decide)).hasGradientAt))
  have hdg : HasFDerivAt g ((InnerProductSpace.toDual ℝ Plane) (∇ g x)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp
      ((hg.differentiableAt (by decide)).hasGradientAt))
  have hsum : HasFDerivAt (f + g)
      ((InnerProductSpace.toDual ℝ Plane) (∇ f x + ∇ g x)) x := by
    simpa [map_add] using hdf.add hdg
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

private lemma hessianOperator_add_of_contDiffAt {f g : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    TauCeti.hessianOperator (f + g) x =
      TauCeti.hessianOperator f x + TauCeti.hessianOperator g x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hev : ∇ (f + g) =ᶠ[𝓝 x] ∇ f + ∇ g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hyf hyg
    exact gradient_add_of_contDiffAt hyf hyg
  have hf1 : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (by decide)).differentiableAt one_ne_zero
  have hg1 : DifferentiableAt ℝ (∇ g) x :=
    (hg.gradient_right (by decide)).differentiableAt one_ne_zero
  rw [hev.fderiv_eq, fderiv_add hf1 hg1]

end PlanarCalculusHelpers

/-! ### Counterexample 1: Equal-Exponent Boundary Case ($p = q$, $a > 0$) -/

section EqualExponentsCounterexample

private def errU₁ (z : Plane × ℝ) : ℝ := ‖z.1‖ ^ 2 + 8 * z.2
private def errPhi₁ (z : Plane × ℝ) : ℝ := ‖z.1‖ ^ 2 + 8 * z.2 + ‖z.1‖ ^ 4 + (z.2 - 1) ^ 2

private lemma errU₁_contDiff : ContDiff ℝ ⊤ errU₁ := by
  have hnorm2 : ContDiff ℝ ⊤ (fun z : Plane × ℝ ↦ ‖z.1‖ ^ 2) := by
    have heq : (fun z : Plane × ℝ ↦ ‖z.1‖ ^ 2) = fun z ↦ ⟪z.1, z.1⟫_ℝ := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact contDiff_fst.inner ℝ contDiff_fst
  exact hnorm2.add (contDiff_const.mul contDiff_snd)

private lemma errPhi₁_contDiff : ContDiff ℝ ⊤ errPhi₁ := by
  have hquart : ContDiff ℝ ⊤ (fun z : Plane × ℝ ↦ ‖z.1‖ ^ 4) := by
    have heq : (fun z : Plane × ℝ ↦ ‖z.1‖ ^ 4) = fun z ↦ ⟪z.1, z.1⟫_ℝ ^ 2 := by
      ext z; rw [real_inner_self_eq_norm_sq]; ring
    rw [heq]; exact (contDiff_fst.inner ℝ contDiff_fst).pow 2
  exact (errU₁_contDiff.add hquart).add ((contDiff_snd.sub contDiff_const).pow 2)

private lemma errU₁_spaceGrad (x : Plane) (t : ℝ) :
    spaceGrad errU₁ x t = (2 : ℝ) • x := by
  rw [spaceGrad_def, spaceSlice_eq]
  have hfderiv : HasFDerivAt (fun y : Plane ↦ errU₁ (y, t))
      ((InnerProductSpace.toDual ℝ Plane) ((2 : ℝ) • x)) x := by
    have hin : HasFDerivAt (fun y : Plane ↦ ⟪y, y⟫_ℝ) (2 • innerSL ℝ x) x := by
      refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
        innerSL_apply_apply, nsmul_eq_mul]
      rw [real_inner_comm v x]; ring
    have heq : (fun y : Plane ↦ errU₁ (y, t)) = fun y ↦ ⟪y, y⟫_ℝ + 8 * t := by
      ext y; simp [errU₁]
    rw [heq]
    refine (hin.add_const (8 * t)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient

private lemma errU₁_spaceHessian (x : Plane) (t : ℝ) :
    spaceHessian errU₁ x t = (2 : ℝ) • ContinuousLinearMap.id ℝ Plane := by
  rw [spaceHessian_def, ← TauCeti.fderiv_gradient]
  have hg : ∇ (spaceSlice errU₁ t) = fun y : Plane ↦ (2 : ℝ) • y := by
    funext y; rw [← spaceGrad_def, errU₁_spaceGrad]
  rw [hg]
  exact ((hasFDerivAt_id x).const_smul (2 : ℝ)).fderiv

private lemma errU₁_hessian_quad (x v : Plane) (t : ℝ) :
    ⟪spaceHessian errU₁ x t v, v⟫_ℝ = 2 * ‖v‖ ^ 2 := by
  rw [errU₁_spaceHessian, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

private lemma errU₁_spaceLaplacian (x : Plane) (t : ℝ) : spaceLaplacian errU₁ x t = 4 := by
  rw [planar_spaceLaplacian_eq_sum]
  simp_rw [errU₁_hessian_quad, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one,
    one_pow, mul_one]
  norm_num

private lemma errU₁_timeDeriv (x : Plane) (t : ℝ) : timeDeriv errU₁ x t = 8 := by
  rw [timeDeriv_def, timeSlice_eq]
  have hd : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + 8 * s) 8 t := by
    simpa using ((hasDerivAt_id t).const_mul 8).const_add (‖x‖ ^ 2)
  exact hd.deriv

private lemma errPhi₁_spaceGrad_zero : spaceGrad errPhi₁ 0 1 = 0 := by
  rw [spaceGrad_def]
  have heq : spaceSlice errPhi₁ 1 =
      (spaceSlice errU₁ 1) + (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) := by
    ext y; simp [spaceSlice_def, errPhi₁, errU₁]
  have h1 : ContDiffAt ℝ 2 (spaceSlice errU₁ 1) 0 := by
    rw [spaceSlice_eq]
    exact (errU₁_contDiff.of_le le_top).contDiffAt.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) 0 := by
    have hq : ContDiff ℝ ∞ (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) :=
      contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
    exact (hq.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  rw [heq, gradient_add_of_contDiffAt h1 h2, ← spaceGrad_def, errU₁_spaceGrad,
    gradient_const_mul_quarticNorm_sub]
  simp

private lemma errPhi₁_spaceHessian_zero :
    spaceHessian errPhi₁ 0 1 = (2 : ℝ) • ContinuousLinearMap.id ℝ Plane := by
  rw [spaceHessian_def]
  have heq : spaceSlice errPhi₁ 1 =
      (spaceSlice errU₁ 1) + (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) := by
    ext y; simp [spaceSlice_def, errPhi₁, errU₁]
  have h1 : ContDiffAt ℝ 2 (spaceSlice errU₁ 1) 0 := by
    rw [spaceSlice_eq]
    exact (errU₁_contDiff.of_le le_top).contDiffAt.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) 0 := by
    have hq : ContDiff ℝ ∞ (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) :=
      contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
    exact (hq.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  rw [heq, hessianOperator_add_of_contDiffAt h1 h2, ← spaceHessian_def, errU₁_spaceHessian,
    hessianOperator_const_mul_quarticNorm_sub_self, add_zero]

private lemma errPhi₁_spaceLaplacian_zero : spaceLaplacian errPhi₁ 0 1 = 4 := by
  rw [planar_spaceLaplacian_eq_sum, errPhi₁_spaceHessian_zero]
  simp_rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one,
    one_pow, mul_one]
  norm_num

private lemma errPhi₁_timeDeriv_zero : timeDeriv errPhi₁ 0 1 = 8 := by
  rw [timeDeriv_def, timeSlice_eq]
  have heq : (fun s : ℝ ↦ errPhi₁ (0, s)) = fun s ↦ 8 * s + (s - 1) ^ 2 := by
    ext s; simp [errPhi₁]
  have hd : HasDerivAt (fun s : ℝ ↦ 8 * s + (s - 1) ^ 2) 8 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (8 : ℝ) * s) 8 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (8 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * ((1 : ℝ) - 1) ^ 1 * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2
    have hsum : HasDerivAt (fun s : ℝ ↦ 8 * s + (s - 1) ^ 2)
        (8 + 2 * ((1 : ℝ) - 1) ^ 1 * 1) 1 := h1.add h2
    convert hsum using 1; ring
  rw [heq]; exact hd.deriv

private lemma errU₁_isReducedSolution :
    IsReducedParabolicDoublePhaseViscositySolution errOmega 2 2 2 (fun _ ↦ 1) errU₁ := by
  have hu_cont : ContinuousOn errU₁ (spaceTimeCylinder errOmega 2) :=
    errU₁_contDiff.continuous.continuousOn
  rw [isReducedParabolicDoublePhaseViscositySolution_def]
  refine ⟨hu_cont, ?_, ?_⟩
  · intro x t hxt φ hφ htouch
    obtain ⟨_, hhess, htd⟩ := touchesFromBelow_semijet_and_timeDeriv
      Metric.isOpen_ball errU₁_contDiff hφ hxt htouch
    rw [htd, errU₁_timeDeriv]
    have hlap : spaceLaplacian φ x t ≤ 4 := by
      rw [planar_spaceLaplacian_eq_sum, ← errU₁_spaceLaplacian x t, planar_spaceLaplacian_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ hhess _
    refine ⟨fun _ ↦ ?_, fun _ _ ↦ by norm_num⟩
    have hgrad1 : spaceGrad (fun _ : Plane × ℝ ↦ (1 : ℝ)) x t = 0 := by
      rw [spaceGrad_def, spaceSlice_eq]; simp [gradient]
    rw [parabolicDoublePhaseRHS_def, hgrad1]
    simp only [sub_self, zero_mul, zero_add, Real.rpow_zero, mul_one, inner_zero_left]
    linarith
  · intro x t hxt φ hφ htouch
    obtain ⟨_, hhess, htd⟩ := touchesFromAbove_semijet_and_timeDeriv
      Metric.isOpen_ball errU₁_contDiff hφ hxt htouch
    rw [htd, errU₁_timeDeriv]
    have hlap : 4 ≤ spaceLaplacian φ x t := by
      rw [planar_spaceLaplacian_eq_sum, ← errU₁_spaceLaplacian x t, planar_spaceLaplacian_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ hhess _
    refine ⟨fun _ ↦ ?_, fun _ hhess0 ↦ ?_⟩
    · have hgrad1 : spaceGrad (fun _ : Plane × ℝ ↦ (1 : ℝ)) x t = 0 := by
        rw [spaceGrad_def, spaceSlice_eq]; simp [gradient]
      rw [parabolicDoublePhaseRHS_def, hgrad1]
      simp only [sub_self, zero_mul, zero_add, Real.rpow_zero, mul_one, inner_zero_left]
      linarith
    · exfalso
      have hv := hhess (EuclideanSpace.single 0 1)
      rw [hhess0, errU₁_hessian_quad, zero_apply, inner_zero_left, PiLp.norm_single] at hv
      norm_num at hv

/-- Counterexample demonstrating that Definition 4.1,
Lemma 4.2, and Theorem 1.4 fail at $p = q$ when
$a(x, t) > 0$ under standard Lean axioms: on the open, connected, bounded planar ball
$B_1(0) \times (0, 2) \subset \mathbb{R}^2 \times \mathbb{R}$ ($N = 2$) with $p = q = 2$ and
$a \equiv 1$, the smooth function $u(x, t) = \|x\|^2 + 8t$ satisfies the reduced viscosity
characterization, the repaired $(1 + a)$-scaled viscosity characterization, and the parabolic
asymptotic mean value property, while violating the unscaled $\nabla_x \phi = 0$ condition in
literal Definition 4.1 at $(0, 1)$. -/
theorem parabolic_equalExponents_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let T : ℝ := 2
    let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ ‖z.1‖ ^ 2 + 8 * z.2
    let a : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun _ ↦ 1
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ 0 < T ∧
    ((0, (1 : ℝ)) ∈ spaceTimeCylinder Ω T) ∧
    (∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z) ∧
    ContDiffOn ℝ 2 a (spaceTimeCylinder Ω T) ∧
    ContDiffOn ℝ 2 u (spaceTimeCylinder Ω T) ∧
    IsReducedParabolicDoublePhaseViscositySolution Ω T 2 2 a u ∧
    IsRepairedParabolicDoublePhaseViscositySolution Ω T 2 2 a u ∧
    SatisfiesParabolicAMVP Ω T 2 2 a u ∧
    ¬ IsParabolicDoublePhaseViscositySolution Ω T 2 2 a u ∧
    ¬ (IsParabolicDoublePhaseViscositySolution Ω T 2 2 a u ↔
      IsReducedParabolicDoublePhaseViscositySolution Ω T 2 2 a u) ∧
    ¬ (IsParabolicDoublePhaseViscositySolution Ω T 2 2 a u ↔
      SatisfiesParabolicAMVP Ω T 2 2 a u) := by
  have hOm : IsOpen errOmega := Metric.isOpen_ball
  have hOm_conn : IsConnected errOmega :=
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : Plane) 1).isPreconnected⟩
  have hOm_bdd : Bornology.IsBounded errOmega := Metric.isBounded_ball
  have hT : (0 : ℝ) < 2 := by norm_num
  have hz0 : ((0 : Plane), (1 : ℝ)) ∈ spaceTimeCylinder errOmega 2 := by
    rw [spaceTimeCylinder_def]
    exact ⟨Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
  have ha_nonneg : ∀ z ∈ spaceTimeCylinder errOmega 2, 0 ≤ (1 : ℝ) := fun _ _ ↦ zero_le_one
  have hgrad_zero : (fun z : Plane × ℝ ↦ spaceGrad (fun _ : Plane × ℝ ↦ (1 : ℝ)) z.1 z.2) =
      fun _ ↦ 0 := funext fun z ↦ by rw [spaceGrad_def, spaceSlice_eq]; simp [gradient]
  have ha_grad_cont : ContinuousOn
      (fun z : Plane × ℝ ↦ spaceGrad (fun _ : Plane × ℝ ↦ (1 : ℝ)) z.1 z.2)
      (spaceTimeCylinder errOmega 2) := by
    rw [hgrad_zero]; exact continuousOn_const
  have hu_cont : ContinuousOn errU₁ (spaceTimeCylinder errOmega 2) :=
    errU₁_contDiff.continuous.continuousOn
  have hred := errU₁_isReducedSolution
  have hrep : IsRepairedParabolicDoublePhaseViscositySolution errOmega 2 2 2 (fun _ ↦ 1) errU₁ :=
    (isRepairedParabolicDoublePhaseViscositySolution_iff_reduced hOm (by norm_num) le_rfl
      ha_nonneg continuousOn_const ha_grad_cont errU₁).mpr hred
  have hamvp : SatisfiesParabolicAMVP errOmega 2 2 2 (fun _ ↦ 1) errU₁ :=
    (isReducedParabolicDoublePhaseViscositySolution_iff_amvp (by omega) hOm (by norm_num) le_rfl
      ha_nonneg hu_cont).mp hred
  have hnot_visc : ¬ IsParabolicDoublePhaseViscositySolution errOmega 2 2 2 (fun _ ↦ 1) errU₁ := by
    intro hvisc
    rw [isParabolicDoublePhaseViscositySolution_def,
      isParabolicDoublePhaseViscositySubsolution_def] at hvisc
    have hphi_cd : ContDiffOn ℝ 2 errPhi₁ (spaceTimeCylinder errOmega 2) :=
      errPhi₁_contDiff.contDiffOn.of_le le_top
    have htouch : TauCeti.PDE.StrictTouchesFromAboveOn
        (spaceTimeCylinder errOmega 2) errU₁ errPhi₁ (0, 1) := by
      rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
      refine ⟨hz0, by simp [errU₁, errPhi₁], ?_⟩
      refine Filter.Eventually.of_forall fun z hzne ↦ ?_
      have hpos : 0 < ‖z.1‖ ^ 4 + (z.2 - 1) ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : ‖z.1‖ ^ 4 ≤ 0 := by linarith [sq_nonneg (z.2 - 1)]
        have h2 : (z.2 - 1) ^ 2 ≤ 0 := by linarith [pow_nonneg (norm_nonneg z.1) 4]
        have hsq2 : (‖z.1‖ ^ 2) ^ 2 ≤ 0 := by nlinarith
        have hz1 : z.1 = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp
            (le_antisymm hsq2 (sq_nonneg _))))
        have hz2 : z.2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))
        exact hzne (Prod.ext hz1 hz2)
      dsimp only [errU₁, errPhi₁]; linarith
    have hineq := hvisc.2.2 0 1 hz0 errPhi₁ hphi_cd htouch
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd errPhi₁_spaceGrad_zero h),
      errPhi₁_spaceHessian_zero, sub_self] at hineq
    have hzero : (0 : ℝ) • ((2 : ℝ) • ContinuousLinearMap.id ℝ Plane) = 0 := by
      ext v; simp
    rw [hzero, TauCeti.PDE.symmMaxEigenvalue_zero, zero_add, errPhi₁_spaceLaplacian_zero,
      errPhi₁_timeDeriv_zero] at hineq
    norm_num at hineq
  have hnot_iff_red : ¬ (IsParabolicDoublePhaseViscositySolution errOmega 2 2 2 (fun _ ↦ 1) errU₁ ↔
      IsReducedParabolicDoublePhaseViscositySolution errOmega 2 2 2 (fun _ ↦ 1) errU₁) :=
    fun hiff ↦ hnot_visc (hiff.mpr hred)
  have hnot_iff_amvp : ¬ (IsParabolicDoublePhaseViscositySolution errOmega 2 2 2 (fun _ ↦ 1) errU₁ ↔
      SatisfiesParabolicAMVP errOmega 2 2 2 (fun _ ↦ 1) errU₁) :=
    fun hiff ↦ hnot_visc (hiff.mpr hamvp)
  exact ⟨hOm, hOm_conn, hOm_bdd, hT, hz0, ha_nonneg, contDiffOn_const,
    errU₁_contDiff.contDiffOn.of_le le_top, hred, hrep, hamvp, hnot_visc, hnot_iff_red,
    hnot_iff_amvp⟩

end EqualExponentsCounterexample

/-! ### Counterexample 2: Unreduced Stationary-Gradient Parabolic AMVP -/

section UnreducedAMVPCounterexample

private def errU₂ (z : Plane × ℝ) : ℝ := z.1 0 ^ 2 + 6 * z.2
private def errPhi₂ (z : Plane × ℝ) : ℝ := z.1 0 ^ 2 + 6 * z.2 + ‖z.1‖ ^ 4 + (z.2 - 1) ^ 2

private lemma errU₂_contDiff : ContDiff ℝ ⊤ errU₂ :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ Plane ℝ)).contDiff.pow 2).add
    (contDiff_const.mul contDiff_snd)

private lemma errPhi₂_contDiff : ContDiff ℝ ⊤ errPhi₂ := by
  have hquart : ContDiff ℝ ⊤ (fun z : Plane × ℝ ↦ ‖z.1‖ ^ 4) := by
    have heq : (fun z : Plane × ℝ ↦ ‖z.1‖ ^ 4) = fun z ↦ ⟪z.1, z.1⟫_ℝ ^ 2 := by
      ext z; rw [real_inner_self_eq_norm_sq]; ring
    rw [heq]; exact (contDiff_fst.inner ℝ contDiff_fst).pow 2
  exact (errU₂_contDiff.add hquart).add ((contDiff_snd.sub contDiff_const).pow 2)

private lemma errU₂_spaceGrad (x : Plane) (t : ℝ) :
    spaceGrad errU₂ x t = (2 * x 0) • EuclideanSpace.single 0 1 := by
  rw [spaceGrad_def, spaceSlice_eq]
  let proj0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
  have hsq : HasFDerivAt (fun y : Plane ↦ proj0 y ^ 2)
      (((2 : ℕ) • proj0 x ^ (2 - 1)) • proj0) x :=
    proj0.hasFDerivAt.pow 2
  have heq : (fun y : Plane ↦ errU₂ (y, t)) = fun y ↦ proj0 y ^ 2 + 6 * t := by
    ext y; simp [errU₂, proj0]
  rw [heq]
  have hfderiv : HasFDerivAt (fun y : Plane ↦ proj0 y ^ 2 + 6 * t)
      ((InnerProductSpace.toDual ℝ Plane) ((2 * x 0) • EuclideanSpace.single 0 1)) x := by
    refine (hsq.add_const (6 * t)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [proj0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient

private lemma errU₂_spaceHessian (x : Plane) (t : ℝ) :
    spaceHessian errU₂ x t =
      ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)) := by
  rw [spaceHessian_def, ← TauCeti.fderiv_gradient]
  let proj0 : Plane →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toContinuousLinearMap
  have hg : ∇ (spaceSlice errU₂ t) =
      fun y : Plane ↦ (((2 : ℝ) • proj0) y) • EuclideanSpace.single 0 (1 : ℝ) := by
    funext y; rw [← spaceGrad_def, errU₂_spaceGrad]; rfl
  rw [hg]
  have hlin : HasFDerivAt ((2 : ℝ) • proj0) ((2 : ℝ) • proj0) x := ((2 : ℝ) • proj0).hasFDerivAt
  have hfderiv : HasFDerivAt
      (fun y : Plane ↦ (((2 : ℝ) • proj0) y) • (EuclideanSpace.single 0 (1 : ℝ) : Plane))
      (((2 : ℝ) • proj0).smulRight (EuclideanSpace.single 0 (1 : ℝ))) x :=
    hlin.smul_const (EuclideanSpace.single 0 (1 : ℝ))
  exact hfderiv.fderiv

private lemma errU₂_hessian_quad (x v : Plane) (t : ℝ) :
    ⟪spaceHessian errU₂ x t v, v⟫_ℝ = 2 * v 0 ^ 2 := by
  rw [errU₂_spaceHessian, ContinuousLinearMap.smulRight_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul,
    real_inner_smul_left, EuclideanSpace.inner_single_left]
  change 2 * v 0 * (starRingEnd ℝ 1 * v 0) = 2 * v 0 ^ 2
  simp only [map_one, one_mul]
  ring

private lemma errU₂_spaceLaplacian (x : Plane) (t : ℝ) : spaceLaplacian errU₂ x t = 2 := by
  rw [planar_spaceLaplacian_eq_sum]
  simp_rw [errU₂_hessian_quad, Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply]

private lemma errU₂_timeDeriv (x : Plane) (t : ℝ) : timeDeriv errU₂ x t = 6 := by
  rw [timeDeriv_def, timeSlice_eq]
  have hd : HasDerivAt (fun s : ℝ ↦ x 0 ^ 2 + 6 * s) 6 t := by
    simpa using ((hasDerivAt_id t).const_mul 6).const_add (x 0 ^ 2)
  exact hd.deriv

private lemma errPhi₂_spaceGrad_zero : spaceGrad errPhi₂ 0 1 = 0 := by
  rw [spaceGrad_def]
  have heq : spaceSlice errPhi₂ 1 =
      (spaceSlice errU₂ 1) + (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) := by
    ext y; simp [spaceSlice_def, errPhi₂, errU₂]
  have h1 : ContDiffAt ℝ 2 (spaceSlice errU₂ 1) 0 := by
    rw [spaceSlice_eq]
    exact (errU₂_contDiff.of_le le_top).contDiffAt.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) 0 := by
    have hq : ContDiff ℝ ∞ (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) :=
      contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
    exact (hq.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  rw [heq, gradient_add_of_contDiffAt h1 h2, ← spaceGrad_def, errU₂_spaceGrad,
    gradient_const_mul_quarticNorm_sub]
  simp

private lemma errPhi₂_spaceHessian_zero :
    spaceHessian errPhi₂ 0 1 = spaceHessian errU₂ 0 1 := by
  rw [spaceHessian_def]
  have heq : spaceSlice errPhi₂ 1 =
      (spaceSlice errU₂ 1) + (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) := by
    ext y; simp [spaceSlice_def, errPhi₂, errU₂]
  have h1 : ContDiffAt ℝ 2 (spaceSlice errU₂ 1) 0 := by
    rw [spaceSlice_eq]
    exact (errU₂_contDiff.of_le le_top).contDiffAt.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) 0 := by
    have hq : ContDiff ℝ ∞ (fun y : Plane ↦ (1 : ℝ) * ‖y - 0‖ ^ 4) :=
      contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
    exact (hq.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  rw [heq, hessianOperator_add_of_contDiffAt h1 h2, ← spaceHessian_def,
    hessianOperator_const_mul_quarticNorm_sub_self, add_zero]

private lemma errPhi₂_spaceLaplacian_zero : spaceLaplacian errPhi₂ 0 1 = 2 := by
  rw [planar_spaceLaplacian_eq_sum, errPhi₂_spaceHessian_zero, ← planar_spaceLaplacian_eq_sum,
    errU₂_spaceLaplacian]

private lemma errPhi₂_timeDeriv_zero : timeDeriv errPhi₂ 0 1 = 6 := by
  rw [timeDeriv_def, timeSlice_eq]
  have heq : (fun s : ℝ ↦ errPhi₂ (0, s)) = fun s ↦ 6 * s + (s - 1) ^ 2 := by
    ext s; simp [errPhi₂]
  have hd : HasDerivAt (fun s : ℝ ↦ 6 * s + (s - 1) ^ 2) 6 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (6 : ℝ) * s) 6 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (6 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * ((1 : ℝ) - 1) ^ 1 * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2
    have hsum : HasDerivAt (fun s : ℝ ↦ 6 * s + (s - 1) ^ 2)
        (6 + 2 * ((1 : ℝ) - 1) ^ 1 * 1) 1 := h1.add h2
    convert hsum using 1; ring
  rw [heq]; exact hd.deriv

private lemma errU₂_isNormalizedPLaplaceSolution :
    IsNormalizedParabolicPLaplaceViscositySolution errOmega 2 4 errU₂ := by
  have hu_cont : ContinuousOn errU₂ (spaceTimeCylinder errOmega 2) :=
    errU₂_contDiff.continuous.continuousOn
  rw [isNormalizedParabolicPLaplaceViscositySolution_def]
  refine ⟨⟨hu_cont, ?_⟩, ⟨hu_cont, ?_⟩⟩
  · intro x t hxt φ hφ htouch
    obtain ⟨_, hhess, htd⟩ := touchesFromBelow_semijet_and_timeDeriv
      Metric.isOpen_ball errU₂_contDiff hφ hxt htouch
    rw [htd, errU₂_timeDeriv]
    have hlap : spaceLaplacian φ x t ≤ 2 := by
      rw [planar_spaceLaplacian_eq_sum, ← errU₂_spaceLaplacian x t, planar_spaceLaplacian_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ hhess _
    by_cases hg : spaceGrad φ x t ≠ 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg hn), normalizedParabolicPLaplaceRHS_def]
      set e : Plane := ‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
      have hinf_eq : spaceNormalizedInfLaplacian φ x t = ⟪spaceHessian φ x t e, e⟫_ℝ := by
        rw [spaceNormalizedInfLaplacian_def, EllipticPDE.normalizedInfinityLaplacian_def,
          TauCeti.PDE.infinityLaplacian_def, div_eq_inv_mul, ← spaceGrad_def, ← spaceHessian_def]
        simp only [e, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [norm_ne_zero_iff.mpr hg]
      have he0 : e 0 ^ 2 ≤ 1 := by
        have h1 : |e 0| ≤ ‖e‖ := PiLp.norm_apply_le e 0
        rw [he] at h1
        have hsq : |e 0| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (e 0)]
        simpa [sq_abs] using hsq
      have hinf_le : spaceNormalizedInfLaplacian φ x t ≤ 2 := by
        rw [hinf_eq]
        have h2 := hhess e
        rw [errU₂_hessian_quad] at h2
        linarith
      linarith
    · push Not at hg
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)]
      let e₁ : Plane := EuclideanSpace.single 1 1
      have he₁ : ‖e₁‖ = 1 := by simp [e₁]
      have hmin : TauCeti.PDE.symmMinEigenvalue (((4 : ℝ) - 2) • spaceHessian φ x t) ≤ 0 := by
        calc TauCeti.PDE.symmMinEigenvalue (((4 : ℝ) - 2) • spaceHessian φ x t)
            ≤ ⟪(((4 : ℝ) - 2) • spaceHessian φ x t) e₁, e₁⟫_ℝ :=
              TauCeti.PDE.symmMinEigenvalue_le_inner_of_mem_sphere _
                (mem_sphere_zero_iff_norm.mpr he₁)
          _ = 2 * ⟪spaceHessian φ x t e₁, e₁⟫_ℝ := by
            rw [smul_apply, real_inner_smul_left]; ring
          _ ≤ 2 * (2 * e₁ 0 ^ 2) := by linarith [hhess e₁, errU₂_hessian_quad x e₁ t]
          _ = 0 := by simp [e₁]
      linarith
  · intro x t hxt φ hφ htouch
    obtain ⟨hgrad, hhess, htd⟩ := touchesFromAbove_semijet_and_timeDeriv
      Metric.isOpen_ball errU₂_contDiff hφ hxt htouch
    rw [htd, errU₂_timeDeriv]
    have hlap : 2 ≤ spaceLaplacian φ x t := by
      rw [planar_spaceLaplacian_eq_sum, ← errU₂_spaceLaplacian x t, planar_spaceLaplacian_eq_sum]
      exact Finset.sum_le_sum fun i _ ↦ hhess _
    by_cases hg : spaceGrad φ x t ≠ 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg hn), normalizedParabolicPLaplaceRHS_def]
      have hgrad_u : spaceGrad φ x t = (2 * x 0) • EuclideanSpace.single 0 1 := by
        rw [hgrad, errU₂_spaceGrad]
      have hx0 : 2 * x 0 ≠ 0 := by
        intro h0; apply hg; rw [hgrad_u, h0, zero_smul]
      set e : Plane := ‖spaceGrad φ x t‖⁻¹ • spaceGrad φ x t
      have hinf_eq : spaceNormalizedInfLaplacian φ x t = ⟪spaceHessian φ x t e, e⟫_ℝ := by
        rw [spaceNormalizedInfLaplacian_def, EllipticPDE.normalizedInfinityLaplacian_def,
          TauCeti.PDE.infinityLaplacian_def, div_eq_inv_mul, ← spaceGrad_def, ← spaceHessian_def]
        simp only [e, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [norm_ne_zero_iff.mpr hg]
      have he0 : e 0 ^ 2 = 1 := by
        have he_eval : e 0 = |2 * x 0|⁻¹ * (2 * x 0) := by
          have hnorm : ‖spaceGrad φ x t‖ = |2 * x 0| := by
            rw [hgrad_u, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
          have h1 : e 0 = ‖spaceGrad φ x t‖⁻¹ * ((2 * x 0) * (1 : ℝ)) := by
            simp [e, hgrad_u]
          rw [h1, hnorm, mul_one]
        rw [he_eval, mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hx0)]
      have hinf_ge : 2 ≤ spaceNormalizedInfLaplacian φ x t := by
        rw [hinf_eq]
        have h2 := hhess e
        rw [errU₂_hessian_quad, he0, mul_one] at h2
        exact h2
      linarith
    · push Not at hg
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)]
      let e₀ : Plane := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hmax : 4 ≤ TauCeti.PDE.symmMaxEigenvalue (((4 : ℝ) - 2) • spaceHessian φ x t) := by
        have h1 : (4 : ℝ) = 2 * (2 * e₀ 0 ^ 2) := by simp [e₀]; norm_num
        calc (4 : ℝ) = 2 * (2 * e₀ 0 ^ 2) := h1
          _ ≤ 2 * ⟪spaceHessian φ x t e₀, e₀⟫_ℝ := by linarith [hhess e₀, errU₂_hessian_quad x e₀ t]
          _ = ⟪(((4 : ℝ) - 2) • spaceHessian φ x t) e₀, e₀⟫_ℝ := by
            rw [smul_apply, real_inner_smul_left]; ring
          _ ≤ TauCeti.PDE.symmMaxEigenvalue (((4 : ℝ) - 2) • spaceHessian φ x t) :=
            TauCeti.PDE.inner_le_symmMaxEigenvalue_of_mem_sphere _
              (mem_sphere_zero_iff_norm.mpr he₀)
      linarith

private lemma errU₂_isDoublePhaseSolution_of_zero {q : ℝ} :
    IsParabolicDoublePhaseViscositySolution errOmega 2 4 q (fun _ ↦ 0) errU₂ := by
  have hsol := errU₂_isNormalizedPLaplaceSolution
  rw [isNormalizedParabolicPLaplaceViscositySolution_def] at hsol
  rw [isParabolicDoublePhaseViscositySolution_def,
    isParabolicDoublePhaseViscositySupersolution_def,
    isParabolicDoublePhaseViscositySubsolution_def]
  have hgrad0 : ∀ x t, spaceGrad (fun _ : Plane × ℝ ↦ (0 : ℝ)) x t = 0 := fun x t ↦ by
    rw [spaceGrad_def, spaceSlice_eq]; simp [gradient]
  have hrhs : ∀ φ x t,
      parabolicDoublePhaseRHS 4 q 0 (spaceGrad (fun _ : Plane × ℝ ↦ (0 : ℝ)) x t) φ x t =
        normalizedParabolicPLaplaceRHS 4 φ x t := fun φ x t ↦ by
    rw [parabolicDoublePhaseRHS_def, normalizedParabolicPLaplaceRHS_def, hgrad0]
    simp
  simpa [hrhs] using hsol

private lemma setAverage_Icc_affine {a b c d : ℝ} (hab : a < b) :
    (⨍ s in Set.Icc a b, (c * s + d)) = c * ((a + b) / 2) + d := by
  rw [setAverage_eq, smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  have hint : (∫ s in a..b, (c * s + d)) = c * ((b ^ 2 - a ^ 2) / 2) + d * (b - a) := by
    have hadd : (∫ s in a..b, (c * s + d)) =
        (∫ s in a..b, c * s) + (∫ _ in a..b, d) :=
      intervalIntegral.integral_add
        ((continuous_const.mul continuous_id').intervalIntegrable _ _)
        intervalIntegrable_const
    have hftc : (∫ s in a..b, s) = (b ^ 2 - a ^ 2) / 2 :=
      _root_.integral_id
    rw [hadd, intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [hint, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hba]
  ring

private lemma setAverage_Icc_mono_err {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc a b) volume) (hg : IntegrableOn g (Set.Icc a b) volume)
    (hfg : ∀ s ∈ Set.Icc a b, f s ≤ g s) :
    (⨍ s in Set.Icc a b, f s) ≤ ⨍ s in Set.Icc a b, g s := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hvol_pos : 0 < volume.real (Set.Icc a b) := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg measurableSet_Icc hfg)
    (inv_nonneg.mpr hvol_pos.le)

private lemma errPhi₂_fails_unreduced_amvp {q : ℝ} (_hq : 4 ≤ q) :
    ¬ SatisfiesUnreducedParabolicAMVP errOmega 2 4 q (fun _ ↦ 0) errU₂ := by
  intro hunred
  rw [satisfiesUnreducedParabolicAMVP_def] at hunred
  have hz0 : ((0 : Plane), (1 : ℝ)) ∈ spaceTimeCylinder errOmega 2 := by
    rw [spaceTimeCylinder_def]
    exact ⟨Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
  have hphi_cd : ContDiffOn ℝ 2 errPhi₂ (spaceTimeCylinder errOmega 2) :=
    errPhi₂_contDiff.contDiffOn.of_le le_top
  have htouch : TauCeti.PDE.StrictTouchesFromAboveOn
      (spaceTimeCylinder errOmega 2) errU₂ errPhi₂ (0, 1) := by
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
    refine ⟨hz0, by simp [errU₂, errPhi₂], ?_⟩
    refine Filter.Eventually.of_forall fun z hzne ↦ ?_
    have hpos : 0 < ‖z.1‖ ^ 4 + (z.2 - 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : ‖z.1‖ ^ 4 ≤ 0 := by linarith [sq_nonneg (z.2 - 1)]
      have h2 : (z.2 - 1) ^ 2 ≤ 0 := by linarith [pow_nonneg (norm_nonneg z.1) 4]
      have hsq2 : (‖z.1‖ ^ 2) ^ 2 ≤ 0 := by nlinarith
      have hz1 : z.1 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp
          (le_antisymm hsq2 (sq_nonneg _))))
      have hz2 : z.2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))
      exact hzne (Prod.ext hz1 hz2)
    dsimp only [errU₂, errPhi₂]; linarith
  have hlag : ParabolicLagCondition 4 q 0 (spaceGrad errPhi₂ 0 1) 6 1 := by
    rw [parabolicLagCondition_def]
    refine ⟨by norm_num, zero_lt_one, ?_⟩
    norm_num
  obtain ⟨g, hg, hge⟩ := hunred.2 0 1 hz0 errPhi₂ hphi_cd htouch 6 1 hlag
  let remMean : ℝ → ℝ := fun ε ↦
    (⨍ s in Set.Icc (1 - ε ^ 2 / 6) 1,
      TauCeti.ballAverage volume ε (spaceSlice errPhi₂ s) 0) - 6 + ε ^ 2 / 4
  have hrem_o : remMean =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    have hb := parabolic_ballTimeAverage_asymptotic (N := 2) (by omega) (φ := errPhi₂)
      (x := 0) (t := 1) (A := 6) ((errPhi₂_contDiff.of_le le_top).contDiffAt) (by norm_num)
    refine hb.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    have hval : errPhi₂ (0, 1) = 6 := by simp [errPhi₂]
    dsimp only [remMean]
    rw [hval, errPhi₂_spaceLaplacian_zero, errPhi₂_timeDeriv_zero]
    ring
  have hgrad0 : spaceGrad (fun _ : Plane × ℝ ↦ (0 : ℝ)) 0 1 = 0 := by
    rw [spaceGrad_def, spaceSlice_eq]; simp [gradient]
  have h_upper : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      parabolicAMVPRHS 4 q 0 (spaceGrad (fun _ : Plane × ℝ ↦ (0 : ℝ)) 0 1)
        errPhi₂ 0 1 6 1 ε ≤
      -(1 / 6 : ℝ) * ε ^ 2 + (1 / 2 : ℝ) * ε ^ 4 + (2 / 3 : ℝ) * remMean ε := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with ε hεpos hε1
    have hε0 : 0 ≤ ε := le_of_lt hεpos
    have hεle1 : ε ≤ 1 := le_of_lt hε1.2
    have h_ab : 1 - ε ^ 2 / 6 < (1 : ℝ) := by nlinarith [sq_pos_of_pos hεpos]
    have hphi_cont : ContinuousOn errPhi₂
        (Metric.closedBall (0 : Plane) ε ×ˢ Set.Icc (1 - ε ^ 2 / 6) 1) :=
      errPhi₂_contDiff.continuous.continuousOn
    have hmax_le : ∀ s ∈ Set.Icc (1 - ε ^ 2 / 6) 1,
        ballMax (spaceSlice errPhi₂ s) 0 ε ≤ 6 * s + ε ^ 2 + 2 * ε ^ 4 := by
      intro s hs
      have hslice_cont : ContinuousOn (spaceSlice errPhi₂ s) (Metric.closedBall (0 : Plane) ε) :=
        (hphi_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y hy ↦ ⟨hy, hs⟩).congr fun y _ ↦ by rw [spaceSlice_def]; rfl
      have hmem := ballMaxPoint_mem hslice_cont hε0
      rw [← phi_ballMaxPoint_eq_ballMax hslice_cont hε0]
      set y := ballMaxPoint (spaceSlice errPhi₂ s) 0 ε
      have hy_norm : ‖y‖ ≤ ε := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hmem
      have hy0_sq : y 0 ^ 2 ≤ ε ^ 2 := by
        have h1 : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
        have h2 : |y 0| ≤ ε := h1.trans hy_norm
        have hsq : |y 0| ^ 2 ≤ ε ^ 2 := by nlinarith [abs_nonneg (y 0)]
        simpa [sq_abs] using hsq
      have hy4 : ‖y‖ ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ (norm_nonneg y) hy_norm 4
      have hs_sq : (s - 1) ^ 2 ≤ ε ^ 4 := by
        have hs1 : -(ε ^ 2 / 6) ≤ s - 1 := by linarith [hs.1]
        have hs2 : s - 1 ≤ 0 := by linarith [hs.2]
        have hsq : (s - 1) ^ 2 ≤ (ε ^ 2 / 6) ^ 2 := by nlinarith
        nlinarith [pow_nonneg hε0 4]
      rw [spaceSlice_def]
      dsimp only [errPhi₂]
      linarith
    have hmin_le : ∀ s ∈ Set.Icc (1 - ε ^ 2 / 6) 1,
        ballMin (spaceSlice errPhi₂ s) 0 ε ≤ 6 * s + ε ^ 4 := by
      intro s hs
      have hslice_cont : ContinuousOn (spaceSlice errPhi₂ s) (Metric.closedBall (0 : Plane) ε) :=
        (hphi_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y hy ↦ ⟨hy, hs⟩).congr fun y _ ↦ by rw [spaceSlice_def]; rfl
      have h0 := ballMin_le_of_mem_closedBall hslice_cont hε0 (Metric.mem_closedBall_self hε0)
      have hs_sq : (s - 1) ^ 2 ≤ ε ^ 4 := by
        have hs1 : -(ε ^ 2 / 6) ≤ s - 1 := by linarith [hs.1]
        have hs2 : s - 1 ≤ 0 := by linarith [hs.2]
        have hsq : (s - 1) ^ 2 ≤ (ε ^ 2 / 6) ^ 2 := by nlinarith
        nlinarith [pow_nonneg hε0 4]
      rw [spaceSlice_def] at h0
      have h0' : ballMin (spaceSlice errPhi₂ s) 0 ε ≤
          (0 : Plane) 0 ^ 2 + 6 * s + ‖(0 : Plane)‖ ^ 4 + (s - 1) ^ 2 := h0
      have h0simp : (0 : Plane) 0 ^ 2 + 6 * s + ‖(0 : Plane)‖ ^ 4 + (s - 1) ^ 2 =
          6 * s + (s - 1) ^ 2 := by simp
      rw [h0simp] at h0'
      linarith
    have hint_lhs := integrableOn_ballMax_add_ballMin_Icc hphi_cont hε0
    have hint_rhs : IntegrableOn (fun s : ℝ ↦ 12 * s + (ε ^ 2 + 3 * ε ^ 4))
        (Set.Icc (1 - ε ^ 2 / 6) 1) volume :=
      ((continuous_const.mul continuous_id').add continuous_const).continuousOn.integrableOn_Icc
    have havg_le := setAverage_Icc_mono_err h_ab hint_lhs hint_rhs fun s hs ↦ by
      linarith [hmax_le s hs, hmin_le s hs]
    rw [setAverage_Icc_affine h_ab] at havg_le
    have havg_ext : (⨍ s in Set.Icc (1 - ε ^ 2 / 6) 1,
        (ballMax (spaceSlice errPhi₂ s) 0 ε + ballMin (spaceSlice errPhi₂ s) 0 ε)) ≤
        12 + 3 * ε ^ 4 := by
      linarith
    have hshift0 : shiftDiffBallMean (spaceSlice errPhi₂ 1) 0 ε 0 = 0 := by
      rw [shiftDiffBallMean_def]; simp
    have hval0 : errPhi₂ (0, 1) = 6 := by simp [errPhi₂]
    have ha24 : alphaParam 2 4 = (1 / 3 : ℝ) := by rw [alphaParam_def]; norm_num
    have hb24 : betaParam 2 4 = (2 / 3 : ℝ) := by rw [betaParam_def]; norm_num
    have hM0 : doublePhaseWeight 4 q 0 (spaceGrad errPhi₂ 0 1) = 0 := by
      rw [doublePhaseWeight_def]; simp
    have hmean_eq :
        (⨍ s in Set.Icc (1 - ε ^ 2 / 6) 1, TauCeti.ballAverage volume ε (spaceSlice errPhi₂ s) 0) =
          6 - ε ^ 2 / 4 + remMean ε := by
      dsimp only [remMean]; ring
    rw [parabolicAMVPRHS_def, hgrad0, hshift0, hM0, hval0, ha24, hb24]
    simp only [Nat.cast_ofNat, zero_mul, add_zero, div_one, one_mul, mul_zero]
    rw [hmean_eq]
    linarith [havg_ext]
  have hquad_o : (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε ^ 4 + (2 / 3 : ℝ) * remMean ε + g ε) =o[𝓝[>] 0]
      fun ε ↦ ε ^ 2 := by
    have hε4 : (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε ^ 4) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (Real.sqrt_pos.mpr (by positivity :
        (0 : ℝ) < 2 * c))] with ε hεpos hεc
      have hε0 : 0 ≤ ε := le_of_lt hεpos
      have hsq : ε ^ 2 ≤ 2 * c := by
        calc ε ^ 2 ≤ (Real.sqrt (2 * c)) ^ 2 := by gcongr; exact le_of_lt hεc.2
          _ = 2 * c := Real.sq_sqrt (by positivity)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg ε)]
      calc (1 / 2 : ℝ) * ε ^ 4 = ((1 / 2 : ℝ) * ε ^ 2) * ε ^ 2 := by ring
        _ ≤ ((1 / 2 : ℝ) * (2 * c)) * ε ^ 2 := by gcongr
        _ = c * ε ^ 2 := by ring
    exact (hε4.add (hrem_o.const_mul_left (2 / 3 : ℝ))).add hg
  have htend : Tendsto
      (fun ε : ℝ ↦ ((1 / 2 : ℝ) * ε ^ 4 + (2 / 3 : ℝ) * remMean ε + g ε) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hquad_o.tendsto_div_nhds_zero
  have hev_lb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / 6 : ℝ) ≤ ((1 / 2 : ℝ) * ε ^ 4 + (2 / 3 : ℝ) * remMean ε + g ε) / ε ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, h_upper, hge] with ε hεpos hup h0
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hεpos
    rw [le_div_iff₀ hε2]
    linarith
  have hcontra : (1 / 6 : ℝ) ≤ 0 := ge_of_tendsto htend hev_lb
  norm_num at hcontra

/-- Counterexample demonstrating that omitting the $D^2_x \phi(x, t) = 0$ restriction at
stationary gradient points $\nabla_x \phi(x, t) = 0$ in `main.tex:544` breaks equivalence even
when $a \equiv 0$, under standard Lean axioms: on the open, connected, bounded planar ball
$B_1(0) \times (0, 2) \subset \mathbb{R}^2 \times \mathbb{R}$ ($N = 2$) with $p = 4$ (and both
$q = 4$, matching Corollary 4.7, and strict $q = 5 > p$, matching Theorem 1.4), the smooth
solution $u(x, t) = x_0^2 + 6t$ satisfies the viscosity solution equations and the reduced mean
value formulas while failing `SatisfiesUnreducedParabolicAMVP` at $(0, 1)$. -/
theorem parabolic_unreducedAMVP_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let T : ℝ := 2
    let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ z.1 0 ^ 2 + 6 * z.2
    let a : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun _ ↦ 0
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ 0 < T ∧
    ((0, (1 : ℝ)) ∈ spaceTimeCylinder Ω T) ∧
    ContDiffOn ℝ 2 u (spaceTimeCylinder Ω T) ∧
    IsNormalizedParabolicPLaplaceViscositySolution Ω T 4 u ∧
    SatisfiesNormalizedParabolicPLaplaceAMVP Ω T 4 u ∧
    ¬ SatisfiesUnreducedParabolicAMVP Ω T 4 4 a u ∧
    IsParabolicDoublePhaseViscositySolution Ω T 4 5 a u ∧
    SatisfiesParabolicAMVP Ω T 4 5 a u ∧
    ¬ SatisfiesUnreducedParabolicAMVP Ω T 4 5 a u ∧
    ¬ (IsParabolicDoublePhaseViscositySolution Ω T 4 5 a u ↔
      SatisfiesUnreducedParabolicAMVP Ω T 4 5 a u) := by
  have hOm : IsOpen errOmega := Metric.isOpen_ball
  have hOm_conn : IsConnected errOmega :=
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : Plane) 1).isPreconnected⟩
  have hOm_bdd : Bornology.IsBounded errOmega := Metric.isBounded_ball
  have hT : (0 : ℝ) < 2 := by norm_num
  have hz0 : ((0 : Plane), (1 : ℝ)) ∈ spaceTimeCylinder errOmega 2 := by
    rw [spaceTimeCylinder_def]
    exact ⟨Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
  have hu_cont : ContinuousOn errU₂ (spaceTimeCylinder errOmega 2) :=
    errU₂_contDiff.continuous.continuousOn
  have hplap := errU₂_isNormalizedPLaplaceSolution
  have hplap_amvp : SatisfiesNormalizedParabolicPLaplaceAMVP errOmega 2 4 errU₂ :=
    (isNormalizedParabolicPLaplaceViscositySolution_iff_amvp (by omega) hOm (by norm_num)
      hu_cont).mp hplap
  have hdp5 : IsParabolicDoublePhaseViscositySolution errOmega 2 4 5 (fun _ ↦ 0) errU₂ :=
    errU₂_isDoublePhaseSolution_of_zero
  have hgrad0 : (fun z : Plane × ℝ ↦ spaceGrad (fun _ : Plane × ℝ ↦ (0 : ℝ)) z.1 z.2) =
      fun _ ↦ 0 := funext fun z ↦ by rw [spaceGrad_def, spaceSlice_eq]; simp [gradient]
  have hdp5_amvp : SatisfiesParabolicAMVP errOmega 2 4 5 (fun _ ↦ 0) errU₂ :=
    (isParabolicDoublePhaseViscositySolution_iff_amvp (by omega) hOm (by norm_num) (by norm_num)
      (fun _ _ ↦ le_rfl) continuousOn_const (by rw [hgrad0]; exact continuousOn_const)
      hu_cont).mp hdp5
  have hfail5 : ¬ SatisfiesUnreducedParabolicAMVP errOmega 2 4 5 (fun _ ↦ 0) errU₂ :=
    errPhi₂_fails_unreduced_amvp (by norm_num)
  exact ⟨hOm, hOm_conn, hOm_bdd, hT, hz0, errU₂_contDiff.contDiffOn.of_le le_top, hplap,
    hplap_amvp, errPhi₂_fails_unreduced_amvp le_rfl, hdp5, hdp5_amvp, hfail5,
    fun hiff ↦ hfail5 (hiff.mp hdp5)⟩

end UnreducedAMVPCounterexample

end Papers.arxiv_2211_16003
