module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "V-shaped action
   functional with delay", arXiv:2206.06735v1, https://arxiv.org/abs/2206.06735, DOI:
   https://doi.org/10.1134/s1560354723510020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06735.FirstVariation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# Smooth Loop Variations and Critical Points of `A_θ` (Lemma 1)

Section 1 (Lemma 1, lines 86–96) and Section 2 (lines 270–318) of Urs Frauenfelder's *V-shaped
action functional with delay* (`arXiv:2206.06735v1`):

1. **Smooth loop variations via Riemannian exponential**:
   `exists_symplectizationCylinder_with_velocity`.
2. **Variational critical points and Lemma 1 (`\label{l1}`, `\eqref{crit0}`, `\eqref{crit}`,
   `\eqref{act}`)**:
   `IsCriticalPoint` (defined directly via directional derivatives along smooth curves in the loop
   space), `isCriticalPoint_iff_forall_firstVariation_eq_zero`,
   `isCriticalPoint_actionTheta_iff_eq`, `isCriticalPoint_actionTheta_iff`,
   `isCriticalPoint_actionTheta_iff_loopX`, `actionTheta_eq_of_isCriticalPoint`,
   `isCriticalPoint_actionTheta_iff_zero`, and `actionTheta_lt_one_of_isCriticalPoint`.

## Main declarations

- `Papers.arxiv_2206_06735.exists_symplectizationCylinder_with_velocity`.
- `Papers.arxiv_2206_06735.IsCriticalPoint`,
  `Papers.arxiv_2206_06735.isCriticalPoint_iff_forall_firstVariation_eq_zero`,
  `Papers.arxiv_2206_06735.isCriticalPoint_actionTheta_iff_eq`,
  `Papers.arxiv_2206_06735.isCriticalPoint_actionTheta_iff`,
  `Papers.arxiv_2206_06735.isCriticalPoint_actionTheta_iff_loopX`,
  `Papers.arxiv_2206_06735.actionTheta_eq_of_isCriticalPoint`,
  `Papers.arxiv_2206_06735.isCriticalPoint_actionTheta_iff_zero`,
  `Papers.arxiv_2206_06735.actionTheta_lt_one_of_isCriticalPoint`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Sections 1–2):
  - Lines 86–96, 270–294 (Lemma 1 `\label{l1}`, `\eqref{crit0}`, `\eqref{crit}`, `\eqref{act}`):
    `IsCriticalPoint`, `isCriticalPoint_iff_forall_firstVariation_eq_zero`,
    `isCriticalPoint_actionTheta_iff_eq`, `isCriticalPoint_actionTheta_iff`,
    `isCriticalPoint_actionTheta_iff_loopX`, `actionTheta_eq_of_isCriticalPoint`,
    `isCriticalPoint_actionTheta_iff_zero`, `actionTheta_lt_one_of_isCriticalPoint`.

## Formalization Notes

None (the intermediate display typo `-(1-\theta)\cdot r` on line 279 of `main.tex` in the proof
of Lemma 1 does not affect `\eqref{crit0}`, `\eqref{crit}`, or `\eqref{act}`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_06735

section VariationExistence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma heq_loopTangentVector_eqRec_apply {u v : SymplectizationLoop I M} (h : u = v)
    (η : LoopTangentVector I u) (t : AddCircle (1 : ℝ)) :
    HEq ((h ▸ η : LoopTangentVector I v) t) (η t) := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma heq_curveVelocity_congr_point {P : Type*} [TopologicalSpace P]
    [ChartedSpace (ModelProd ℝ H) P] {f : ℝ → P} {a b : ℝ} (hab : a = b) :
    HEq (Manifold.curveVelocity (𝓘(ℝ).prod I) f a)
      (Manifold.curveVelocity (𝓘(ℝ).prod I) f b) := by
  subst hab
  exact HEq.rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma heq_mfderiv_apply_congr {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace (ModelProd ℝ H) N] [TopologicalSpace N'] [ChartedSpace (ModelProd ℝ H) N']
    (f : N → N') {x y : N} (hxy : x = y) {u : TangentSpace (𝓘(ℝ).prod I) x}
    {v : TangentSpace (𝓘(ℝ).prod I) y} (huv : HEq u v) :
    HEq (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) f x u)
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) f y v) := by
  subst hxy
  cases huv
  exact HEq.rfl

/-- Given a symplectization loop $v$ and a loop tangent vector $\widehat{v} \in T_v \mathcal{L}$,
there exists a smooth symplectization cylinder $w$ satisfying $w_0 = v$ and
$\partial_s w_0 = \widehat{v}$. -/
theorem exists_symplectizationCylinder_with_velocity [I.Boundaryless]
    (v : SymplectizationLoop I M) (ξ : LoopTangentVector I v) :
    ∃ (w : SymplectizationCylinder I M) (hw : cylSlice w 0 = v),
      (hw ▸ cylPartialSField w 0) = ξ := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (n := (⊤ : ℕ∞))
    (IB := 𝓘(ℝ).prod I) (EB := ℝ × E) (B := ℝ × M) (F := ℝ × E)
    (E := fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ).prod I) p)
  let : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let toW : ℝ × M → WithMetric g := WithMetric.toWithMetric g
  let ofW : WithMetric g → ℝ × M := WithMetric.ofWithMetric
  let ξ_w : (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (toW (v t)) := fun t ↦
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) toW (v t) (ξ t)
  have hξ_w_smooth : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I).tangent ∞
      (fun t ↦ TotalSpace.mk' (ℝ × E) (toW (v t)) (ξ_w t)) := by
    have htan := ((WithMetric.contMDiff_toWithMetric (g := g) (k := ∞)).contMDiff_tangentMap
      le_rfl).comp ξ.contMDiff_toFun
    exact htan.congr fun _ ↦ rfl
  let F : ℝ × AddCircle (1 : ℝ) → TangentBundle (𝓘(ℝ).prod I) (WithMetric g) := fun p ↦
    TotalSpace.mk' (ℝ × E) (toW (v p.2)) (p.1 • ξ_w p.2)
  have hF_smooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I).tangent ∞ F :=
    (contMDiff_fst.smul_totalSpace (hξ_w_smooth.comp contMDiff_snd)).congr fun _ ↦ rfl
  let U : Set (ℝ × AddCircle (1 : ℝ)) :=
    F ⁻¹' {z : TangentBundle (𝓘(ℝ).prod I) (WithMetric g) |
      z.2 ∈ TauCeti.Manifold.expDomain (𝓘(ℝ).prod I) (WithMetric g) z.proj}
  have hU_open : IsOpen U :=
    (TauCeti.Manifold.isOpen_setOfPred_mem_expDomain (I := 𝓘(ℝ).prod I)
      (M := WithMetric g)).preimage hF_smooth.continuous
  have hU_sub : ({(0 : ℝ)} ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) ⊆ U := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, F, zero_smul]
    exact TauCeti.Manifold.zero_mem_expDomain _
  obtain ⟨V, W, hV_open, _, h0V, hunivW, hVW⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ hU_open hU_sub
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (Set.mem_singleton 0))
  let ψ : ℝ → ℝ := fun s ↦ (ε / 2) * Real.sin ((2 / ε) * s)
  have hψ_bound : ∀ s : ℝ, |ψ s| < ε := fun s ↦ by
    have hsin : |Real.sin ((2 / ε) * s)| ≤ 1 := Real.abs_sin_le_one _
    calc |ψ s| = (ε / 2) * |Real.sin ((2 / ε) * s)| := by
            rw [abs_mul, abs_of_pos (half_pos hε_pos)]
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hsin (half_pos hε_pos).le
      _ < ε := by linarith
  have hψ_mem : ∀ (s : ℝ) (t : AddCircle (1 : ℝ)),
      ψ s • ξ_w t ∈ TauCeti.Manifold.expDomain (𝓘(ℝ).prod I) (WithMetric g) (toW (v t)) :=
    fun s t ↦ hVW (a := (ψ s, t)) (Set.mem_prod.mpr
      ⟨hε_ball (Metric.mem_ball.mpr
        (show dist (ψ s, t).1 0 < ε by simpa [Real.dist_eq] using hψ_bound s)),
       hunivW (Set.mem_univ t)⟩)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  let G : ℝ × AddCircle (1 : ℝ) → TangentBundle (𝓘(ℝ).prod I) (WithMetric g) := fun p ↦
    TotalSpace.mk' (ℝ × E) (toW (v p.2)) (ψ p.1 • ξ_w p.2)
  have hG_smooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I).tangent ∞ G :=
    ((hψ_smooth.contMDiff.comp contMDiff_fst).smul_totalSpace
      (hξ_w_smooth.comp contMDiff_snd)).congr fun _ ↦ rfl
  let wFun : ℝ × AddCircle (1 : ℝ) → ℝ × M := fun p ↦
    ofW (TauCeti.Manifold.riemannianExp (𝓘(ℝ).prod I) (WithMetric g)
      (toW (v p.2)) (ψ p.1 • ξ_w p.2))
  have hw_smooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞ wFun := by
    have hexp : ContMDiffOn (𝓘(ℝ).prod I).tangent (𝓘(ℝ).prod I) ∞
        (fun z : TangentBundle (𝓘(ℝ).prod I) (WithMetric g) ↦
          TauCeti.Manifold.riemannianExp (𝓘(ℝ).prod I) (WithMetric g) z.proj z.2)
        {z | z.2 ∈ TauCeti.Manifold.expDomain (𝓘(ℝ).prod I) (WithMetric g) z.proj} :=
      TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle
    have hcomp : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞
        (ofW ∘ (fun z : TangentBundle (𝓘(ℝ).prod I) (WithMetric g) ↦
          TauCeti.Manifold.riemannianExp (𝓘(ℝ).prod I) (WithMetric g) z.proj z.2) ∘ G)
        Set.univ :=
      (WithMetric.contMDiff_ofWithMetric (g := g) (k := ∞)).comp_contMDiffOn
        (hexp.comp (hG_smooth.contMDiffOn (s := Set.univ)) fun p _ ↦ hψ_mem p.1 p.2)
    rw [contMDiffOn_univ] at hcomp
    exact hcomp
  let w : SymplectizationCylinder I M := ⟨wFun, hw_smooth⟩
  have hw0_pt (t : AddCircle (1 : ℝ)) : w (0, t) = v t := by
    change ofW (TauCeti.Manifold.riemannianExp (𝓘(ℝ).prod I) (WithMetric g) (toW (v t))
      (ψ 0 • ξ_w t)) = v t
    simp only [ψ, mul_zero, Real.sin_zero, zero_smul, TauCeti.Manifold.riemannianExp_zero]
    exact WithMetric.ofWithMetric_toWithMetric (g := g) (v t)
  have hw0 : cylSlice w 0 = v := by
    ext t <;> simp [hw0_pt t]
  refine ⟨w, hw0, LoopTangentVector.ext_apply fun t ↦ eq_of_heq ?_⟩
  refine (heq_loopTangentVector_eqRec_apply hw0 (cylPartialSField w 0) t).trans ?_
  rw [cylPartialSField_apply, cylPartialS_eq_curveVelocity]
  let γ₀ : ℝ → WithMetric g := fun u ↦
    TauCeti.Manifold.riemannianExp (𝓘(ℝ).prod I) (WithMetric g) (toW (v t)) (u • ξ_w t)
  have hγ₀_diff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) γ₀ 0 :=
    (TauCeti.Manifold.contMDiffAt_riemannianExp_smul_zero (toW (v t)) (ξ_w t)).mdifferentiableAt
      (by simp)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_deriv : HasDerivAt ψ 1 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 / ε) * s) (2 / ε) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 / ε)
    have hsin : HasDerivAt (fun s ↦ Real.sin ((2 / ε) * s)) (1 * (2 / ε)) 0 := by
      simpa only [Function.comp_def, mul_zero, Real.cos_zero] using
        (Real.hasDerivAt_sin ((2 / ε) * 0)).comp 0 hlin
    convert hsin.const_mul (ε / 2) using 1
    field_simp [hε_pos.ne']
  have hcomp_s : Manifold.curveVelocity (𝓘(ℝ).prod I) ((ofW ∘ γ₀) ∘ ψ) 0 =
      (1 : ℝ) • Manifold.curveVelocity (𝓘(ℝ).prod I) (ofW ∘ γ₀) (ψ 0) :=
    TauCeti.Manifold.curveVelocity_comp hψ_deriv
      (((WithMetric.contMDiff_ofWithMetric (g := g) (k := ∞) _).mdifferentiableAt (by simp)).comp
        _ (by simpa only [hψ0] using hγ₀_diff))
  rw [one_smul] at hcomp_s
  refine (heq_of_eq hcomp_s).trans ?_
  refine (heq_curveVelocity_congr_point (f := ofW ∘ γ₀) hψ0).trans ?_
  have hmap : Manifold.curveVelocity (𝓘(ℝ).prod I) (ofW ∘ γ₀) 0 =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ofW (γ₀ 0)
        (Manifold.curveVelocity (𝓘(ℝ).prod I) γ₀ 0) := by
    rw [← TauCeti.Manifold.curveVelocityWithin_univ, ← TauCeti.Manifold.curveVelocityWithin_univ]
    exact TauCeti.Manifold.curveVelocityWithin_map
      ((WithMetric.contMDiff_ofWithMetric (g := g) (k := ∞) (γ₀ 0)).mdifferentiableAt (by simp))
      uniqueDiffWithinAt_univ hγ₀_diff.mdifferentiableWithinAt
  have hγ₀_pt : γ₀ 0 = toW (v t) := by
    simp [γ₀, TauCeti.Manifold.riemannianExp_zero]
  have hγ₀_vel : Manifold.curveVelocity (𝓘(ℝ).prod I) γ₀ 0 = ξ_w t :=
    TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero (toW (v t)) (ξ_w t)
  refine (heq_of_eq hmap).trans ?_
  refine (heq_mfderiv_apply_congr ofW hγ₀_pt (heq_of_eq hγ₀_vel)).trans ?_
  exact heq_of_eq (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (v t) (ξ t))

end VariationExistence

section CriticalPoints

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Critical point predicate $v \in \mathrm{crit}(\mathcal{A}_\theta)$: along every smooth
symplectization cylinder $w$ passing through $v$ at $s = 0$ ($w_0 = v$), the directional
derivative $\left.\frac{d}{ds}\right|_{s=0} \mathcal{A}_\theta(w_s)$ vanishes. -/
def IsCriticalPoint (α : SmoothForm I M ℝ 1) (θ : ℝ) (v : SymplectizationLoop I M) : Prop :=
  ∀ w : SymplectizationCylinder I M, cylSlice w 0 = v →
    HasDerivAt (fun s ↦ actionTheta α θ (cylSlice w s)) 0 0

theorem isCriticalPoint_def (α : SmoothForm I M ℝ 1) (θ : ℝ) (v : SymplectizationLoop I M) :
    IsCriticalPoint α θ v ↔
      ∀ w : SymplectizationCylinder I M, cylSlice w 0 = v →
        HasDerivAt (fun s ↦ actionTheta α θ (cylSlice w s)) 0 0 :=
  Iff.rfl

/-- On a boundaryless Hausdorff $\sigma$-compact finite-dimensional manifold, $v$ is a critical
point of $\mathcal{A}_\theta$ if and only if $d\mathcal{A}_\theta(v)\widehat{v} = 0$ for every
smooth loop tangent vector $\widehat{v} \in T_v \mathcal{L}$. -/
theorem isCriticalPoint_iff_forall_firstVariation_eq_zero [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [I.Boundaryless] (α : SmoothForm I M ℝ 1) (θ : ℝ)
    (v : SymplectizationLoop I M) :
    IsCriticalPoint α θ v ↔
      ∀ ξ : LoopTangentVector I v, firstVariationActionTheta α θ v ξ = 0 := by
  refine ⟨fun hcrit ξ ↦ ?_, fun h w hw0 ↦ ?_⟩
  · obtain ⟨w, hw0, hw_vel⟩ := exists_symplectizationCylinder_with_velocity v ξ
    have heq := (hasDerivAt_actionTheta_cylSlice α θ w 0).unique (hcrit w hw0)
    rwa [firstVariationActionTheta_congr α θ hw0 hw_vel] at heq
  · have hd := hasDerivAt_actionTheta_cylSlice α θ w 0
    have heq : firstVariationActionTheta α θ (cylSlice w 0) (cylPartialSField w 0) = 0 := by
      rw [firstVariationActionTheta_congr α θ hw0 rfl]
      exact h (hw0 ▸ cylPartialSField w 0)
    rwa [heq] at hd

private lemma deriv_loopR_lift_eq {v : SymplectizationLoop I M} (t : ℝ) :
    deriv (fun u : ℝ ↦ (v (u : AddCircle (1 : ℝ))).1) t =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
        (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
          (loopVelocity v (t : AddCircle (1 : ℝ)))).1 := by
  let γ : ℝ → ℝ × M := fun u ↦ v (u : AddCircle (1 : ℝ))
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) γ t := by
    have h1 := ((contMDiff_loopLift v) t).mdifferentiableAt (by simp)
    rwa [loopLift_def] at h1
  have hfst := hγ.mfderiv_fst_apply (1 : ℝ)
  have hderiv : deriv (fun u ↦ (γ u).1) t =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t).1
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u ↦ (γ u).1) t (1 : ℝ)) := by
    rw [← TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_apply]
    rfl
  rw [hfst] at hderiv
  rw [hderiv, loopVelocity_coe_eq_curveVelocity, loopLift_def, Manifold.curveVelocity_apply,
    Manifold.tangentSpaceProdEquiv_apply]

private lemma curveVelocity_loopX_lift_eq {v : SymplectizationLoop I M} (t : ℝ) :
    Manifold.curveVelocity I (fun u : ℝ ↦ (v (u : AddCircle (1 : ℝ))).2) t =
      (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
        (loopVelocity v (t : AddCircle (1 : ℝ)))).2 := by
  let γ : ℝ → ℝ × M := fun u ↦ v (u : AddCircle (1 : ℝ))
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) γ t := by
    have h1 := ((contMDiff_loopLift v) t).mdifferentiableAt (by simp)
    rwa [loopLift_def] at h1
  rw [Manifold.tangentSpaceProdEquiv_apply, loopVelocity_coe_eq_curveVelocity, loopLift_def,
    Manifold.curveVelocity_apply, Manifold.curveVelocity_apply]
  exact hγ.mfderiv_snd_apply (1 : ℝ)

/-- On a boundaryless finite-dimensional Hausdorff $\sigma$-compact contact manifold, $v$ is a
critical point of $\mathcal{A}_\theta$ if and only if $\partial_t v = \tau_\theta(v, t) R(v)$. -/
theorem isCriticalPoint_actionTheta_iff_eq [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [I.Boundaryless] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (θ : ℝ) (v : SymplectizationLoop I M) :
    IsCriticalPoint α θ v ↔
      ∀ t : AddCircle (1 : ℝ),
        loopVelocity v t =
          tauTheta θ v t • SmoothForm.symplectizationReebField α (v t) := by
  rw [isCriticalPoint_iff_forall_firstVariation_eq_zero]
  refine ⟨fun hcrit t₀ ↦ ?_, fun h ξ ↦ ?_⟩
  · obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (n := (⊤ : ℕ∞))
      (IB := 𝓘(ℝ).prod I) (EB := ℝ × E) (B := ℝ × M) (F := ℝ × E)
      (E := fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ).prod I) p)
    let toW : ℝ × M → WithMetric g := WithMetric.toWithMetric g
    let ofW : WithMetric g → ℝ × M := WithMetric.ofWithMetric
    let ω_g : SmoothTwoForm (𝓘(ℝ).prod I) (WithMetric g) :=
      SmoothForm.mpullback ofW WithMetric.contMDiff_ofWithMetric
        (SmoothForm.symplectizationForm α)
    let A := SmoothTwoForm.innerOperator ω_g
    let η : LoopTangentVector I v :=
      { toFun := fun t ↦
          loopVelocity v t - tauTheta θ v t • SmoothForm.symplectizationReebField α (v t)
        contMDiff_toFun :=
          (ContMDiff.sub_sectionAlong (loopVelocity v).contMDiff_toFun
            ((contMDiff_tauTheta θ v).smul_totalSpace
              (loopReeb α hα v).contMDiff_toFun)).congr fun t ↦ by
            simp [loopReeb_apply] }
    let η_w : (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (toW (v t)) := fun t ↦
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) toW (v t) (η t)
    have hη_w : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I).tangent ∞
        (fun t ↦ TotalSpace.mk' (ℝ × E) (toW (v t)) (η_w t)) :=
      (((WithMetric.contMDiff_toWithMetric (g := g) (k := ∞)).contMDiff_tangentMap le_rfl).comp
        η.contMDiff_toFun).congr fun _ ↦ rfl
    let ξ : LoopTangentVector I v :=
      { toFun := fun t ↦
          mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ofW (toW (v t)) (A (toW (v t)) (η_w t))
        contMDiff_toFun := by
          have hA_η : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I).tangent ∞
              (fun t ↦ TotalSpace.mk' (ℝ × E) (toW (v t)) (A (toW (v t)) (η_w t))) :=
            (A.contMDiff.comp (WithMetric.contMDiff_toWithMetric.comp v.contMDiff)).clm_bundle_apply
              hη_w
          exact (((WithMetric.contMDiff_ofWithMetric (g := g) (k := ∞)).contMDiff_tangentMap
            le_rfl).comp hA_η).congr fun _ ↦ TotalSpace.ext rfl (heq_of_eq rfl) }
    have hint0 := hcrit ξ
    rw [firstVariationActionTheta_eq_integral hα] at hint0
    have hpt_eq (t : AddCircle (1 : ℝ)) :
        (SmoothForm.symplectizationForm α).eval₂ (v t) (η t) (ξ t) =
          inner ℝ (A (toW (v t)) (η_w t)) (A (toW (v t)) (η_w t)) := by
      have hv_id : v t = ofW (toW (v t)) :=
        (WithMetric.ofWithMetric_toWithMetric (g := g) (v t)).symm
      have hη_id : η t = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ofW (toW (v t)) (η_w t) :=
        (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (v t) (η t)).symm
      calc (SmoothForm.symplectizationForm α).eval₂ (v t) (η t) (ξ t)
          = (SmoothForm.symplectizationForm α).eval₂ (ofW (toW (v t)))
              (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ofW (toW (v t)) (η_w t))
              (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ofW (toW (v t)) (A (toW (v t)) (η_w t))) := by
              rw [hη_id]
        _ = ω_g.eval₂ (toW (v t)) (η_w t) (A (toW (v t)) (η_w t)) :=
              (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
        _ = inner ℝ (A (toW (v t)) (η_w t)) (A (toW (v t)) (η_w t)) :=
              (SmoothTwoForm.inner_innerOperator_apply ω_g (toW (v t)) (η_w t)
                (A (toW (v t)) (η_w t))).symm
    have hcont : Continuous fun t : ℝ ↦
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (η (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ))) := by
      have hω : IsSmoothForm (𝓘(ℝ).prod I) 0 (SmoothForm.symplectizationForm α).1 :=
        (SmoothForm.symplectizationForm α).isSmoothForm.of_le bot_le
      have hcont_S1 : Continuous fun t : AddCircle (1 : ℝ) ↦
          (SmoothForm.symplectizationForm α).eval₂ (v t) (η t) (ξ t) := by
        rw [continuous_iff_continuousAt]
        intro s₀
        simp_rw [SmoothBundleForm.eval₂_apply]
        exact hω.tendsto_apply (l := nhds s₀) (x := fun t ↦ v t) (x₀ := v s₀)
          (v := fun t i ↦ ![η t, ξ t] i) (v₀ := ![η s₀, ξ s₀])
          v.contMDiff.continuous.continuousAt
          (fun j ↦ by
            fin_cases j
            · exact η.contMDiff_toFun.continuous.continuousAt
            · exact ξ.contMDiff_toFun.continuous.continuousAt)
      exact hcont_S1.comp (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous
    rw [intervalIntegral.integral_of_le zero_le_one] at hint0
    have hae : (fun t : ℝ ↦
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (η (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ)))) =ᵐ[
            MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun t ↦ by rw [hpt_eq]; exact real_inner_self_nonneg)
        hcont.integrableOn_Ioc).mp hint0
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc] at hae
    have h0_Icc : Set.EqOn (fun t : ℝ ↦
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (η (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ)))) 0 (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.Measure.eqOn_of_ae_eq hae hcont.continuousOn continuousOn_const
        (by rw [interior_Icc, closure_Ioo zero_ne_one])
    obtain ⟨t₁, ht₁, rfl⟩ : t₀ ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (0 : ℝ) (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq (1 : ℝ) 0]
      exact Set.mem_univ t₀
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁.1, by linarith [ht₁.2]⟩
    have hval0 : (SmoothForm.symplectizationForm α).eval₂ (v (t₁ : AddCircle (1 : ℝ)))
        (η (t₁ : AddCircle (1 : ℝ))) (ξ (t₁ : AddCircle (1 : ℝ))) = 0 := h0_Icc ht₁_mem
    rw [hpt_eq, inner_self_eq_zero] at hval0
    have hsep := SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp
      hα.isNondegenerate_symplectizationForm
        (v (t₁ : AddCircle (1 : ℝ))) (η (t₁ : AddCircle (1 : ℝ)))
    refine sub_eq_zero.mp (hsep fun w' ↦ ?_)
    let w'_w := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) toW (v (t₁ : AddCircle (1 : ℝ))) w'
    have h1 := SmoothTwoForm.inner_innerOperator_apply ω_g (toW (v (t₁ : AddCircle (1 : ℝ))))
      (η_w (t₁ : AddCircle (1 : ℝ))) w'_w
    rw [hval0, inner_zero_left] at h1
    have hw'_id : w' = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ofW
        (toW (v (t₁ : AddCircle (1 : ℝ)))) w'_w :=
      (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (v (t₁ : AddCircle (1 : ℝ))) w').symm
    have hη_id : η (t₁ : AddCircle (1 : ℝ)) = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ofW
        (toW (v (t₁ : AddCircle (1 : ℝ)))) (η_w (t₁ : AddCircle (1 : ℝ))) :=
      (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (v (t₁ : AddCircle (1 : ℝ))) _).symm
    have hpull := SmoothForm.eval₂_mpullback ofW WithMetric.contMDiff_ofWithMetric
      (SmoothForm.symplectizationForm α) (toW (v (t₁ : AddCircle (1 : ℝ))))
      (η_w (t₁ : AddCircle (1 : ℝ))) w'_w
    change ω_g.eval₂ (toW (v (t₁ : AddCircle (1 : ℝ)))) (η_w (t₁ : AddCircle (1 : ℝ))) w'_w = _
      at hpull
    rw [← h1] at hpull
    rw [hη_id, hw'_id]
    exact hpull.symm
  · rw [firstVariationActionTheta_eq_integral hα]
    simp only [h _, sub_self, SmoothBundleForm.eval₂_zero_left, intervalIntegral.integral_zero]

/-- On a boundaryless finite-dimensional Hausdorff $\sigma$-compact contact manifold,
$v = (r, x) \in \mathcal{L}$ is a critical point of $\mathcal{A}_\theta$ if and only if $r$ is
constant and $x$ is a generalized periodic Reeb orbit $\partial_t x = r R(x)$. -/
theorem isCriticalPoint_actionTheta_iff [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [I.Boundaryless] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (θ : ℝ) (v : SymplectizationLoop I M) :
    IsCriticalPoint α θ v ↔
      ∃ r₀ : ℝ, (∀ t : AddCircle (1 : ℝ), (v t).1 = r₀) ∧
        ∀ t : ℝ, Manifold.curveVelocity I (fun u ↦ (v (u : AddCircle (1 : ℝ))).2) t =
          r₀ • α.reebVectorField (v (t : AddCircle (1 : ℝ))).2 := by
  rw [isCriticalPoint_actionTheta_iff_eq hα]
  constructor
  · intro h
    have hr_deriv (t : ℝ) : deriv (fun u : ℝ ↦ (v (u : AddCircle (1 : ℝ))).1) t = 0 := by
      rw [deriv_loopR_lift_eq t, h (t : AddCircle (1 : ℝ)), map_smul, Prod.smul_fst,
        SmoothForm.tangentSpaceProdEquiv_symplectizationReebField, smul_zero, map_zero]
    have hr_diff : Differentiable ℝ (fun u : ℝ ↦ (v (u : AddCircle (1 : ℝ))).1) := fun t ↦ by
      have h1 := ((contMDiff_loopLift v).fst t).mdifferentiableAt (by simp)
      rw [loopLift_def] at h1
      exact h1.differentiableAt
    have hr_const (t : AddCircle (1 : ℝ)) : (v t).1 = (v 0).1 := by
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact is_const_of_deriv_eq_zero hr_diff hr_deriv u 0
    refine ⟨(v 0).1, hr_const, fun t ↦ ?_⟩
    have hmean : loopExpMean v = Real.exp (v 0).1 := by
      simp only [loopExpMean_def, hr_const, intervalIntegral.integral_const, sub_zero, one_smul]
    have htau (s : AddCircle (1 : ℝ)) : tauTheta θ v s = (v 0).1 := by
      simp only [tauTheta_def, hmean, Real.log_exp, hr_const]
      ring
    have ht := congrArg (fun z ↦ (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ))) z).2)
      (h (t : AddCircle (1 : ℝ)))
    rw [← curveVelocity_loopX_lift_eq t, htau, map_smul, Prod.smul_snd,
      SmoothForm.tangentSpaceProdEquiv_symplectizationReebField] at ht
    exact ht
  · rintro ⟨r₀, hr, hx⟩ t
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hmean : loopExpMean v = Real.exp r₀ := by
      simp only [loopExpMean_def, hr, intervalIntegral.integral_const, sub_zero, one_smul]
    have htau : tauTheta θ v (u : AddCircle (1 : ℝ)) = r₀ := by
      simp only [tauTheta_def, hmean, Real.log_exp, hr]
      ring
    rw [htau]
    apply (Manifold.tangentSpaceProdEquiv (v (u : AddCircle (1 : ℝ)))).injective
    rw [map_smul, SmoothForm.tangentSpaceProdEquiv_symplectizationReebField]
    refine Prod.ext
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (u : AddCircle (1 : ℝ))).1).injective ?_) ?_
    · rw [← deriv_loopR_lift_eq u]
      have hconst : (fun s : ℝ ↦ (v (s : AddCircle (1 : ℝ))).1) = fun _ ↦ r₀ :=
        funext fun s ↦ hr s
      rw [hconst, deriv_const]
      simp
    · rw [← curveVelocity_loopX_lift_eq u, hx u]
      rfl

/-- Characterization of critical points of $\mathcal{A}_\theta$ directly on
$S^1 = \mathrm{AddCircle}(1)$ via `loopR` and `loopX`. -/
theorem isCriticalPoint_actionTheta_iff_loopX [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [I.Boundaryless] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (θ : ℝ) (v : SymplectizationLoop I M) :
    IsCriticalPoint α θ v ↔
      ∃ r₀ : ℝ, (∀ t : AddCircle (1 : ℝ), loopR v t = r₀) ∧
        ∀ t : AddCircle (1 : ℝ),
          mfderiv 𝓘(ℝ) I (loopX v) t (1 : ℝ) = r₀ • α.reebVectorField (loopX v t) := by
  rw [isCriticalPoint_actionTheta_iff hα θ v, loopX_def]
  refine exists_congr fun r₀ ↦
    and_congr (by simp only [loopR_apply]) ⟨fun hx t ↦ ?_, fun hx u ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← AddCircle.mfderiv_comp_coe (p := (1 : ℝ))]
    have hxu := hx u
    rw [Manifold.curveVelocity_apply] at hxu
    exact hxu
  · have h := hx (u : AddCircle (1 : ℝ))
    rw [← AddCircle.mfderiv_comp_coe (p := (1 : ℝ))] at h
    rw [Manifold.curveVelocity_apply]
    exact h

/-- Every critical point $v = (r, x)$ of $\mathcal{A}_\theta$ on a boundaryless finite-dimensional
Hausdorff $\sigma$-compact contact manifold has action $\mathcal{A}_\theta(v) = 1 - e^{r_0}$
independent of $\theta$. -/
theorem actionTheta_eq_of_isCriticalPoint [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [I.Boundaryless] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {θ : ℝ} {v : SymplectizationLoop I M} (hv : IsCriticalPoint α θ v) :
    actionTheta α θ v = 1 - Real.exp (v 0).1 := by
  obtain ⟨r₀, hr, hx⟩ := (isCriticalPoint_actionTheta_iff hα θ v).mp hv
  have hr0 : r₀ = (v 0).1 := (hr 0).symm
  have hmean : loopExpMean v = Real.exp r₀ := by
    simp only [loopExpMean_def, hr, intervalIntegral.integral_const, sub_zero, one_smul]
  have harea : symplectizationAreaIntegral α v = r₀ * Real.exp r₀ := by
    rw [symplectizationAreaIntegral_eq_integral]
    have hcongr : (fun t : ℝ ↦ Real.exp (v (t : AddCircle (1 : ℝ))).1 *
        α.1 (v (t : AddCircle (1 : ℝ))).2
          ![Manifold.curveVelocity I (fun u ↦ (v (u : AddCircle (1 : ℝ))).2) t]) =
        fun _ : ℝ ↦ r₀ * Real.exp r₀ := by
      funext t
      have hvec : ![Manifold.curveVelocity I (fun u ↦ (v (u : AddCircle (1 : ℝ))).2) t] =
          Function.update ![α.reebVectorField (v (t : AddCircle (1 : ℝ))).2] 0
            (r₀ • α.reebVectorField (v (t : AddCircle (1 : ℝ))).2) := by
        ext i; fin_cases i; simp [hx t]
      rw [hr, hvec, ContinuousAlternatingMap.map_update_smul]
      have hupd : Function.update ![α.reebVectorField (v (t : AddCircle (1 : ℝ))).2] 0
          (α.reebVectorField (v (t : AddCircle (1 : ℝ))).2) =
          ![α.reebVectorField (v (t : AddCircle (1 : ℝ))).2] := by
        ext i; fin_cases i; simp
      rw [hupd, hα.apply_reebVectorField]
      ring
    rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]
  have hv_int : (∫ t in (0 : ℝ)..1,
      vShapedFunction (Real.exp (v (t : AddCircle (1 : ℝ))).1)) =
      vShapedFunction (Real.exp r₀) := by
    have hcongr : (fun t : ℝ ↦ vShapedFunction (Real.exp (v (t : AddCircle (1 : ℝ))).1)) =
        fun _ : ℝ ↦ vShapedFunction (Real.exp r₀) := funext fun t ↦ by rw [hr]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [actionTheta_def, harea, hmean, hv_int, vShapedFunction_exp, ← hr0]
  ring

/-- Critical points of $\mathcal{A}_\theta$ are independent of $\theta \in \mathbb{R}$. -/
theorem isCriticalPoint_actionTheta_iff_zero [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [I.Boundaryless] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (θ : ℝ) (v : SymplectizationLoop I M) :
    IsCriticalPoint α θ v ↔ IsCriticalPoint α 0 v := by
  rw [isCriticalPoint_actionTheta_iff hα θ v, isCriticalPoint_actionTheta_iff hα 0 v]

/-- The critical value $\mathcal{A}_\theta(v) < 1$ holds at every critical point $v$. -/
theorem actionTheta_lt_one_of_isCriticalPoint [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [I.Boundaryless] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {θ : ℝ} {v : SymplectizationLoop I M} (hv : IsCriticalPoint α θ v) :
    actionTheta α θ v < 1 := by
  rw [actionTheta_eq_of_isCriticalPoint hα hv]
  linarith [Real.exp_pos (v 0).1]

end CriticalPoints

end Papers.arxiv_2206_06735
