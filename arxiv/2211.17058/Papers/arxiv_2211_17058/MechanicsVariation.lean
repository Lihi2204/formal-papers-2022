module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17058.MechanicsDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Integrating Factor and Parametric Differentiation of the Herglotz Action Operator

Smoothness, linearized variation ODE, and Grönwall parametric differentiation of the Herglotz
action Cauchy operator for Section 2.1 of *The Herglotz variational principle for dissipative
field theories* (`arXiv:2211.17058`) on smooth configuration manifolds `Q`, proved under standard
Lean axioms:

1. **Integrating factor and smoothness of the action trajectory**: exponential integrating factor
   `herglotzIntegratingFactor`, `C^∞` regularity `contDiffOn_herglotzActionODE` of
   `herglotzActionODE` on `(-1, 2)`, and derivative identity
   `hasDerivAt_herglotzIntegratingFactor`.
2. **Linearized variation ODE**: variation operator `herglotzVariationODE` solving
   `ψ'(t) = ∂_s|_{s=0} L(c_s(t), ċ_s(t), ζ(t)) + (∂L / ∂z)(t) ψ(t)` with `ψ(0) = 0`.
3. **Grönwall parametric differentiation**: first-order Lipschitz stability and second-order
   Taylor–Grönwall remainder estimate proving `hasDerivAt_herglotzActionODE_variation` and the
   contact-action variation formula `deriv_contactActionFunctional_eq`.

## Main declarations

* `Papers.arxiv_2211_17058.herglotzIntegratingFactor`,
  `Papers.arxiv_2211_17058.hasDerivAt_herglotzIntegratingFactor`,
  `Papers.arxiv_2211_17058.continuousOn_herglotzIntegratingFactor`.
* `Papers.arxiv_2211_17058.contDiffOn_herglotzActionODE`,
  `Papers.arxiv_2211_17058.herglotzVariationODE`,
  `Papers.arxiv_2211_17058.hasDerivAt_herglotzVariationODE`.
* `Papers.arxiv_2211_17058.hasDerivAt_herglotzActionODE_variation`,
  `Papers.arxiv_2211_17058.deriv_contactActionFunctional_eq`.

## Source correspondence

* Section 2.1 (`\label{sect:MecImp}`, `\eqref{eq:Z_operator}`, `\eqref{contact_var_ode}`,
  `\eqref{eq:contact_action}`, `main.tex:287-365`): `contDiffOn_herglotzActionODE`,
  `herglotzIntegratingFactor`, `hasDerivAt_herglotzIntegratingFactor`, `herglotzVariationODE`,
  `hasDerivAt_herglotzVariationODE`, `hasDerivAt_herglotzActionODE_variation`,
  `deriv_contactActionFunctional_eq`.
-/

public section

namespace Papers.arxiv_2211_17058

open Bundle ContinuousLinearMap Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Action Trajectory Smoothness, Integrating Factor, and Variation ODE -/

section LinearizedVariationODE

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- The Herglotz integrating factor `σ(t) := exp(- ∫₀ᵗ (∂L / ∂z)(c τ, ċ τ, ζ τ) dτ)`. -/
noncomputable def herglotzIntegratingFactor (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q)
    (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (- ∫ τ in (0 : ℝ)..t, partialZ IQ L (tangentLift IQ c τ) (ζ τ))

theorem herglotzIntegratingFactor_def (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) :
    herglotzIntegratingFactor IQ L c ζ =
      fun t ↦ Real.exp (- ∫ τ in (0 : ℝ)..t, partialZ IQ L (tangentLift IQ c τ) (ζ τ)) := by rfl

@[simp, grind =]
theorem herglotzIntegratingFactor_apply (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (t : ℝ) :
    herglotzIntegratingFactor IQ L c ζ t =
      Real.exp (- ∫ τ in (0 : ℝ)..t, partialZ IQ L (tangentLift IQ c τ) (ζ τ)) := by rfl

@[grind =]
theorem herglotzIntegratingFactor_zero (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q)
    (ζ : ℝ → ℝ) :
    herglotzIntegratingFactor IQ L c ζ 0 = 1 := by
  simp [herglotzIntegratingFactor_apply]

theorem herglotzIntegratingFactor_pos (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (t : ℝ) :
    0 < herglotzIntegratingFactor IQ L c ζ t :=
  Real.exp_pos _

/-- The linearized action variation solving `ψ'(t) = ∂_s|_{s=0} L + (∂L / ∂z) * ψ(t)` with
`ψ(0) = 0`, expressed via `herglotzIntegratingFactor`. -/
noncomputable def herglotzVariationODE (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q)
    (ζ : ℝ → ℝ) (C : ℝ → ℝ → Q) (t : ℝ) : ℝ :=
  (herglotzIntegratingFactor IQ L c ζ t)⁻¹ *
    ∫ τ in (0 : ℝ)..t,
      herglotzIntegratingFactor IQ L c ζ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0

theorem herglotzVariationODE_def (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) :
    herglotzVariationODE IQ L c ζ C = fun t ↦
      (herglotzIntegratingFactor IQ L c ζ t)⁻¹ *
        ∫ τ in (0 : ℝ)..t,
          herglotzIntegratingFactor IQ L c ζ τ *
            deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 := by rfl

@[simp, grind =]
theorem herglotzVariationODE_apply (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) (t : ℝ) :
    herglotzVariationODE IQ L c ζ C t =
      (herglotzIntegratingFactor IQ L c ζ t)⁻¹ *
        ∫ τ in (0 : ℝ)..t,
          herglotzIntegratingFactor IQ L c ζ τ *
            deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 := by rfl

@[grind =]
theorem herglotzVariationODE_zero (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) :
    herglotzVariationODE IQ L c ζ C 0 = 0 := by
  simp [herglotzVariationODE_apply]

section WithManifoldODE
variable [IsManifold IQ ∞ Q]

/-- `herglotzActionODE` solves `ζ'(t) = L(tangentLift c t, ζ(t))` on the open interval `(-1, 2)`. -/
theorem hasDerivAt_herglotzActionODE_Ioo {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : Continuous L) (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (herglotzActionODE IQ L z₀ c)
      (L (tangentLift IQ c t, herglotzActionODE IQ L z₀ c t)) t := by
  have htl : Continuous (tangentLift IQ c) := (contMDiff_tangentLift IQ hc).continuous
  have hcont : Continuous (uncurry fun s z ↦ L (tangentLift IQ c s, z)) :=
    hL.comp ((htl.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨K, hK⟩ := (locallyUniformlyLipschitzInAction_iff IQ L).mp hLip
    (tangentLift IQ c '' Icc (-1) 2) (isCompact_Icc.image htl)
  rw [herglotzActionODE_def]
  exact ODE.hasDerivAt_nonautFlow ⟨by norm_num, by norm_num⟩ hcont.continuousOn
    (fun s hs z₁ z₂ ↦ by simpa only [Real.norm_eq_abs] using hK _ ⟨s, hs, rfl⟩ z₁ z₂) z₀ ht

/-- Smoothness of `(t, z) ↦ L(tangentLift c t, z)` for smooth `L` and smooth `c`. -/
theorem contDiff_lagrangian_along_curve {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ L (tangentLift IQ c p.1, p.2)) := by
  have hid : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ ↦ p) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
  have hpair : ContMDiff 𝓘(ℝ, ℝ × ℝ) (IQ.tangent.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ ↦ (tangentLift IQ c p.1, p.2)) :=
    ((contMDiff_tangentLift IQ hc).prodMap contMDiff_id).comp hid
  exact contMDiff_iff_contDiff.mp (hL.comp hpair)

/-- Smoothness of `((s, t), z) ↦ L(tangentLift (C s) t, z)` for smooth `L` and smooth `C`. -/
theorem contDiff_lagrangian_along_variation {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L) {C : ℝ → ℝ → Q}
    (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C)) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ L (tangentLift IQ (C p.1.1) p.1.2, p.2)) := by
  have hid1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ ↦ p) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
  have hid2 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : (ℝ × ℝ) × ℝ ↦ p) :=
    (hid1.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff.contMDiff).prodMk
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).contDiff.contMDiff
  have hpair : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (IQ.tangent.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : (ℝ × ℝ) × ℝ ↦ (tangentLift IQ (C p.1.1) p.1.2, p.2)) :=
    ((contMDiff_tangentLift_unc IQ hC).prodMap contMDiff_id).comp hid2
  exact contMDiff_iff_contDiff.mp (hL.comp hpair)

private lemma contDiff_partial_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : E × ℝ ↦ deriv (fun z' ↦ G (p.1, z')) p.2) := by
  have hGon : ContDiffOn ℝ ∞ (uncurry fun (x : E) (z : ℝ) ↦ G (x, z))
      ((univ : Set E) ×ˢ (univ : Set ℝ)) := hG.contDiffOn
  have hfd : ContDiff ℝ ∞ (fun p : E × ℝ ↦ fderiv ℝ (fun z' ↦ G (p.1, z')) p.2) := by
    rw [← contDiffOn_univ, ← univ_prod_univ]
    exact hGon.fderiv_right isOpen_univ (n := ∞)
  have heval : ContDiff ℝ ∞ (fun p : E × ℝ ↦ fderiv ℝ (fun z' ↦ G (p.1, z')) p.2 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd
  have hfun : (fun p : E × ℝ ↦ deriv (fun z' ↦ G (p.1, z')) p.2) =
      fun p ↦ fderiv ℝ (fun z' ↦ G (p.1, z')) p.2 1 := by
    ext p
    rw [fderiv_apply_one_eq_deriv]
  rwa [hfun]

/-- Smoothness of `(t, z) ↦ partialZ L (tangentLift c t) z` along a smooth curve `c`. -/
theorem contDiff_partialZ_along_curve {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ partialZ IQ L (tangentLift IQ c p.1) p.2) := by
  simpa only [partialZ_apply] using contDiff_partial_snd (contDiff_lagrangian_along_curve IQ hL hc)

/-- Smoothness of `(t, z) ↦ deriv (fun s ↦ L(tangentLift (C s) t, z)) 0` along a smooth variation
`C`. -/
theorem contDiff_deriv_lagrangian_along_variation {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L) {C : ℝ → ℝ → Q}
    (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun s ↦ L (tangentLift IQ (C s) p.1, p.2)) 0) := by
  have hΦ := contDiff_lagrangian_along_variation IQ hL hC
  have hswap : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ L (tangentLift IQ (C q.2) q.1.1, q.1.2)) :=
    hΦ.comp ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).contDiff.prodMk
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff)
      |>.prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff))
  exact (contDiff_partial_snd hswap).comp (contDiff_id.prodMk contDiff_const)

/-- Smoothness (`C^∞`) of `herglotzActionODE` on `(-1, 2)` by bootstrapping the ODE. -/
theorem contDiffOn_herglotzActionODE {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ) :
    ContDiffOn ℝ ∞ (herglotzActionODE IQ L z₀ c) (Ioo (-1) 2) := by
  set ζ := herglotzActionODE IQ L z₀ c
  have hG := contDiff_lagrangian_along_curve IQ hL hc
  have hnat : ∀ n : ℕ, ContDiffOn ℝ n ζ (Ioo (-1) 2) := by
    intro n
    induction n with
    | zero =>
      exact contDiffOn_zero.mpr
        ((continuousOn_herglotzActionODE IQ hL.continuous hLip hc z₀).mono Ioo_subset_Icc_self)
    | succ n ih =>
      push_cast
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦
        (hasDerivAt_herglotzActionODE_Ioo IQ hL.continuous hLip hc z₀ ht).differentiableAt
          |>.differentiableWithinAt, (fun h ↦ nomatch h), ?_⟩
      have hcomp : ContDiffOn ℝ n (fun t ↦ L (tangentLift IQ c t, ζ t)) (Ioo (-1) 2) :=
        (hG.of_le (by simp)).comp_contDiffOn (contDiffOn_id.prodMk ih)
      exact hcomp.congr fun t ht ↦
        (hasDerivAt_herglotzActionODE_Ioo IQ hL.continuous hLip hc z₀ ht).deriv
  exact contDiffOn_infty.mpr hnat

/-- Derivative `σ'(t) = - (∂L / ∂z)(c t, ċ t, ζ t) * σ(t)` of the integrating factor. -/
theorem hasDerivAt_herglotzIntegratingFactor {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ}
    (hζ : ContinuousOn ζ (Ioo (-1) 2)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (herglotzIntegratingFactor IQ L c ζ)
      (- partialZ IQ L (tangentLift IQ c t) (ζ t) * herglotzIntegratingFactor IQ L c ζ t) t := by
  set a : ℝ → ℝ := fun τ ↦ partialZ IQ L (tangentLift IQ c τ) (ζ τ)
  have ha_cont : ContinuousOn a (Ioo (-1) 2) :=
    (contDiff_partialZ_along_curve IQ hL hc).continuous.comp_continuousOn
      (continuousOn_id.prodMk hζ)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-1) 2 := OrdConnected.uIcc_subset inferInstance h0 ht
  have hint : IntervalIntegrable a volume 0 t := (ha_cont.mono hsub).intervalIntegrable
  have hat : ContinuousAt a t := (ha_cont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hprim : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, a τ) (a t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (ha_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) hat
  have hexp : HasDerivAt (herglotzIntegratingFactor IQ L c ζ)
      (Real.exp (- ∫ τ in (0 : ℝ)..t, a τ) * (- a t)) t := hprim.neg.exp
  exact hexp.congr_deriv (by simp [herglotzIntegratingFactor_apply, a]; ring)

/-- Continuity of `herglotzIntegratingFactor` on `(-1, 2)`. -/
theorem continuousOn_herglotzIntegratingFactor {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ}
    (hζ : ContinuousOn ζ (Ioo (-1) 2)) :
    ContinuousOn (herglotzIntegratingFactor IQ L c ζ) (Ioo (-1) 2) := fun _ ht ↦
  (hasDerivAt_herglotzIntegratingFactor IQ hL hc hζ ht).continuousAt.continuousWithinAt

/-- `herglotzVariationODE` solves the linearized variation ODE. -/
theorem hasDerivAt_herglotzVariationODE {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ}
    (hζ : ContinuousOn ζ (Ioo (-1) 2)) {C : ℝ → ℝ → Q}
    (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (herglotzVariationODE IQ L c ζ C)
      (deriv (fun s ↦ L (tangentLift IQ (C s) t, ζ t)) 0 +
        partialZ IQ L (tangentLift IQ c t) (ζ t) * herglotzVariationODE IQ L c ζ C t) t := by
  set a : ℝ → ℝ := fun τ ↦ partialZ IQ L (tangentLift IQ c τ) (ζ τ)
  set σ : ℝ → ℝ := herglotzIntegratingFactor IQ L c ζ
  set g : ℝ → ℝ := fun τ ↦ deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0
  have hg_cont : ContinuousOn g (Ioo (-1) 2) :=
    (contDiff_deriv_lagrangian_along_variation IQ hL hC).continuous.comp_continuousOn
      (continuousOn_id.prodMk hζ)
  have ha_cont : ContinuousOn a (Ioo (-1) 2) :=
    (contDiff_partialZ_along_curve IQ hL hc).continuous.comp_continuousOn
      (continuousOn_id.prodMk hζ)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hσ_cont : ContinuousOn σ (Ioo (-1) 2) :=
    continuousOn_herglotzIntegratingFactor IQ hL hc hζ
  have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-1) 2 := OrdConnected.uIcc_subset inferInstance h0 ht
  have hnhds : Ioo (-1 : ℝ) 2 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hσg_cont : ContinuousOn (fun τ ↦ σ τ * g τ) (Ioo (-1) 2) := hσ_cont.mul hg_cont
  have hprim_g : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, σ τ * g τ) (σ t * g t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hσg_cont.mono hsub).intervalIntegrable)
      (hσg_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) ((hσg_cont t ht).continuousAt hnhds)
  have hprim_a : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, a τ) (a t) t :=
    intervalIntegral.integral_hasDerivAt_right ((ha_cont.mono hsub).intervalIntegrable)
      (ha_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht) ((ha_cont t ht).continuousAt hnhds)
  have hinv_eq : (fun x ↦ (σ x)⁻¹) = fun x ↦ Real.exp (∫ τ in (0 : ℝ)..x, a τ) := by
    ext x
    change (Real.exp (- ∫ τ in (0 : ℝ)..x, a τ))⁻¹ = Real.exp (∫ τ in (0 : ℝ)..x, a τ)
    rw [Real.exp_neg, inv_inv]
  have hinv_deriv : HasDerivAt (fun x ↦ (σ x)⁻¹) ((σ t)⁻¹ * a t) t := by
    have he := hprim_a.exp
    rw [← hinv_eq] at he
    exact he.congr_deriv (by rw [congr_fun hinv_eq t])
  have hprod : HasDerivAt (herglotzVariationODE IQ L c ζ C)
      (((σ t)⁻¹ * a t) * (∫ τ in (0 : ℝ)..t, σ τ * g τ) + (σ t)⁻¹ * (σ t * g t)) t :=
    hinv_deriv.mul hprim_g
  refine hprod.congr_deriv ?_
  have h1 : (σ t)⁻¹ * σ t = 1 := inv_mul_cancel₀ (herglotzIntegratingFactor_pos IQ L c ζ t).ne'
  change ((σ t)⁻¹ * a t) * (∫ τ in (0 : ℝ)..t, σ τ * g τ) + (σ t)⁻¹ * (σ t * g t) =
    g t + a t * ((σ t)⁻¹ * ∫ τ in (0 : ℝ)..t, σ τ * g τ)
  linear_combination g t * h1

/-! ### 2. Grönwall Parametric Differentiation of the Implicit Action Operator -/

private lemma taylor2_remainder_bound {H : ℝ × (ℝ × ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Icc 0 1)) {Z : ℝ → ℝ → ℝ} {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hZ : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |Z s t - ζ t| ≤ B₁ * |s|) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |H (t, s, Z s t) - H (t, 0, ζ t) - s * deriv (fun u ↦ H (t, u, ζ t)) 0 -
        (Z s t - ζ t) * deriv (fun z ↦ H (t, 0, z)) (ζ t)| ≤ M₂ * s ^ 2 := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ
  set R : ℝ := max B₀ 0 + B₁ + 1
  have hR_pos : 0 < R := by positivity
  let Hu : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ deriv (fun u ↦ H (p.1, u, p.2.2)) p.2.1
  let Hz : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ deriv (fun z ↦ H (p.1, p.2.1, z)) p.2.2
  have hHu_smooth : ContDiff ℝ ∞ Hu := by
    have hsw : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H (q.1.1, q.2, q.1.2)) :=
      hH.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff).prodMk
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).contDiff.prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff)))
    exact (contDiff_partial_snd hsw).comp
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff.prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).contDiff)).prodMk
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).contDiff))
  have hHz_smooth : ContDiff ℝ ∞ Hz := by
    have hsw : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H (q.1.1, q.1.2, q.2)) :=
      hH.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff).prodMk
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).contDiff))
    exact (contDiff_partial_snd hsw).comp
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff.prodMk
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).contDiff)).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).contDiff))
  set Box : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-R) R)
  have hBox_comp : IsCompact Box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hBox_conv : Convex ℝ Box :=
    (convex_Icc 0 1).prod ((convex_Icc (-1) 1).prod (convex_Icc (-R) R))
  obtain ⟨Lu, hLu⟩ := hBox_comp.exists_bound_of_continuousOn
    (hHu_smooth.fderiv_right (m := 0) (by simp)).continuous.continuousOn
  obtain ⟨Lz, hLz⟩ := hBox_comp.exists_bound_of_continuousOn
    (hHz_smooth.fderiv_right (m := 0) (by simp)).continuous.continuousOn
  set L₂ : ℝ := max (max Lu Lz) 0
  have hL₂ : 0 ≤ L₂ := le_max_right _ _
  have hLip_u : ∀ p ∈ Box, ∀ q ∈ Box, |Hu p - Hu q| ≤ L₂ * ‖p - q‖ := fun p hp q hq ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ ↦ (hHu_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx ↦ (hLu x hx).trans ((le_max_left Lu Lz).trans (le_max_left _ _)))
      hBox_conv hq hp
  have hLip_z : ∀ p ∈ Box, ∀ q ∈ Box, |Hz p - Hz q| ≤ L₂ * ‖p - q‖ := fun p hp q hq ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ ↦ (hHz_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx ↦ (hLz x hx).trans ((le_max_right Lu Lz).trans (le_max_left _ _)))
      hBox_conv hq hp
  refine ⟨L₂ * (1 + B₁) ^ 2, by positivity, fun s hs t ht ↦ ?_⟩
  set Δz : ℝ := Z s t - ζ t
  have hΔz : |Δz| ≤ B₁ * |s| := hZ s hs t ht
  have hs_abs : |s| ≤ 1 := abs_le.mpr hs
  have hζ_abs : |ζ t| ≤ max B₀ 0 := by
    simpa only [Real.norm_eq_abs] using (hB₀ t ht).trans (le_max_left _ _)
  have hmem_box : ∀ θ ∈ Icc (0 : ℝ) 1, (t, (θ * s, ζ t + θ * Δz)) ∈ Box := fun θ hθ ↦ by
    refine ⟨ht, abs_le.mp ?_, abs_le.mp ?_⟩
    · calc |θ * s| = θ * |s| := by rw [abs_mul, abs_of_nonneg hθ.1]
        _ ≤ 1 * 1 := mul_le_mul hθ.2 hs_abs (abs_nonneg s) zero_le_one
        _ = 1 := one_mul 1
    · calc |ζ t + θ * Δz| ≤ |ζ t| + |θ * Δz| := abs_add_le _ _
        _ = |ζ t| + θ * |Δz| := by rw [abs_mul, abs_of_nonneg hθ.1]
        _ ≤ max B₀ 0 + 1 * (B₁ * 1) := by
          refine add_le_add hζ_abs (mul_le_mul hθ.2 ?_ (abs_nonneg Δz) zero_le_one)
          exact hΔz.trans (mul_le_mul_of_nonneg_left hs_abs hB₁)
        _ ≤ R := by dsimp [R]; linarith
  have hq0_mem : (t, ((0 : ℝ), ζ t)) ∈ Box := by
    simpa using hmem_box 0 ⟨le_rfl, zero_le_one⟩
  set φ : ℝ → ℝ := fun θ ↦
    H (t, (θ * s, ζ t + θ * Δz)) - θ * (s * Hu (t, (0, ζ t)) + Δz * Hz (t, (0, ζ t)))
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ
      (s * (Hu (t, (θ * s, ζ t + θ * Δz)) - Hu (t, (0, ζ t))) +
        Δz * (Hz (t, (θ * s, ζ t + θ * Δz)) - Hz (t, (0, ζ t)))) θ := fun θ ↦ by
    let F : ℝ × ℝ → ℝ := fun q ↦ H (t, q)
    have hF_smooth : ContDiff ℝ ∞ F := hH.comp (contDiff_const.prodMk contDiff_id)
    let qθ : ℝ × ℝ := (θ * s, ζ t + θ * Δz)
    have hFd : HasFDerivAt F (fderiv ℝ F qθ) qθ :=
      (hF_smooth.differentiable (by simp) qθ).hasFDerivAt
    have hpath : HasDerivAt (fun τ : ℝ ↦ (τ * s, ζ t + τ * Δz)) (s, Δz) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ * s) s θ := by
        simpa using (hasDerivAt_id θ).mul_const s
      have h2 : HasDerivAt (fun τ : ℝ ↦ ζ t + τ * Δz) Δz θ := by
        simpa using ((hasDerivAt_id θ).mul_const Δz).const_add (ζ t)
      exact h1.prodMk h2
    have hcomp : HasDerivAt (fun τ ↦ F (τ * s, ζ t + τ * Δz)) (fderiv ℝ F qθ (s, Δz)) θ :=
      show HasDerivAt (F ∘ fun τ ↦ (τ * s, ζ t + τ * Δz)) (fderiv ℝ F qθ (s, Δz)) θ from
        hFd.comp_hasDerivAt θ hpath
    have hsplit : (s, Δz) = s • ((1 : ℝ), (0 : ℝ)) + Δz • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hf1 : fderiv ℝ F qθ (1, 0) = Hu (t, qθ) := by
      have hp1 : HasDerivAt (fun u : ℝ ↦ (u, qθ.2)) (1, 0) qθ.1 := by
        have hid_u : HasDerivAt (fun u : ℝ ↦ u) 1 qθ.1 := hasDerivAt_id qθ.1
        exact hid_u.prodMk (hasDerivAt_const qθ.1 qθ.2)
      have hd1 : HasDerivAt (fun u ↦ F (u, qθ.2)) (fderiv ℝ F qθ (1, 0)) qθ.1 :=
        show HasDerivAt (F ∘ fun u ↦ (u, qθ.2)) (fderiv ℝ F qθ (1, 0)) qθ.1 from
          hFd.comp_hasDerivAt qθ.1 hp1
      exact hd1.deriv.symm
    have hf2 : fderiv ℝ F qθ (0, 1) = Hz (t, qθ) := by
      have hp2 : HasDerivAt (fun z : ℝ ↦ (qθ.1, z)) (0, 1) qθ.2 := by
        have hid_z : HasDerivAt (fun z : ℝ ↦ z) 1 qθ.2 := hasDerivAt_id qθ.2
        exact (hasDerivAt_const qθ.2 qθ.1).prodMk hid_z
      have hd2 : HasDerivAt (fun z ↦ F (qθ.1, z)) (fderiv ℝ F qθ (0, 1)) qθ.2 :=
        show HasDerivAt (F ∘ fun z ↦ (qθ.1, z)) (fderiv ℝ F qθ (0, 1)) qθ.2 from
          hFd.comp_hasDerivAt qθ.2 hp2
      exact hd2.deriv.symm
    have hval : fderiv ℝ F qθ (s, Δz) = s * Hu (t, qθ) + Δz * Hz (t, qθ) := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf1, hf2]
    have hlin : HasDerivAt (fun τ ↦ τ * (s * Hu (t, (0, ζ t)) + Δz * Hz (t, (0, ζ t))))
        (s * Hu (t, (0, ζ t)) + Δz * Hz (t, (0, ζ t))) θ := by
      simpa using (hasDerivAt_id θ).mul_const (s * Hu (t, (0, ζ t)) + Δz * Hz (t, (0, ζ t)))
    exact (hcomp.sub hlin).congr_deriv (by rw [hval]; ring)
  have hφ_bound : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖s * (Hu (t, (θ * s, ζ t + θ * Δz)) - Hu (t, (0, ζ t))) +
        Δz * (Hz (t, (θ * s, ζ t + θ * Δz)) - Hz (t, (0, ζ t)))‖ ≤
        L₂ * (1 + B₁) ^ 2 * s ^ 2 := fun θ hθ ↦ by
    rw [Real.norm_eq_abs]
    have hnorm_diff : ‖(t, (θ * s, ζ t + θ * Δz)) - (t, ((0 : ℝ), ζ t))‖ ≤ (1 + B₁) * |s| := by
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk]
      simp only [sub_self, norm_zero, sub_zero, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hθ.1]
      refine max_le (by positivity) (max_le ?_ ?_)
      · calc θ * |s| ≤ 1 * |s| := mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg s)
          _ ≤ (1 + B₁) * |s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)
      · calc θ * |Δz| ≤ 1 * (B₁ * |s|) :=
            mul_le_mul hθ.2 hΔz (abs_nonneg Δz) zero_le_one
          _ ≤ (1 + B₁) * |s| := by nlinarith [abs_nonneg s]
    have hu_le : |Hu (t, (θ * s, ζ t + θ * Δz)) - Hu (t, (0, ζ t))| ≤ L₂ * ((1 + B₁) * |s|) :=
      (hLip_u _ (hmem_box θ hθ) _ hq0_mem).trans (mul_le_mul_of_nonneg_left hnorm_diff hL₂)
    have hz_le : |Hz (t, (θ * s, ζ t + θ * Δz)) - Hz (t, (0, ζ t))| ≤ L₂ * ((1 + B₁) * |s|) :=
      (hLip_z _ (hmem_box θ hθ) _ hq0_mem).trans (mul_le_mul_of_nonneg_left hnorm_diff hL₂)
    calc |s * (Hu (t, (θ * s, ζ t + θ * Δz)) - Hu (t, (0, ζ t))) +
            Δz * (Hz (t, (θ * s, ζ t + θ * Δz)) - Hz (t, (0, ζ t)))|
        ≤ |s| * |Hu (t, (θ * s, ζ t + θ * Δz)) - Hu (t, (0, ζ t))| +
            |Δz| * |Hz (t, (θ * s, ζ t + θ * Δz)) - Hz (t, (0, ζ t))| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |s| * (L₂ * ((1 + B₁) * |s|)) + (B₁ * |s|) * (L₂ * ((1 + B₁) * |s|)) := by
          gcongr
      _ = L₂ * (1 + B₁) ^ 2 * s ^ 2 := by
          have hsq : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
          linear_combination L₂ * (1 + B₁) * (1 + B₁) * hsq
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ hθ ↦ (hφ_deriv θ).hasDerivWithinAt) hφ_bound (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ10 : φ 1 - φ 0 = H (t, (s, Z s t)) - H (t, (0, ζ t)) -
      s * Hu (t, (0, ζ t)) - Δz * Hz (t, (0, ζ t)) := by
    dsimp only [φ, Δz]
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
    ring
  rw [hφ10] at hmvt
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hmvt

/-- Parametric differentiation of `herglotzActionODE` along a smooth fixed-endpoint variation:
at every `t ∈ [0, 1]`, `(d/ds)|_{s=0} 𝒵_{z₀}(C s)(t) = ψ(t)`. -/
theorem hasDerivAt_herglotzActionODE_variation {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ)
    {C : ℝ → ℝ → Q} (hC : IsFixedEndpointVariation IQ c C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ herglotzActionODE IQ L z₀ (C s) t)
      (herglotzVariationODE IQ L c (herglotzActionODE IQ L z₀ c) C t) 0 := by
  obtain ⟨hC_smooth, hC0, _, _⟩ := (isFixedEndpointVariation_iff IQ c C).mp hC
  have hC0_eq : C 0 = c := funext hC0
  have hc_s : ∀ s : ℝ, ContMDiff 𝓘(ℝ, ℝ) IQ ∞ (C s) := fun s ↦
    hC_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  set Z : ℝ → ℝ → ℝ := fun s τ ↦ herglotzActionODE IQ L z₀ (C s) τ
  set ζ : ℝ → ℝ := herglotzActionODE IQ L z₀ c
  have hζ_smooth : ContDiffOn ℝ ∞ ζ (Ioo (-1) 2) :=
    contDiffOn_herglotzActionODE IQ hL hLip hc z₀
  have hsub_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsub_Icc : Icc (0 : ℝ) 1 ⊆ Icc (-1) 2 := fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hζ_cont : ContinuousOn ζ (Icc 0 1) := hζ_smooth.continuousOn.mono hsub_Ioo
  have htl_cont : Continuous (fun p : ℝ × ℝ ↦ tangentLift IQ (C p.1) p.2) :=
    (contMDiff_tangentLift_unc IQ hC_smooth).continuous
  obtain ⟨K₀, hK₀⟩ := (locallyUniformlyLipschitzInAction_iff IQ L).mp hLip
    ((fun p : ℝ × ℝ ↦ tangentLift IQ (C p.1) p.2) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2))
    ((isCompact_Icc.prod isCompact_Icc).image htl_cont)
  set K : ℝ := max K₀ 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  have hK_lip : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ τ ∈ Icc (-1 : ℝ) 2, ∀ z₁ z₂ : ℝ,
      |L (tangentLift IQ (C s) τ, z₁) - L (tangentLift IQ (C s) τ, z₂)| ≤ K * |z₁ - z₂| :=
    fun s hs τ hτ z₁ z₂ ↦ (hK₀ _ ⟨(s, τ), ⟨hs, hτ⟩, rfl⟩ z₁ z₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hΦ := contDiff_lagrangian_along_variation IQ hL hC_smooth
  let H : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ L (tangentLift IQ (C p.2.1) p.1, p.2.2)
  have hH : ContDiff ℝ ∞ H :=
    hΦ.comp ((((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).contDiff).prodMk
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).contDiff))
  have hHu_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (fun u ↦ H (p.2, u, ζ p.2)) p.1) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hsw : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H (q.1.1, q.2, q.1.2)) :=
      hH.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff).prodMk
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).contDiff.prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff)))
    exact (contDiff_partial_snd hsw).continuous.comp_continuousOn
      ((continuousOn_snd.prodMk (hζ_cont.comp continuousOn_snd mapsTo_snd_prod)).prodMk
        continuousOn_fst)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hHu_cont
  set M₁ : ℝ := max M₀ 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  have hΦ_lip_s : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      |H (τ, s, ζ τ) - H (τ, 0, ζ τ)| ≤ M₁ * |s| := fun s hs τ hτ ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsub_u : uIcc (0 : ℝ) s ⊆ Icc (-1 : ℝ) 1 :=
      OrdConnected.uIcc_subset inferInstance h0_mem hs
    have hd : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivWithinAt (fun u' ↦ H (τ, u', ζ τ))
        (deriv (fun u' ↦ H (τ, u', ζ τ)) u) (uIcc (0 : ℝ) s) u := fun u _ ↦
      ((hH.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
        (by simp) u).hasDerivAt.hasDerivWithinAt
    have hb : ∀ u ∈ uIcc (0 : ℝ) s, ‖deriv (fun u' ↦ H (τ, u', ζ τ)) u‖ ≤ M₁ := fun u hu ↦
      (hM₀ (u, τ) ⟨hsub_u hu, hτ⟩).trans (le_max_left _ _)
    simpa only [Real.norm_eq_abs, sub_zero] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 s)
        left_mem_uIcc right_mem_uIcc
  set B₁ : ℝ := M₁ * Real.exp K
  have hB₁_nonneg : 0 ≤ B₁ := by positivity
  have hZ_lip : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, |Z s τ - ζ τ| ≤ B₁ * |s| := by
    intro s hs τ hτ
    have hZ_cont : ContinuousOn (Z s) (Icc 0 1) :=
      (continuousOn_herglotzActionODE IQ hL.continuous hLip (hc_s s) z₀).mono hsub_Icc
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun x ↦ Z s x - ζ x)
      (f' := fun x ↦ H (x, s, Z s x) - H (x, 0, ζ x))
      (t₀ := 0) (δ := 0) (K := K) (ε := M₁ * |s|) ⟨le_rfl, zero_le_one⟩
      (hZ_cont.sub hζ_cont)
      (fun x hx ↦ by
        have hx01 := Ioo_subset_Icc_self hx
        have hd1 := hasDerivAt_herglotzActionODE IQ hL.continuous hLip (hc_s s) z₀ hx01
        have hd2 := hasDerivAt_herglotzActionODE IQ hL.continuous hLip hc z₀ hx01
        exact (hd1.sub hd2).congr_deriv (by dsimp only [Z, ζ, H]; rw [hC0_eq]))
      (by simp [Z, ζ, herglotzActionODE_zero])
      (fun x hx ↦ by
        have hx01 := Ioo_subset_Icc_self hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        calc |H (x, s, Z s x) - H (x, 0, ζ x)|
            ≤ |H (x, s, Z s x) - H (x, s, ζ x)| + |H (x, s, ζ x) - H (x, 0, ζ x)| :=
              abs_sub_le _ _ _
          _ ≤ K * |Z s x - ζ x| + M₁ * |s| :=
              add_le_add (hK_lip s hs x (hsub_Icc hx01) (Z s x) (ζ x)) (hΦ_lip_s s hs x hx01))
      τ hτ
    have hle1 : gronwallBound 0 K (M₁ * |s|) |τ - 0| ≤
        (M₁ * |s|) * |τ - 0| * Real.exp (K * |τ - 0|) :=
      TauCeti.gronwallBound_zero_le_mul_exp hK_nonneg (by positivity)
    have hτ_abs : |τ - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hτ.1]; exact hτ.2
    rw [Real.norm_eq_abs] at hgr
    refine (hgr.trans hle1).trans ?_
    calc (M₁ * |s|) * |τ - 0| * Real.exp (K * |τ - 0|)
        ≤ (M₁ * |s|) * 1 * Real.exp (K * 1) := by gcongr
      _ = B₁ * |s| := by dsimp [B₁]; rw [mul_one]; ring
  obtain ⟨M₂, hM₂, hrem⟩ := taylor2_remainder_bound hH hζ_cont hB₁_nonneg hZ_lip
  set ψ : ℝ → ℝ := herglotzVariationODE IQ L c ζ C
  set a : ℝ → ℝ := fun τ ↦ partialZ IQ L (tangentLift IQ c τ) (ζ τ)
  have ha_cont : ContinuousOn a (Icc 0 1) :=
    ((contDiff_partialZ_along_curve IQ hL hc).continuous.comp_continuousOn
      (continuousOn_id.prodMk hζ_smooth.continuousOn)).mono hsub_Ioo
  obtain ⟨Ka₀, hKa₀⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
  set Ka : ℝ := max Ka₀ 0
  have hKa_nonneg : 0 ≤ Ka := le_max_right _ _
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := fun x hx ↦
    (hasDerivAt_herglotzVariationODE IQ hL hc hζ_smooth.continuousOn hC_smooth
      (hsub_Ioo hx)).continuousAt.continuousWithinAt
  set C₂ : ℝ := M₂ * Real.exp Ka
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  have hR_bound : ∀ s ∈ Icc (-1 : ℝ) 1, |Z s t - ζ t - s * ψ t| ≤ C₂ * s ^ 2 := fun s hs ↦ by
    have hZ_cont : ContinuousOn (Z s) (Icc 0 1) :=
      (continuousOn_herglotzActionODE IQ hL.continuous hLip (hc_s s) z₀).mono hsub_Icc
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun τ ↦ Z s τ - ζ τ - s * ψ τ)
      (f' := fun τ ↦ H (τ, s, Z s τ) - H (τ, 0, ζ τ) -
        s * (deriv (fun u ↦ H (τ, u, ζ τ)) 0 + a τ * ψ τ))
      (t₀ := 0) (δ := 0) (K := Ka) (ε := M₂ * s ^ 2) ⟨le_rfl, zero_le_one⟩
      ((hZ_cont.sub hζ_cont).sub (continuousOn_const.mul hψ_cont))
      (fun τ hτ ↦ by
        have hτ01 := Ioo_subset_Icc_self hτ
        have hdZ := hasDerivAt_herglotzActionODE IQ hL.continuous hLip (hc_s s) z₀ hτ01
        have hdζ := hasDerivAt_herglotzActionODE IQ hL.continuous hLip hc z₀ hτ01
        have hdψ := hasDerivAt_herglotzVariationODE IQ hL hc hζ_smooth.continuousOn hC_smooth
          (hsub_Ioo hτ01)
        exact ((hdZ.sub hdζ).sub (hdψ.const_mul s)).congr_deriv
          (by dsimp only [Z, ζ, ψ, H, a]; rw [hC0_eq]))
      (by simp [Z, ζ, ψ, herglotzActionODE_zero])
      (fun τ hτ ↦ by
        have hτ01 := Ioo_subset_Icc_self hτ
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hsplit : H (τ, s, Z s τ) - H (τ, 0, ζ τ) -
            s * (deriv (fun u ↦ H (τ, u, ζ τ)) 0 + a τ * ψ τ) =
            a τ * (Z s τ - ζ τ - s * ψ τ) +
              (H (τ, s, Z s τ) - H (τ, 0, ζ τ) - s * deriv (fun u ↦ H (τ, u, ζ τ)) 0 -
                (Z s τ - ζ τ) * a τ) := by ring
        rw [hsplit]
        have ha_eq : a τ = deriv (fun z ↦ H (τ, 0, z)) (ζ τ) := by
          dsimp only [a, H]
          rw [hC0_eq, partialZ_apply]
        have ha_le : |a τ| ≤ Ka := by
          simpa only [Real.norm_eq_abs] using (hKa₀ τ hτ01).trans (le_max_left _ _)
        calc |a τ * (Z s τ - ζ τ - s * ψ τ) +
              (H (τ, s, Z s τ) - H (τ, 0, ζ τ) - s * deriv (fun u ↦ H (τ, u, ζ τ)) 0 -
                (Z s τ - ζ τ) * a τ)|
            ≤ |a τ| * |Z s τ - ζ τ - s * ψ τ| +
              |H (τ, s, Z s τ) - H (τ, 0, ζ τ) - s * deriv (fun u ↦ H (τ, u, ζ τ)) 0 -
                (Z s τ - ζ τ) * a τ| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul])
          _ ≤ Ka * |Z s τ - ζ τ - s * ψ τ| + M₂ * s ^ 2 := by
              gcongr
              rw [ha_eq]
              exact hrem s hs τ hτ01)
      t ht
    have hle1 : gronwallBound 0 Ka (M₂ * s ^ 2) |t - 0| ≤
        (M₂ * s ^ 2) * |t - 0| * Real.exp (Ka * |t - 0|) :=
      TauCeti.gronwallBound_zero_le_mul_exp hKa_nonneg (by positivity)
    have ht_abs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    rw [Real.norm_eq_abs] at hgr
    refine (hgr.trans hle1).trans ?_
    calc (M₂ * s ^ 2) * |t - 0| * Real.exp (Ka * |t - 0|)
        ≤ (M₂ * s ^ 2) * 1 * Real.exp (Ka * 1) := by gcongr
      _ = C₂ * s ^ 2 := by dsimp [C₂]; rw [mul_one]; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set δ : ℝ := min 1 (ε / (C₂ + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with s hs_ball
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs_ball
  have hs_mem : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hs_ball.le.trans (min_le_left _ _))
  have hs_eps : |s| ≤ ε / (C₂ + 1) := hs_ball.le.trans (min_le_right _ _)
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, hC0_eq]
  change |Z s t - ζ t - s * ψ t| ≤ ε * |s|
  calc |Z s t - ζ t - s * ψ t|
      ≤ C₂ * s ^ 2 := hR_bound s hs_mem
    _ = (C₂ * |s|) * |s| := by
        have hsq : s ^ 2 = |s| * |s| := by rw [← sq, sq_abs]
        rw [hsq]
        dsimp only [C₂]
        ring
    _ ≤ ((C₂ + 1) * (ε / (C₂ + 1))) * |s| := by
        gcongr
        linarith
    _ = ε * |s| := by
        rw [mul_div_cancel₀ _ (by positivity)]

/-- Integral formula for the variation of `contactActionFunctional` along a fixed-endpoint
variation. -/
theorem deriv_contactActionFunctional_eq {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ)
    {C : ℝ → ℝ → Q} (hC : IsFixedEndpointVariation IQ c C) :
    deriv (fun s ↦ contactActionFunctional IQ L z₀ (C s)) 0 =
      (herglotzIntegratingFactor IQ L c (herglotzActionODE IQ L z₀ c) 1)⁻¹ *
        ∫ τ in (0 : ℝ)..1,
          herglotzIntegratingFactor IQ L c (herglotzActionODE IQ L z₀ c) τ *
            deriv (fun s ↦ L (tangentLift IQ (C s) τ, herglotzActionODE IQ L z₀ c τ)) 0 := by
  have hd1 := hasDerivAt_herglotzActionODE_variation IQ hL hLip hc z₀ hC ⟨zero_le_one, le_rfl⟩
  have hfun : (fun s ↦ contactActionFunctional IQ L z₀ (C s)) =
      fun s ↦ herglotzActionODE IQ L z₀ (C s) 1 - z₀ := by
    ext s
    rw [contactActionFunctional_apply, herglotzActionODE_zero]
  rw [hfun, (hd1.sub_const z₀).deriv, herglotzVariationODE_apply]

/-- Smoothness of `qChart` on `c ⁻¹' (chartAt HQ q₀).source`. -/
theorem contDiffOn_qChart {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (q₀ : Q) :
    ContDiffOn ℝ ∞ (qChart IQ c q₀) (c ⁻¹' (chartAt HQ q₀).source) := by
  rw [qChart_def]
  have hm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EQ) ∞ (fun t ↦ extChartAt IQ q₀ (c t))
      (c ⁻¹' (chartAt HQ q₀).source) :=
    (contMDiffOn_extChartAt (I := IQ) (x := q₀)).comp
      (hc.contMDiffOn (s := c ⁻¹' (chartAt HQ q₀).source)) fun _ ht ↦ ht
  exact contMDiffOn_iff_contDiffOn.mp hm

/-- Smoothness of `vChart` on `c ⁻¹' (chartAt HQ q₀).source`. -/
theorem contDiffOn_vChart {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (q₀ : Q) :
    ContDiffOn ℝ ∞ (vChart IQ c q₀) (c ⁻¹' (chartAt HQ q₀).source) := by
  have hopen : IsOpen (c ⁻¹' (chartAt HQ q₀).source) :=
    (chartAt HQ q₀).open_source.preimage hc.continuous
  have hderiv : ContDiffOn ℝ ∞ (deriv (qChart IQ c q₀)) (c ⁻¹' (chartAt HQ q₀).source) :=
    (contDiffOn_qChart IQ hc q₀).deriv_of_isOpen hopen (by simp)
  exact hderiv.congr fun t ht ↦
    vChart_eq_deriv_qChart IQ ((hc.contMDiffAt (x := t)).mdifferentiableAt (by simp)) ht

/-- Smoothness of `partialQ` on `((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ` for boundaryless
`IQ`. -/
theorem contDiffOn_partialQ [IQ.Boundaryless] {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L) (q₀ : Q) :
    ContDiffOn ℝ ∞ (fun p : (EQ × EQ) × ℝ ↦ partialQ IQ L q₀ p.1.1 p.1.2 p.2)
      (((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ) := by
  set G : (EQ × EQ) × ℝ → ℝ := fun p ↦ chartL IQ L q₀ p.1.1 p.1.2 p.2
  set U : Set ((EQ × EQ) × ℝ) := ((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ
  have hU : IsOpen U := ((isOpen_extChartAt_target q₀).prod isOpen_univ).prod isOpen_univ
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_chartL IQ hL q₀
  let ι₁ : EQ →L[ℝ] (EQ × EQ) × ℝ := (ContinuousLinearMap.inl ℝ EQ EQ).prod 0
  have hfd : ContDiffOn ℝ ∞ (fun p ↦ (fderiv ℝ G p).comp ι₁) U :=
    (ι₁.precomp ℝ).contDiff.comp_contDiffOn (hG.fderiv_of_isOpen hU (by simp))
  refine hfd.congr fun p hp ↦ ?_
  have hdG : HasFDerivAt G (fderiv ℝ G p) p :=
    ((hG p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt
  have hpath : HasFDerivAt (fun q' : EQ ↦ ((q', p.1.2), p.2)) ι₁ p.1.1 :=
    ((hasFDerivAt_id p.1.1).prodMk (hasFDerivAt_const p.1.2 p.1.1)).prodMk
      (hasFDerivAt_const p.2 p.1.1)
  rw [partialQ_apply]
  exact (hdG.comp p.1.1 hpath).fderiv

/-- Smoothness of `partialV` on `((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ` for boundaryless
`IQ`. -/
theorem contDiffOn_partialV [IQ.Boundaryless] {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L) (q₀ : Q) :
    ContDiffOn ℝ ∞ (fun p : (EQ × EQ) × ℝ ↦ partialV IQ L q₀ p.1.1 p.1.2 p.2)
      (((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ) := by
  set G : (EQ × EQ) × ℝ → ℝ := fun p ↦ chartL IQ L q₀ p.1.1 p.1.2 p.2
  set U : Set ((EQ × EQ) × ℝ) := ((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ
  have hU : IsOpen U := ((isOpen_extChartAt_target q₀).prod isOpen_univ).prod isOpen_univ
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_chartL IQ hL q₀
  let ι₂ : EQ →L[ℝ] (EQ × EQ) × ℝ := (ContinuousLinearMap.inr ℝ EQ EQ).prod 0
  have hfd : ContDiffOn ℝ ∞ (fun p ↦ (fderiv ℝ G p).comp ι₂) U :=
    (ι₂.precomp ℝ).contDiff.comp_contDiffOn (hG.fderiv_of_isOpen hU (by simp))
  refine hfd.congr fun p hp ↦ ?_
  have hdG : HasFDerivAt G (fderiv ℝ G p) p :=
    ((hG p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt
  have hpath : HasFDerivAt (fun v' : EQ ↦ ((p.1.1, v'), p.2)) ι₂ p.1.2 :=
    ((hasFDerivAt_const p.1.1 p.1.2).prodMk (hasFDerivAt_id p.1.2)).prodMk
      (hasFDerivAt_const p.2 p.1.2)
  rw [partialV_apply]
  exact (hdG.comp p.1.2 hpath).fderiv

end WithManifoldODE

end LinearizedVariationODE

end Papers.arxiv_2211_17058
