module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fakhr-dine Nhari, Mohamed Rossafi,
   "Continuous relay fusion frame in Hilbert spaces", arXiv:2212.14708v1,
   https://arxiv.org/abs/2212.14708. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GavrutaProjection
public import PaperLib.Analysis.InnerProductSpace.WeakIntegral
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Papers.arxiv_2212_14708.FrameOperators

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Continuous Canonical Dual and Parseval Square-Root Relay Fusion Frames

Formalization of the first half of Subsection 3.3 (`main.tex`,
lines 323--379, `arXiv:2212.14708v1`):

* The continuous canonical dual continuous relay fusion frame
  `\mathring{\mathcal{R}} = (\mathring{W}_w, V_{w,v}, \mathring{\Lambda}_w, \alpha_{w,v})` with
  `\mathring{W}_w = S_{\mathcal{R}}^{-1} W_w` (`canonicalDualSubspace`) and
  `\mathring{\Lambda}_w = \Lambda_w \pi_{W_w} S_{\mathcal{R}}^{-1}` (`canonicalDualOp`), together
  with Găvruță's projection cancellation (`canonicalDualOp_starProjection_canonicalDualSubspace`)
  and strong/section measurability (`stronglyMeasurableSubspace_canonicalDualSubspace`,
  `isMeasurableSection_canonicalDualOp_apply`).
* Frame bounds `(B⁻¹, B / A²)` (unconditional) and `(B⁻¹, B ‖S_R⁻¹‖²)` (on nontrivial `H`) for
  `\mathring{\mathcal{R}}` (`canonicalDual_isContinuousRelayFusionFrameWithBounds`,
  `canonicalDual_isContinuousRelayFusionFrameWithBounds_opNorm`,
  `canonicalDual_isContinuousRelayFusionFrame`).
* Operator factorizations `S_{\mathring{\mathcal{R}}} = S_{\mathcal{R}}^{-1}`,
  `S_{\mathcal{R}} S_{\mathring{\mathcal{R}}} = I_H`,
  `T_{\mathcal{R}}^* T_{\mathring{\mathcal{R}}} = I_H`, and both weak-integral dual reconstruction
  formulas (`canonicalDualFrameCLM_eq_ringInverse`, `relayFrameCLM_comp_canonicalDualFrameCLM`,
  `relaySynthesisCLM_comp_canonicalDualAnalysisCLM`, `canonicalDual_reconstruction_left`,
  `canonicalDual_reconstruction_right`).
* Repaired minimal-norm Pythagorean identities in unweighted and `\alpha^2`-weighted forms
  (`canonicalDual_minimal_norm`, `canonicalDual_minimal_norm_weighted`), plus a genuine-carrier
  counterexample to the printed `\alpha_{w,v}^2` exponent mismatch
  (`counterexample_thm3_6_alpha_sq_typo`).
* The Parseval continuous relay fusion frame built from `S_{\mathcal{R}}^{-1/2}` via
  `ContinuousLinearMap.invSqrt` (`parsevalDualSubspace`, `parsevalDualOp`,
  `parsevalDual_isParsevalContinuousRelayFusionFrame`, `parsevalDualFrameCLM_eq_id`), plus a
  genuine-carrier counterexample refuting the positive `+1/2` exponent printed in the concluding
  line (`counterexample_ex3_7_sqrt_not_parseval`).

## Source correspondence

From `main.tex`:

* Section 3, Subsection 3.3 definition (`main.tex:323-325`):
  `canonicalDualSubspace`, `canonicalDualOp`,
  `canonicalDualOp_starProjection_canonicalDualSubspace`,
  `stronglyMeasurableSubspace_canonicalDualSubspace`, `isMeasurableSection_canonicalDualOp_apply`.
* Section 3, Theorem 3.4 (`main.tex:326-342`):
  `canonicalDual_isContinuousRelayFusionFrameWithBounds`,
  `canonicalDual_isContinuousRelayFusionFrameWithBounds_opNorm`,
  `canonicalDual_isContinuousRelayFusionFrame`.
* Section 3, Theorem 3.5 (`main.tex:343-359`):
  `canonicalDualAnalysisCLM_eq`, `canonicalDualSynthesisCLM_eq`,
  `canonicalDualFrameCLM_eq_ringInverse`, `relayFrameCLM_comp_canonicalDualFrameCLM`,
  `canonicalDualFrameCLM_comp_relayFrameCLM`, `relaySynthesisCLM_comp_canonicalDualAnalysisCLM`,
  `canonicalDualSynthesisCLM_comp_relayAnalysisCLM`, `canonicalDual_reconstruction_left`,
  `canonicalDual_reconstruction_right`.
* Section 3, Theorem 3.6 (`main.tex:360-372`):
  `canonicalDual_minimal_norm`, `canonicalDual_minimal_norm_weighted`,
  `counterexample_thm3_6_alpha_sq_typo`.
* Section 3, Example 3.7 (`main.tex:373-379`):
  `isStrictlyPositive_relayFrameCLM`, `parsevalDualSubspace`, `parsevalDualOp`,
  `parsevalDual_isParsevalContinuousRelayFusionFrame`, `parsevalDualFrameCLM_eq_id`,
  `counterexample_ex3_7_sqrt_not_parseval`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate GavrutaProjection
open scoped Papers.arxiv_2212_14708

namespace Papers.arxiv_2212_14708

section CanonicalDual

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

/-! ### Internal Measurability, Synthesis, and Invertibility Helpers -/

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)]
  [∀ w, CompleteSpace (K w)] in
private lemma starProjection_congr_aux {U V : Submodule ℂ H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h
  rfl

omit [CompleteSpace H] [MeasurableSpace Ω₁] [∀ w, CompleteSpace (K w)] in
private lemma isMeasurableSection_apply_stronglyMeasurable {eK : ℕ → ∀ w : Ω, K w}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} (hΛ : ∀ g : H, IsMeasurableSection eK (fun w ↦ Λ w g))
    {u : Ω → H} (hu : StronglyMeasurable u) :
    IsMeasurableSection eK (fun w ↦ Λ w (u w)) :=
  (isMeasurableSection_iff _ _).mpr fun m ↦ by
    classical
    induction u, hu using StronglyMeasurable.induction' with
    | const c => exact (isMeasurableSection_iff _ _).mp (hΛ c) m
    | @pcw f g s _ _ hs ihf ihg =>
      have heq : (fun w : Ω ↦ ⟪eK m w, Λ w (s.piecewise f g w)⟫_ℂ) =
          s.piecewise (fun w ↦ ⟪eK m w, Λ w (f w)⟫_ℂ) (fun w ↦ ⟪eK m w, Λ w (g w)⟫_ℂ) := by
        ext w; by_cases hw : w ∈ s <;> simp [hw]
      rw [heq]
      exact ihf.piecewise hs ihg
    | lim f hf ih hlim =>
      refine measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr fun w ↦ ?_)
      have hcont : Continuous fun y : H ↦ ⟪eK m w, Λ w y⟫_ℂ :=
        continuous_const.inner (Λ w).continuous
      exact (hcont.tendsto _).comp (hlim w)

private lemma relaySynthesis_weakIntegral_aux {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {B : ℝ}
    (hB : IsContinuousRelayFusionBesselWithBound eK W V Λ α μ κ B)
    (g : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hg : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) g) :
    let F : Ω × Ω₁ → H := fun p ↦ (α p.1 p.2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (g p : K p.1))
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) F ∧
      relaySynthesisCLM heK hB (DirectIntegralL2.mk
        (isFundamentalMeasurableSeq_fiberSubspaceSeq heK hB.stronglyMeasurableFiberSubspace)
        (μ ⊗ₘ κ) g hg) = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) F := by
  intro F
  let heV := isFundamentalMeasurableSeq_fiberSubspaceSeq heK hB.stronglyMeasurableFiberSubspace
  let G := DirectIntegralL2.mk heV (μ ⊗ₘ κ) g hg
  have hinner_pt (h : H) (p : Ω × Ω₁) :
      ⟪F p, h⟫_ℂ = ⟪g p, genRelaySection W V (fun w _ ↦ Λ w) α h p⟫_ℂ := by
    dsimp only [F]
    have hgp : (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection (g p : K p.1) = (g p : K p.1) :=
      Submodule.starProjection_eq_self_iff.mpr (g p).2
    change ⟪(α p.1 p.2 : ℂ) •
        (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (g p : K p.1)), h⟫_ℂ =
      ⟪(g p : K p.1), ((genRelaySection W V (fun w _ ↦ Λ w) α h p :
        (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)⟫_ℂ
    rw [coe_genRelaySection, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_left,
      ← Submodule.inner_starProjection_left_eq_right, hgp]
  have hinner_int (h : H) :
      ∫ p, ⟪F p, h⟫_ℂ ∂(μ ⊗ₘ κ) = ⟪relaySynthesisCLM heK hB G, h⟫_ℂ := by
    simp_rw [hinner_pt h]
    rw [relaySynthesisCLM_def, ContinuousLinearMap.adjoint_inner_left, relayAnalysisCLM_def,
      genRelayAnalysisCLM_apply]
    exact (inner_mk_mk heV (μ ⊗ₘ κ) g (genRelaySection W V (fun w _ ↦ Λ w) α h) hg
      (hB.toGen.isSquareIntegrableSection heK h)).symm
  have hw_bd : InnerProductSpace.WeaklyIntegrableWithBound ℂ (μ ⊗ₘ κ) F
      (‖relaySynthesisCLM heK hB G‖) := by
    refine ⟨norm_nonneg _, fun h ↦ ?_, fun h ↦ ?_⟩
    · simp_rw [hinner_pt h]
      exact heV.integrable_inner hg (hB.toGen.isSquareIntegrableSection heK h)
    · rw [hinner_int h]
      exact norm_inner_le_norm _ _
  exact ⟨hw_bd.weaklyIntegrable,
    InnerProductSpace.eq_weakIntegral_of_forall_inner_eq ℂ hw_bd.weaklyIntegrable fun h ↦
      (hinner_int h).symm⟩

section FrameDual

variable {eK : ℕ → ∀ w : Ω, K w} {W : Ω → ClosedSubmodule ℂ H}
  {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
  {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B : ℝ}

private lemma isUnit_relayFrameCLM_aux (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsUnit (relayFrameCLM heK hR.toBessel) :=
  ContinuousLinearMap.isUnit_of_re_inner_bounds (isSelfAdjoint_relayFrameCLM heK hR.toBessel)
    hR.lower_pos hR.le
    (fun x ↦ (hR.lower_le x).trans_eq (re_inner_relayFrameCLM_self heK hR.toBessel x).symm)
    (fun x ↦ (re_inner_relayFrameCLM_self heK hR.toBessel x).trans_le (hR.le_upper x))

private lemma norm_ringInverse_relayFrameCLM_le_aux (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    ‖Ring.inverse (relayFrameCLM heK hR.toBessel)‖ ≤ A⁻¹ :=
  ContinuousLinearMap.opNorm_ringInverse_le_of_re_inner_bounds
    (isSelfAdjoint_relayFrameCLM heK hR.toBessel) hR.lower_pos hR.le
    (fun x ↦ (hR.lower_le x).trans_eq (re_inner_relayFrameCLM_self heK hR.toBessel x).symm)
    (fun x ↦ (re_inner_relayFrameCLM_self heK hR.toBessel x).trans_le (hR.le_upper x))

private lemma relayFrameCLM_comp_ringInverse_aux (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (relayFrameCLM heK hR.toBessel).comp (Ring.inverse (relayFrameCLM heK hR.toBessel)) =
      ContinuousLinearMap.id ℂ H :=
  Ring.mul_inverse_cancel (relayFrameCLM heK hR.toBessel) (isUnit_relayFrameCLM_aux heK hR)

private lemma ringInverse_comp_relayFrameCLM_aux (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (Ring.inverse (relayFrameCLM heK hR.toBessel)).comp (relayFrameCLM heK hR.toBessel) =
      ContinuousLinearMap.id ℂ H :=
  Ring.inverse_mul_cancel (relayFrameCLM heK hR.toBessel) (isUnit_relayFrameCLM_aux heK hR)

private lemma relayFrameCLM_apply_ringInverse_aux (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    relayFrameCLM heK hR.toBessel (Ring.inverse (relayFrameCLM heK hR.toBessel) f) = f :=
  DFunLike.congr_fun (relayFrameCLM_comp_ringInverse_aux heK hR) f

private lemma ringInverse_apply_relayFrameCLM_aux (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    Ring.inverse (relayFrameCLM heK hR.toBessel) (relayFrameCLM heK hR.toBessel f) = f :=
  DFunLike.congr_fun (ringInverse_comp_relayFrameCLM_aux heK hR) f

private lemma adjoint_ringInverse_relayFrameCLM_aux (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (Ring.inverse (relayFrameCLM heK hR.toBessel)).adjoint =
      Ring.inverse (relayFrameCLM heK hR.toBessel) :=
  (ContinuousLinearMap.isSelfAdjoint_ringInverse
    (isSelfAdjoint_relayFrameCLM heK hR.toBessel)).adjoint_eq

/-- Private `ContinuousLinearEquiv` bundling `S_R` with `Ring.inverse S_R` so that
`(e.symm : H →L[ℂ] H) = Ring.inverse S_R` definitionally. -/
private def relayFrameCLE (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.equivOfInverse
    (relayFrameCLM heK hR.toBessel)
    (Ring.inverse (relayFrameCLM heK hR.toBessel))
    (fun f ↦ ringInverse_apply_relayFrameCLM_aux heK hR f)
    (fun f ↦ relayFrameCLM_apply_ringInverse_aux heK hR f)

/-! ### Canonical Dual Definitions and Găvruță Projection Identities (`main.tex:324`) -/

/-- Canonical dual subspace family `\mathring{W}_w = S_{\mathcal{R}}^{-1} W_w` (`main.tex:324`),
bundled as a `ClosedSubmodule ℂ H` via closedness of images under continuous linear equivalences. -/
def canonicalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) :
    ClosedSubmodule ℂ H where
  toSubmodule := (W w : Submodule ℂ H).map
    (Ring.inverse (relayFrameCLM heK hR.toBessel)).toLinearMap
  isClosed' := (relayFrameCLE heK hR).symm.isClosed_map (W w).isClosed

@[simp, grind =]
theorem coe_canonicalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) :
    (canonicalDualSubspace heK hR w : Submodule ℂ H) =
      (W w : Submodule ℂ H).map (Ring.inverse (relayFrameCLM heK hR.toBessel)).toLinearMap := by
  rfl

/-- Canonical dual relay operator family `\mathring{\Lambda}_w = \Lambda_w \pi_{W_w} S_R^{-1}`
(`main.tex:324`). -/
def canonicalDualOp (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) : H →L[ℂ] K w :=
  (Λ w).comp ((W w : Submodule ℂ H).starProjection.comp
    (Ring.inverse (relayFrameCLM heK hR.toBessel)))

/-- Definitional equation for `canonicalDualOp`. -/
theorem canonicalDualOp_def (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) :
    canonicalDualOp heK hR w =
      (Λ w).comp ((W w : Submodule ℂ H).starProjection.comp
        (Ring.inverse (relayFrameCLM heK hR.toBessel))) := by
  rfl

@[simp, grind =]
theorem canonicalDualOp_apply (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) (f : H) :
    canonicalDualOp heK hR w f =
      Λ w ((W w : Submodule ℂ H).starProjection
        (Ring.inverse (relayFrameCLM heK hR.toBessel) f)) := by
  rfl

/-- Găvruță projection cancellation for the canonical dual relay operator (`main.tex:332`):
`\mathring{\Lambda}_w (\pi_{\mathring{W}_w} f) = \Lambda_w (\pi_{W_w} (S_{\mathcal{R}}^{-1} f))`. -/
theorem canonicalDualOp_starProjection_canonicalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) (f : H) :
    canonicalDualOp heK hR w ((canonicalDualSubspace heK hR w : Submodule ℂ H).starProjection f) =
      Λ w ((W w : Submodule ℂ H).starProjection
        (Ring.inverse (relayFrameCLM heK hR.toBessel) f)) := by
  let Q : H ≃L[ℂ] H := (relayFrameCLE heK hR).symm
  have hQ_coe : (Q : H →L[ℂ] H) = Ring.inverse (relayFrameCLM heK hR.toBessel) := rfl
  have hQ_adj : (Q : H →L[ℂ] H).adjoint = Ring.inverse (relayFrameCLM heK hR.toBessel) := by
    rw [hQ_coe, adjoint_ringInverse_relayFrameCLM_aux heK hR]
  have hproj : ((W w : Submodule ℂ H).map (Q : H →ₗ[ℂ] H)).starProjection =
      (canonicalDualSubspace heK hR w : Submodule ℂ H).starProjection :=
    starProjection_congr_aux rfl
  have hgav := DFunLike.congr_fun (Q.starProjection_comp_adjoint_eq (W w : Submodule ℂ H)) f
  simp only [ContinuousLinearMap.comp_apply, hQ_adj, hproj] at hgav
  rw [canonicalDualOp_apply, ← hgav]

/-- Adjoint formula `\mathring{\Lambda}_w^* = S_R^{-1} \pi_{W_w} \Lambda_w^*` and projection
absorption `\pi_{\mathring{W}_w} (\mathring{\Lambda}_w^* y) = S_R^{-1} (\pi_{W_w} (\Lambda_w^* y))`
(`main.tex:352`). -/
theorem starProjection_canonicalDualSubspace_adjoint_canonicalDualOp
    (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) (y : K w) :
    (canonicalDualSubspace heK hR w : Submodule ℂ H).starProjection
        ((canonicalDualOp heK hR w).adjoint y) =
      Ring.inverse (relayFrameCLM heK hR.toBessel)
        ((W w : Submodule ℂ H).starProjection ((Λ w).adjoint y)) := by
  have hadj : (canonicalDualOp heK hR w).adjoint y =
      Ring.inverse (relayFrameCLM heK hR.toBessel)
        ((W w : Submodule ℂ H).starProjection ((Λ w).adjoint y)) := by
    rw [canonicalDualOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      (isSelfAdjoint_starProjection _).adjoint_eq, adjoint_ringInverse_relayFrameCLM_aux heK hR]
    rfl
  rw [hadj, Submodule.starProjection_eq_self_iff, coe_canonicalDualSubspace]
  exact ⟨(W w : Submodule ℂ H).starProjection ((Λ w).adjoint y),
    Submodule.starProjection_apply_mem _ _, rfl⟩

/-- Strong subspace measurability of `canonicalDualSubspace heK hR`. -/
theorem stronglyMeasurableSubspace_canonicalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    InnerProductSpace.StronglyMeasurableSubspace (canonicalDualSubspace heK hR) :=
  InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun f ↦ by
    have hsm := MeasureTheory.stronglyMeasurable_starProjection_map (relayFrameCLE heK hR).symm
      (fun w ↦ (W w : Submodule ℂ H)) hR.stronglyMeasurableSubspace.stronglyMeasurable f
    have hproj : ∀ w : Ω,
        (((W w : Submodule ℂ H).map ((relayFrameCLE heK hR).symm : H →ₗ[ℂ] H)).starProjection f) =
          (canonicalDualSubspace heK hR w : Submodule ℂ H).starProjection f := fun w ↦
      DFunLike.congr_fun (starProjection_congr_aux rfl) f
    simpa only [hproj] using hsm

/-- Section measurability of `w ↦ canonicalDualOp heK hR w f` for every `f : H`. -/
theorem isMeasurableSection_canonicalDualOp_apply (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    IsMeasurableSection eK (fun w ↦ canonicalDualOp heK hR w f) :=
  isMeasurableSection_apply_stronglyMeasurable hR.isMeasurableSection_apply
    (hR.stronglyMeasurableSubspace.stronglyMeasurable
      (Ring.inverse (relayFrameCLM heK hR.toBessel) f))

/-! ### Theorem 3.4: Frame Bounds for the Canonical Dual (`main.tex:326-342`) -/

private lemma canonicalDual_integrable_and_bounds (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    let g : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 ^ 2 *
      ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (canonicalDualOp heK hR p.1
          ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
    Integrable g (μ ⊗ₘ κ) ∧
      B⁻¹ * ‖f‖ ^ 2 ≤ ∫ p, g p ∂(μ ⊗ₘ κ) ∧
      ∫ p, g p ∂(μ ⊗ₘ κ) ≤ B * ‖Ring.inverse (relayFrameCLM heK hR.toBessel)‖ ^ 2 * ‖f‖ ^ 2 := by
  intro g
  set S_inv := Ring.inverse (relayFrameCLM heK hR.toBessel)
  have hg_eq : g = fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 *
      ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection (S_inv f)))‖ ^ 2 := by
    ext p
    dsimp only [g]
    rw [canonicalDualOp_starProjection_canonicalDualSubspace]
  have hint : Integrable g (μ ⊗ₘ κ) := by
    rw [hg_eq]
    exact hR.integrable (S_inv f)
  have hup : ∫ p, g p ∂(μ ⊗ₘ κ) ≤ B * ‖S_inv‖ ^ 2 * ‖f‖ ^ 2 := by
    rw [hg_eq]
    calc
      (∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection (S_inv f)))‖ ^ 2 ∂(μ ⊗ₘ κ))
          ≤ B * ‖S_inv f‖ ^ 2 := hR.le_upper (S_inv f)
      _ ≤ B * (‖S_inv‖ * ‖f‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (S_inv.le_opNorm f) 2) hR.upper_pos.le
      _ = B * ‖S_inv‖ ^ 2 * ‖f‖ ^ 2 := by ring
  have hlo : B⁻¹ * ‖f‖ ^ 2 ≤ ∫ p, g p ∂(μ ⊗ₘ κ) := by
    by_cases hf : f = 0
    · simp only [hf, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have hf_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      have hB_pos : 0 < B := hR.upper_pos
      have hpair : ⟪relayFrameCLM heK hR.toBessel (S_inv f), f⟫_ℂ =
          ⟪relayAnalysisCLM heK hR.toBessel (S_inv f), relayAnalysisCLM heK hR.toBessel f⟫_ℂ :=
        inner_relayFrameCLM_left heK hR.toBessel (S_inv f) f
      rw [relayFrameCLM_apply_ringInverse_aux heK hR f] at hpair
      have hnorm4 : (‖f‖ ^ 2) ^ 2 ≤
          (∫ p, g p ∂(μ ⊗ₘ κ)) * (B * ‖f‖ ^ 2) := by
        calc
          (‖f‖ ^ 2) ^ 2 = ‖⟪f, f⟫_ℂ‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
          _ = ‖⟪relayAnalysisCLM heK hR.toBessel (S_inv f),
                relayAnalysisCLM heK hR.toBessel f⟫_ℂ‖ ^ 2 := by rw [hpair]
          _ ≤ (‖relayAnalysisCLM heK hR.toBessel (S_inv f)‖ *
                ‖relayAnalysisCLM heK hR.toBessel f‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
          _ = ‖relayAnalysisCLM heK hR.toBessel (S_inv f)‖ ^ 2 *
                ‖relayAnalysisCLM heK hR.toBessel f‖ ^ 2 := mul_pow _ _ 2
          _ = (∫ p, g p ∂(μ ⊗ₘ κ)) * ‖relayAnalysisCLM heK hR.toBessel f‖ ^ 2 := by
              rw [norm_relayAnalysisCLM_sq, hg_eq]
          _ ≤ (∫ p, g p ∂(μ ⊗ₘ κ)) * (B * ‖f‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_
                (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
              rw [norm_relayAnalysisCLM_sq]
              exact hR.le_upper f
      have hstep : ‖f‖ ^ 2 ≤ (∫ p, g p ∂(μ ⊗ₘ κ)) * B := by nlinarith
      exact (inv_mul_le_iff₀ hB_pos).mpr (by linarith)
  exact ⟨hint, hlo, hup⟩

/-- **Theorem 3.4** (`main.tex:326-342`): For any `(A, B)`-continuous relay fusion frame
`\mathcal{R}`, the canonical dual `\mathring{\mathcal{R}}` is a `(B⁻¹, B / A²)`-continuous relay
fusion frame for `H` (valid unconditionally for all Hilbert spaces `H`, including `Subsingleton H`).
-/
theorem canonicalDual_isContinuousRelayFusionFrameWithBounds (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsContinuousRelayFusionFrameWithBounds eK (canonicalDualSubspace heK hR) V
      (canonicalDualOp heK hR) α μ κ B⁻¹ (B / A ^ 2) := by
  have hA : 0 < A := hR.lower_pos
  have hB : 0 < B := hR.upper_pos
  have hle_bounds : B⁻¹ ≤ B / A ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hB (sq_pos_of_pos hA)]
    nlinarith [hR.le]
  have hnorm_inv : ‖Ring.inverse (relayFrameCLM heK hR.toBessel)‖ ^ 2 ≤ (A⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_ringInverse_relayFrameCLM_le_aux heK hR) 2
  rw [isContinuousRelayFusionFrameWithBounds_iff]
  refine ⟨hR.sfinite, hR.isSFiniteKernel, isMeasurableSection_canonicalDualOp_apply heK hR,
    stronglyMeasurableSubspace_canonicalDualSubspace heK hR, hR.stronglyMeasurableFiberSubspace,
    hR.measurable_weight, hR.weight_pos, inv_pos.mpr hB, hle_bounds, fun f ↦ ?_⟩
  obtain ⟨hint, hlo, hup⟩ := canonicalDual_integrable_and_bounds heK hR f
  refine ⟨hint, hlo, hup.trans ?_⟩
  calc
    B * ‖Ring.inverse (relayFrameCLM heK hR.toBessel)‖ ^ 2 * ‖f‖ ^ 2
        ≤ B * (A⁻¹) ^ 2 * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_inv hB.le) (sq_nonneg _)
    _ = B / A ^ 2 * ‖f‖ ^ 2 := by rw [inv_pow, div_eq_mul_inv]

/-- Existential frame corollary of **Theorem 3.4** (`main.tex:326-328`). -/
theorem canonicalDual_isContinuousRelayFusionFrame (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsContinuousRelayFusionFrame eK (canonicalDualSubspace heK hR) V
      (canonicalDualOp heK hR) α μ κ :=
  (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).isContinuousRelayFusionFrame

/-- Operator-norm form of **Theorem 3.4** (`main.tex:332, 340`) on nontrivial Hilbert spaces `H`,
with exact bounds `B⁻¹` and `B * ‖Ring.inverse S_R‖ ^ 2`. -/
theorem canonicalDual_isContinuousRelayFusionFrameWithBounds_opNorm [Nontrivial H]
    (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsContinuousRelayFusionFrameWithBounds eK (canonicalDualSubspace heK hR) V
      (canonicalDualOp heK hR) α μ κ B⁻¹
      (B * ‖Ring.inverse (relayFrameCLM heK hR.toBessel)‖ ^ 2) := by
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  have hf₀_pos : 0 < ‖f₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf₀)
  obtain ⟨_, hlo₀, hup₀⟩ := canonicalDual_integrable_and_bounds heK hR f₀
  have hle_op : B⁻¹ ≤ B * ‖Ring.inverse (relayFrameCLM heK hR.toBessel)‖ ^ 2 :=
    (mul_le_mul_iff_left₀ hf₀_pos).mp (hlo₀.trans hup₀)
  rw [isContinuousRelayFusionFrameWithBounds_iff]
  refine ⟨hR.sfinite, hR.isSFiniteKernel, isMeasurableSection_canonicalDualOp_apply heK hR,
    stronglyMeasurableSubspace_canonicalDualSubspace heK hR, hR.stronglyMeasurableFiberSubspace,
    hR.measurable_weight, hR.weight_pos, inv_pos.mpr hR.upper_pos, hle_op, fun f ↦ ?_⟩
  exact canonicalDual_integrable_and_bounds heK hR f

/-! ### Theorem 3.5: Operator Factorization and Dual Reconstruction (`main.tex:343-359`) -/

/-- Analysis operator factorization `T_{\mathring{\mathcal{R}}} = T_{\mathcal{R}} S_R^{-1}`
(`main.tex:356`). -/
theorem canonicalDualAnalysisCLM_eq (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    relayAnalysisCLM heK (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).toBessel =
      (relayAnalysisCLM heK hR.toBessel).comp
        (Ring.inverse (relayFrameCLM heK hR.toBessel)) := by
  ext f
  rw [ContinuousLinearMap.comp_apply, relayAnalysisCLM_def, relayAnalysisCLM_def,
    genRelayAnalysisCLM_apply, genRelayAnalysisCLM_apply]
  refine DirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun p ↦ Subtype.ext ?_)
  change ((genRelaySection (canonicalDualSubspace heK hR) V
      (fun w _ ↦ canonicalDualOp heK hR w) α f p :
      (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
    ((genRelaySection W V (fun w _ ↦ Λ w) α
      (Ring.inverse (relayFrameCLM heK hR.toBessel) f) p :
      (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)
  rw [coe_genRelaySection, coe_genRelaySection,
    canonicalDualOp_starProjection_canonicalDualSubspace]

/-- Synthesis operator factorization
`T_{\mathring{\mathcal{R}}}^* = S_R^{-1} T_{\mathcal{R}}^*`. -/
theorem canonicalDualSynthesisCLM_eq (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    relaySynthesisCLM heK (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).toBessel =
      (Ring.inverse (relayFrameCLM heK hR.toBessel)).comp
        (relaySynthesisCLM heK hR.toBessel) := by
  rw [relaySynthesisCLM_def, canonicalDualAnalysisCLM_eq, ContinuousLinearMap.adjoint_comp,
    adjoint_ringInverse_relayFrameCLM_aux heK hR, ← relaySynthesisCLM_def]

/-- **Theorem 3.5 (frame operator inverse)** (`main.tex:344, 351-353`):
`S_{\mathring{\mathcal{R}}} = S_{\mathcal{R}}^{-1}`. -/
theorem canonicalDualFrameCLM_eq_ringInverse (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    relayFrameCLM heK (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).toBessel =
      Ring.inverse (relayFrameCLM heK hR.toBessel) := by
  rw [relayFrameCLM_def, canonicalDualSynthesisCLM_eq, canonicalDualAnalysisCLM_eq,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (relaySynthesisCLM _ _),
    ← relayFrameCLM_def, relayFrameCLM_comp_ringInverse_aux heK hR, ContinuousLinearMap.comp_id]

/-- **Theorem 3.5 (`S_R S_{\mathring{R}} = I_H`)** (`main.tex:344, 351-353`). -/
theorem relayFrameCLM_comp_canonicalDualFrameCLM (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (relayFrameCLM heK hR.toBessel).comp
      (relayFrameCLM heK (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).toBessel) =
        ContinuousLinearMap.id ℂ H := by
  rw [canonicalDualFrameCLM_eq_ringInverse, relayFrameCLM_comp_ringInverse_aux heK hR]

/-- **Theorem 3.5 (`S_{\mathring{R}} S_R = I_H`)** (`main.tex:344`). -/
theorem canonicalDualFrameCLM_comp_relayFrameCLM (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (relayFrameCLM heK (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).toBessel).comp
      (relayFrameCLM heK hR.toBessel) = ContinuousLinearMap.id ℂ H := by
  rw [canonicalDualFrameCLM_eq_ringInverse, ringInverse_comp_relayFrameCLM_aux heK hR]

/-- **Theorem 3.5 (`T_R^* T_{\mathring{R}} = I_H`)** (`main.tex:344, 355-357`). -/
theorem relaySynthesisCLM_comp_canonicalDualAnalysisCLM (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (relaySynthesisCLM heK hR.toBessel).comp
      (relayAnalysisCLM heK
        (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).toBessel) =
        ContinuousLinearMap.id ℂ H := by
  rw [canonicalDualAnalysisCLM_eq, ← ContinuousLinearMap.comp_assoc, ← relayFrameCLM_def,
    relayFrameCLM_comp_ringInverse_aux heK hR]

/-- **Theorem 3.5 (`T_{\mathring{R}}^* T_R = I_H`)** (`main.tex:344, 346`). -/
theorem canonicalDualSynthesisCLM_comp_relayAnalysisCLM (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    (relaySynthesisCLM heK
        (canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR).toBessel).comp
      (relayAnalysisCLM heK hR.toBessel) = ContinuousLinearMap.id ℂ H := by
  rw [canonicalDualSynthesisCLM_eq, ContinuousLinearMap.comp_assoc, ← relayFrameCLM_def,
    ringInverse_comp_relayFrameCLM_aux heK hR]

/-- **Theorem 3.5 (first weak-integral reconstruction)** (`main.tex:346`):
`f = \int_\Omega \int_{\Omega_w} \alpha_{w,v}^2 \pi_{W_w} \Lambda_w^* P_{V_{w,v}}`
`\mathring{\Lambda}_w \pi_{\mathring{W}_w} f \, d\mu(v)\, d\mu(w)`. -/
theorem canonicalDual_reconstruction_left (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    let F : Ω × Ω₁ → H := fun p ↦ (α p.1 p.2 ^ 2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint
        ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (canonicalDualOp heK hR p.1
            ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))))
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) F ∧
      f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) F := by
  intro F
  let hDual := canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR
  let g := genRelaySection (canonicalDualSubspace heK hR) V (fun w _ ↦ canonicalDualOp heK hR w) α f
  have hg := hDual.toBessel.toGen.isSquareIntegrableSection heK f
  obtain ⟨hw, hval⟩ := relaySynthesis_weakIntegral_aux heK hR.toBessel g hg
  have hF_eq : (fun p : Ω × Ω₁ ↦ (α p.1 p.2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (g p : K p.1))) = F := by
    ext p
    dsimp only [F, g]
    rw [coe_genRelaySection, map_smul, map_smul, smul_smul, ← sq]
  rw [hF_eq] at hw hval
  have hid := DFunLike.congr_fun (relaySynthesisCLM_comp_canonicalDualAnalysisCLM heK hR) f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, relayAnalysisCLM_def,
    genRelayAnalysisCLM_apply] at hid
  exact ⟨hw, hid.symm.trans hval⟩

/-- **Theorem 3.5 (second weak-integral reconstruction)** (`main.tex:346`):
`f = \int_\Omega \int_{\Omega_w} \alpha_{w,v}^2 \pi_{\mathring{W}_w} \mathring{\Lambda}_w^*`
`P_{V_{w,v}} \Lambda_w \pi_{W_w} f \, d\mu(v)\, d\mu(w)`. -/
theorem canonicalDual_reconstruction_right (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    let F : Ω × Ω₁ → H := fun p ↦ (α p.1 p.2 ^ 2 : ℂ) •
      (canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection
        ((canonicalDualOp heK hR p.1).adjoint
          ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))))
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) F ∧
      f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) F := by
  intro F
  let hDual := canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR
  let g := genRelaySection W V (fun w _ ↦ Λ w) α f
  have hg := hR.toBessel.toGen.isSquareIntegrableSection heK f
  obtain ⟨hw, hval⟩ := relaySynthesis_weakIntegral_aux heK hDual.toBessel g hg
  have hF_eq : (fun p : Ω × Ω₁ ↦ (α p.1 p.2 : ℂ) •
      (canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection
        ((canonicalDualOp heK hR p.1).adjoint (g p : K p.1))) = F := by
    ext p
    dsimp only [F, g]
    rw [coe_genRelaySection, map_smul, map_smul, smul_smul, ← sq]
  rw [hF_eq] at hw hval
  have hid := DFunLike.congr_fun (canonicalDualSynthesisCLM_comp_relayAnalysisCLM heK hR) f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, relayAnalysisCLM_def,
    genRelayAnalysisCLM_apply] at hid
  exact ⟨hw, hid.symm.trans hval⟩

/-! ### Theorem 3.6: Minimal-Norm Pythagorean Identity (`main.tex:360-372`) -/

/-- **Theorem 3.6 (repaired unweighted `L²` minimal-norm identity)** (`main.tex:360-372`):
for any square-integrable section `g` of `V_{w,v}` satisfying the synthesis identity
`f = \int_\Omega \int_{\Omega_w} \alpha_{w,v} \pi_{W_w} \Lambda_w^* g_{w,v} \, d\mu(v)\, d\mu(w)`,
the canonical dual analysis coefficients `T_{\mathring{\mathcal{R}}} f` minimize the `L²` norm via
the exact Pythagorean decomposition. -/
theorem canonicalDual_minimal_norm (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (g : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hg : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) g) {f : H}
    (hf : f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (fun p ↦ (α p.1 p.2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (g p : K p.1)))) :
    ∫ p, ‖(g p : K p.1)‖ ^ 2 ∂(μ ⊗ₘ κ) =
      (∫ p, α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (canonicalDualOp heK hR p.1
            ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
        ∂(μ ⊗ₘ κ)) +
      ∫ p, ‖(g p : K p.1) - (α p.1 p.2 : ℂ) • (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (canonicalDualOp heK hR p.1
            ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
        ∂(μ ⊗ₘ κ) := by
  let hDual := canonicalDual_isContinuousRelayFusionFrameWithBounds heK hR
  let heV := isFundamentalMeasurableSeq_fiberSubspaceSeq heK hR.stronglyMeasurableFiberSubspace
  let G : RelayL2Space heK hR.stronglyMeasurableFiberSubspace μ κ :=
    DirectIntegralL2.mk heV (μ ⊗ₘ κ) g hg
  let u : RelayL2Space heK hR.stronglyMeasurableFiberSubspace μ κ :=
    relayAnalysisCLM heK hDual.toBessel f
  have hTG : relaySynthesisCLM heK hR.toBessel G = f := by
    rw [(relaySynthesis_weakIntegral_aux heK hR.toBessel g hg).2, ← hf]
  have horth : ⟪u, G - u⟫_ℂ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪u, G⟫_ℂ = ⟪Ring.inverse (relayFrameCLM heK hR.toBessel) f, f⟫_ℂ := by
      dsimp only [u]
      rw [canonicalDualAnalysisCLM_eq, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_right, ← relaySynthesisCLM_def, hTG]
    have h2 : ⟪u, u⟫_ℂ = ⟪Ring.inverse (relayFrameCLM heK hR.toBessel) f, f⟫_ℂ := by
      dsimp only [u]
      rw [← inner_relayFrameCLM_left, canonicalDualFrameCLM_eq_ringInverse]
    rw [h1, h2, sub_self]
  have hpyth : ‖G‖ ^ 2 = ‖u‖ ^ 2 + ‖G - u‖ ^ 2 := by
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (G - u) horth
    rw [add_sub_cancel] at hnorm
    simpa only [sq] using hnorm
  have hG_sq : ‖G‖ ^ 2 = ∫ p, ‖(g p : K p.1)‖ ^ 2 ∂(μ ⊗ₘ κ) := by
    dsimp only [G]
    rw [norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    rfl
  have hu_sq : ‖u‖ ^ 2 = ∫ p, α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (canonicalDualOp heK hR p.1
        ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
      ∂(μ ⊗ₘ κ) := norm_relayAnalysisCLM_sq heK hDual.toBessel f
  let uSec := genRelaySection (canonicalDualSubspace heK hR) V
    (fun w _ ↦ canonicalDualOp heK hR w) α f
  have huSec := hDual.toBessel.toGen.isSquareIntegrableSection heK f
  have hu_mk : u = DirectIntegralL2.mk heV (μ ⊗ₘ κ) uSec huSec := by
    dsimp only [u]
    rw [relayAnalysisCLM_def, genRelayAnalysisCLM_apply]
  have hdiff_sq : ‖G - u‖ ^ 2 = ∫ p, ‖(g p : K p.1) - (α p.1 p.2 : ℂ) •
      (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (canonicalDualOp heK hR p.1
          ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
      ∂(μ ⊗ₘ κ) := by
    have hGu : G - u = DirectIntegralL2.mk heV (μ ⊗ₘ κ) (g - uSec) (hg.sub heV huSec) := by
      dsimp only [G]
      rw [hu_mk]
      exact DirectIntegralL2.mk_sub heV (μ ⊗ₘ κ) g uSec hg huSec
    rw [hGu, norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    change ‖((g p : K p.1) - ((uSec p : (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1))‖ ^ 2 = _
    rw [coe_genRelaySection]
  rw [← hG_sq, ← hu_sq, ← hdiff_sq]
  exact hpyth

/-- **Theorem 3.6 (repaired `\alpha^2`-weighted minimal-norm identity)** (`main.tex:360-372`):
if `p ↦ (\alpha_{w,v} : ℂ) • h_{w,v}` is square-integrable and
`f = \int_\Omega \int_{\Omega_w} \alpha_{w,v}^2 \pi_{W_w} \Lambda_w^* h_{w,v} \, d\mu(v)\, d\mu(w)`,
then `\int\int \alpha^2 \|h\|^2 = \int\int \alpha^2`
`\|P_V \mathring{\Lambda} \pi_{\mathring{W}} f\|^2 +`
`\int\int \alpha^2 \|h - P_V \mathring{\Lambda} \pi_{\mathring{W}} f\|^2`. -/
theorem canonicalDual_minimal_norm_weighted (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (h : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)))
    (hh : IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ)
      (fun p ↦ (α p.1 p.2 : ℂ) • h p)) {f : H}
    (hf : f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (fun p ↦ (α p.1 p.2 ^ 2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (h p : K p.1)))) :
    ∫ p, α p.1 p.2 ^ 2 * ‖(h p : K p.1)‖ ^ 2 ∂(μ ⊗ₘ κ) =
      (∫ p, α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (canonicalDualOp heK hR p.1
            ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
        ∂(μ ⊗ₘ κ)) +
      ∫ p, α p.1 p.2 ^ 2 * ‖(h p : K p.1) - (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (canonicalDualOp heK hR p.1
            ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
        ∂(μ ⊗ₘ κ) := by
  let g : ∀ p : Ω × Ω₁, (V p.1 p.2 : Submodule ℂ (K p.1)) := fun p ↦ (α p.1 p.2 : ℂ) • h p
  have hfun : (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (h p : K p.1))) =
      fun p ↦ (α p.1 p.2 : ℂ) •
        (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (g p : K p.1)) := by
    ext p
    dsimp only [g]
    rw [Submodule.coe_smul, map_smul, map_smul, smul_smul, ← sq]
  have hf_g : f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (fun p ↦ (α p.1 p.2 : ℂ) •
      (W p.1 : Submodule ℂ H).starProjection ((Λ p.1).adjoint (g p : K p.1))) := by
    rwa [← hfun]
  have hmain := canonicalDual_minimal_norm heK hR g hh hf_g
  have hlhs : (∫ p, ‖(g p : K p.1)‖ ^ 2 ∂(μ ⊗ₘ κ)) =
      ∫ p, α p.1 p.2 ^ 2 * ‖(h p : K p.1)‖ ^ 2 ∂(μ ⊗ₘ κ) := by
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [g]
    rw [Submodule.coe_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hR.weight_pos p.1 p.2).le, mul_pow]
  have hrhs : (∫ p, ‖(g p : K p.1) - (α p.1 p.2 : ℂ) •
        (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (canonicalDualOp heK hR p.1
            ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
      ∂(μ ⊗ₘ κ)) =
      ∫ p, α p.1 p.2 ^ 2 * ‖(h p : K p.1) - (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (canonicalDualOp heK hR p.1
          ((canonicalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
      ∂(μ ⊗ₘ κ) := by
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [g]
    rw [Submodule.coe_smul, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hR.weight_pos p.1 p.2).le, mul_pow]
  rwa [hlhs, hrhs] at hmain

/-! ### Example 3.7: Parseval Square-Root Relay Fusion Frame (`main.tex:373-379`) -/

/-- Strict positivity of the continuous relay fusion frame operator `S_{\mathcal{R}}`. -/
theorem isStrictlyPositive_relayFrameCLM (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsStrictlyPositive (relayFrameCLM heK hR.toBessel) :=
  IsStrictlyPositive.iff_of_unital.mpr
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_relayFrameCLM heK hR.toBessel),
      isUnit_relayFrameCLM_aux heK hR⟩

private def relayInvSqrtCLE (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.equivOfInverse
    (CFC.sqrt (relayFrameCLM heK hR.toBessel))
    (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel))
    (fun x ↦ ContinuousLinearMap.invSqrt_apply_cfcSqrt
      (isStrictlyPositive_relayFrameCLM heK hR) x)
    (fun x ↦ ContinuousLinearMap.cfcSqrt_apply_invSqrt
      (isStrictlyPositive_relayFrameCLM heK hR) x)

/-- Parseval square-root subspace family `S_{\mathcal{R}}^{-1/2} W_w` (`main.tex:375-378`). -/
def parsevalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) :
    ClosedSubmodule ℂ H where
  toSubmodule := (W w : Submodule ℂ H).map
    (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel)).toLinearMap
  isClosed' := (relayInvSqrtCLE heK hR).symm.isClosed_map (W w).isClosed

@[simp, grind =]
theorem coe_parsevalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) :
    (parsevalDualSubspace heK hR w : Submodule ℂ H) =
      (W w : Submodule ℂ H).map
        (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel)).toLinearMap := by
  rfl

/-- Parseval square-root relay operator family `\Lambda_w \pi_{W_w} S_{\mathcal{R}}^{-1/2}`
(`main.tex:375-378`). -/
def parsevalDualOp (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) : H →L[ℂ] K w :=
  (Λ w).comp ((W w : Submodule ℂ H).starProjection.comp
    (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel)))

/-- Definitional equation for `parsevalDualOp`. -/
theorem parsevalDualOp_def (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) :
    parsevalDualOp heK hR w =
      (Λ w).comp ((W w : Submodule ℂ H).starProjection.comp
        (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel))) := by
  rfl

@[simp, grind =]
theorem parsevalDualOp_apply (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) (f : H) :
    parsevalDualOp heK hR w f =
      Λ w ((W w : Submodule ℂ H).starProjection
        (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel) f)) := by
  rfl

/-- Găvruță projection cancellation for `parsevalDualOp` (`main.tex:377`). -/
theorem parsevalDualOp_starProjection_parsevalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (w : Ω) (f : H) :
    parsevalDualOp heK hR w ((parsevalDualSubspace heK hR w : Submodule ℂ H).starProjection f) =
      Λ w ((W w : Submodule ℂ H).starProjection
        (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel) f)) := by
  let Q : H ≃L[ℂ] H := (relayInvSqrtCLE heK hR).symm
  have hQ_coe : (Q : H →L[ℂ] H) = ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel) :=
    rfl
  have hQ_adj : (Q : H →L[ℂ] H).adjoint =
      ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel) := by
    rw [hQ_coe, ContinuousLinearMap.adjoint_invSqrt]
  have hproj : ((W w : Submodule ℂ H).map (Q : H →ₗ[ℂ] H)).starProjection =
      (parsevalDualSubspace heK hR w : Submodule ℂ H).starProjection :=
    starProjection_congr_aux rfl
  have hgav := DFunLike.congr_fun (Q.starProjection_comp_adjoint_eq (W w : Submodule ℂ H)) f
  simp only [ContinuousLinearMap.comp_apply, hQ_adj, hproj] at hgav
  rw [parsevalDualOp_apply, ← hgav]

/-- Strong subspace measurability of `parsevalDualSubspace heK hR`. -/
theorem stronglyMeasurableSubspace_parsevalDualSubspace (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    InnerProductSpace.StronglyMeasurableSubspace (parsevalDualSubspace heK hR) :=
  InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun f ↦ by
    have hsm := MeasureTheory.stronglyMeasurable_starProjection_map (relayInvSqrtCLE heK hR).symm
      (fun w ↦ (W w : Submodule ℂ H)) hR.stronglyMeasurableSubspace.stronglyMeasurable f
    have hproj : ∀ w : Ω,
        (((W w : Submodule ℂ H).map ((relayInvSqrtCLE heK hR).symm : H →ₗ[ℂ] H)).starProjection f) =
          (parsevalDualSubspace heK hR w : Submodule ℂ H).starProjection f := fun w ↦
      DFunLike.congr_fun (starProjection_congr_aux rfl) f
    simpa only [hproj] using hsm

/-- Section measurability of `w ↦ parsevalDualOp heK hR w f` for every `f : H`. -/
theorem isMeasurableSection_parsevalDualOp_apply (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    IsMeasurableSection eK (fun w ↦ parsevalDualOp heK hR w f) :=
  isMeasurableSection_apply_stronglyMeasurable hR.isMeasurableSection_apply
    (hR.stronglyMeasurableSubspace.stronglyMeasurable
      (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel) f))

/-- Exact Parseval norm identity (`main.tex:375-377`) for `(parsevalDualSubspace, parsevalDualOp)`.
-/
theorem parsevalDual_integral_eq_norm_sq (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) (f : H) :
    (∫ p : Ω × Ω₁, α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (parsevalDualOp heK hR p.1
            ((parsevalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
      ∂(μ ⊗ₘ κ)) = ‖f‖ ^ 2 := by
  set S := relayFrameCLM heK hR.toBessel
  have heq : (fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 *
      ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
        (parsevalDualOp heK hR p.1
          ((parsevalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) =
      fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection (S.invSqrt f)))‖ ^ 2 := by
    ext p
    rw [parsevalDualOp_starProjection_parsevalDualSubspace]
  rw [heq, ← re_inner_relayFrameCLM_self heK hR.toBessel (S.invSqrt f), inner_re_symm,
    ContinuousLinearMap.inner_invSqrt_apply_invSqrt (isStrictlyPositive_relayFrameCLM heK hR) f f,
    inner_self_eq_norm_sq]

/-- **Example 3.7 (repaired)** (`main.tex:373-379`):
`\{S_{\mathcal{R}}^{-1/2} W_w, V_{w,v}, \Lambda_w \pi_{W_w} S_{\mathcal{R}}^{-1/2}, \alpha_{w,v}\}`
is a Parseval (`(1, 1)`-tight) continuous relay fusion frame for `H`. -/
theorem parsevalDual_isParsevalContinuousRelayFusionFrame (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    IsParsevalContinuousRelayFusionFrame eK (parsevalDualSubspace heK hR) V
      (parsevalDualOp heK hR) α μ κ := by
  rw [isParsevalContinuousRelayFusionFrame_iff, isContinuousRelayFusionFrameWithBounds_iff]
  refine ⟨hR.sfinite, hR.isSFiniteKernel, isMeasurableSection_parsevalDualOp_apply heK hR,
    stronglyMeasurableSubspace_parsevalDualSubspace heK hR, hR.stronglyMeasurableFiberSubspace,
    hR.measurable_weight, hR.weight_pos, one_pos, le_rfl, fun f ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 *
        ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (parsevalDualOp heK hR p.1
            ((parsevalDualSubspace heK hR p.1 : Submodule ℂ H).starProjection f))‖ ^ 2) =
        fun p : Ω × Ω₁ ↦ α p.1 p.2 ^ 2 *
          ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
            (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection
              (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel) f)))‖ ^ 2 := by
      ext p
      rw [parsevalDualOp_starProjection_parsevalDualSubspace]
    rw [heq]
    exact hR.integrable _
  · rw [parsevalDual_integral_eq_norm_sq heK hR f, one_mul]
  · rw [parsevalDual_integral_eq_norm_sq heK hR f, one_mul]

/-- The frame operator of the Parseval square-root frame (`parsevalDualSubspace`, `parsevalDualOp`)
equals the identity operator `ContinuousLinearMap.id ℂ H`. -/
theorem parsevalDualFrameCLM_eq_id (heK : IsFundamentalMeasurableSeq eK)
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B) :
    relayFrameCLM heK
      ((isParsevalContinuousRelayFusionFrame_iff.mp
        (parsevalDual_isParsevalContinuousRelayFusionFrame heK hR)).toBessel) =
      ContinuousLinearMap.id ℂ H := by
  let hP := (isParsevalContinuousRelayFusionFrame_iff.mp
    (parsevalDual_isParsevalContinuousRelayFusionFrame heK hR)).toBessel
  have hT : relayAnalysisCLM heK hP =
      (relayAnalysisCLM heK hR.toBessel).comp
        (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel)) := by
    ext f
    rw [ContinuousLinearMap.comp_apply, relayAnalysisCLM_def, relayAnalysisCLM_def,
      genRelayAnalysisCLM_apply, genRelayAnalysisCLM_apply]
    refine DirectIntegralL2.mk_eq_mk_iff.mpr (Eventually.of_forall fun p ↦ Subtype.ext ?_)
    change ((genRelaySection (parsevalDualSubspace heK hR) V
        (fun w _ ↦ parsevalDualOp heK hR w) α f p :
        (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1) =
      ((genRelaySection W V (fun w _ ↦ Λ w) α
        (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel) f) p :
        (V p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)
    rw [coe_genRelaySection, coe_genRelaySection,
      parsevalDualOp_starProjection_parsevalDualSubspace]
  have hT_adj : relaySynthesisCLM heK hP =
      (ContinuousLinearMap.invSqrt (relayFrameCLM heK hR.toBessel)).comp
        (relaySynthesisCLM heK hR.toBessel) := by
    rw [relaySynthesisCLM_def, hT, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_invSqrt, ← relaySynthesisCLM_def]
  rw [relayFrameCLM_def, hT_adj, hT, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (relaySynthesisCLM _ _), ← relayFrameCLM_def]
  exact ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt
    (isStrictlyPositive_relayFrameCLM heK hR)

end FrameDual

end CanonicalDual

/-! ### Genuine-Carrier Erratum Counterexamples (`main.tex:361-365` and `main.tex:378`) -/

section Counterexamples

private lemma compProd_dirac_unit :
    (Measure.dirac () : Measure Unit) ⊗ₘ Kernel.const Unit (Measure.dirac () : Measure Unit) =
      Measure.dirac ((), ()) := by
  rw [Measure.compProd_const, Measure.dirac_prod_dirac]

private lemma unitTwoWeightFrame :
    IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℂ)) ∧
      IsContinuousRelayFusionFrameWithBounds (K := fun _ : Unit ↦ ℂ)
        (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℂ)) (fun _ ↦ ⊤) (fun _ _ ↦ ⊤)
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (fun _ _ ↦ 2)
        (Measure.dirac ()) (Kernel.const Unit (Measure.dirac ())) 4 4 := by
  have heK : IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℂ)) :=
    isFundamentalMeasurableSeq_const_complex Unit
  refine ⟨heK, isContinuousRelayFusionFrameWithBounds_iff.mpr
    ⟨inferInstance, inferInstance,
      fun f ↦ (isMeasurableSection_iff _ _).mpr fun _ ↦ measurable_const,
      InnerProductSpace.stronglyMeasurableSubspace_iff.mpr fun _ ↦ stronglyMeasurable_const,
      (stronglyMeasurableFiberSubspace_iff _ _).mpr fun _ _ ↦ measurable_const,
      measurable_const, fun _ _ ↦ by norm_num, by norm_num, le_rfl, fun f ↦ ?_⟩⟩
  rw [compProd_dirac_unit]
  have htop : ∀ x : ℂ, ((⊤ : Submodule ℂ ℂ).starProjection x : ℂ) = x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  have hpt : (fun p : Unit × Unit ↦ (2 : ℝ) ^ 2 *
      ‖((⊤ : ClosedSubmodule ℂ ℂ) : Submodule ℂ ℂ).starProjection
        (ContinuousLinearMap.id ℂ ℂ
          (((⊤ : ClosedSubmodule ℂ ℂ) : Submodule ℂ ℂ).starProjection f))‖ ^ 2) =
      fun _ ↦ 4 * ‖f‖ ^ 2 := by
    ext p
    simp only [ClosedSubmodule.toSubmodule_top, ContinuousLinearMap.id_apply, htop]
    norm_num
  rw [hpt]
  refine ⟨integrable_const _, ?_, ?_⟩ <;> simp

private lemma unitTwoWeightFrame_op_apply (z : ℂ) :
    relayFrameCLM unitTwoWeightFrame.1 unitTwoWeightFrame.2.toBessel z = (4 : ℂ) * z := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [inner_relayFrameCLM_left, relayAnalysisCLM_def, genRelayAnalysisCLM_apply,
    genRelayAnalysisCLM_apply, inner_mk_mk, compProd_dirac_unit, integral_dirac]
  have htop : ∀ x : ℂ, ((⊤ : Submodule ℂ ℂ).starProjection x : ℂ) = x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  rw [Submodule.coe_inner, coe_genRelaySection, coe_genRelaySection, ← smul_eq_mul (4 : ℂ) z]
  simp only [ClosedSubmodule.toSubmodule_top, htop, ContinuousLinearMap.id_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, map_ofNat]
  norm_num
  ring

/-- **Counterexample to the printed `\alpha_{w,v}^2` exponent in Theorem 3.6** (`main.tex:361-365`):
on `H = ℂ`, `\Omega = \Omega_1 = Unit` with Dirac measures, `K_{()} = ℂ`, `W_{()} = V_{(),()} = ⊤`,
`\Lambda_{()} = id`, `\alpha_{(),()} = 2`, `(W, V, \Lambda, \alpha)` is a `(4, 4)`-continuous relay
fusion frame, and `f = 4`, `g_{(),()} = 1` satisfies both square-integrability and the printed
hypothesis `f = \int\int \alpha_{w,v}^2 \pi_{W_w} \Lambda_w^* g_{w,v}`, yet the printed equality
`\int\int \|g\|^2 = \int\int \alpha^2 \|P_V \mathring{\Lambda} \pi_{\mathring{W}} f\|^2 +`
`\int\int \|g - \alpha^2 P_V \mathring{\Lambda} \pi_{\mathring{W}} f\|^2` (`1 = 4 + 9`) is false. -/
theorem counterexample_thm3_6_alpha_sq_typo :
    let K : Unit → Type := fun _ ↦ ℂ
    let eK : ℕ → ∀ w : Unit, K w := fun _ _ ↦ (1 : ℂ)
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ w : Unit, Unit → ClosedSubmodule ℂ (K w) := fun _ _ ↦ ⊤
    let Λ : ∀ w : Unit, ℂ →L[ℂ] K w := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : Unit → Unit → ℝ := fun _ _ ↦ 2
    let μ : Measure Unit := Measure.dirac ()
    let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
    ∃ (heK : IsFundamentalMeasurableSeq eK)
      (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ 4 4)
      (g : ∀ p : Unit × Unit, (V p.1 p.2 : Submodule ℂ (K p.1))) (f : ℂ),
      IsSquareIntegrableSection (fiberSubspaceSeq eK V) (μ ⊗ₘ κ) g ∧
      InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ) (fun p ↦ (α p.1 p.2 ^ 2 : ℂ) •
        (W p.1 : Submodule ℂ ℂ).starProjection ((Λ p.1).adjoint (g p : K p.1))) ∧
      f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ) (fun p ↦ (α p.1 p.2 ^ 2 : ℂ) •
        (W p.1 : Submodule ℂ ℂ).starProjection ((Λ p.1).adjoint (g p : K p.1))) ∧
      ¬ (∫ p, ‖(g p : K p.1)‖ ^ 2 ∂(μ ⊗ₘ κ) =
          (∫ p, α p.1 p.2 ^ 2 * ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
              (canonicalDualOp heK hR p.1
                ((canonicalDualSubspace heK hR p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2
            ∂(μ ⊗ₘ κ)) +
          ∫ p, ‖(g p : K p.1) - (α p.1 p.2 ^ 2 : ℂ) •
              (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
                (canonicalDualOp heK hR p.1
                  ((canonicalDualSubspace heK hR p.1 : Submodule ℂ ℂ).starProjection f))‖ ^ 2
            ∂(μ ⊗ₘ κ)) := by
  intro K eK W V Λ α μ κ
  let heK := unitTwoWeightFrame.1
  let hR := unitTwoWeightFrame.2
  let g : ∀ p : Unit × Unit, (V p.1 p.2 : Submodule ℂ (K p.1)) := fun _ ↦ ⟨1, Submodule.mem_top⟩
  have htop : ∀ x : ℂ, ((⊤ : Submodule ℂ ℂ).starProjection x : ℂ) = x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  have hF_const : (fun p : Unit × Unit ↦ (α p.1 p.2 ^ 2 : ℂ) •
      (W p.1 : Submodule ℂ ℂ).starProjection ((Λ p.1).adjoint (g p : K p.1))) =
      fun _ ↦ (4 : ℂ) := by
    ext p
    have hg1 : ((g p : (V p.1 p.2 : Submodule ℂ (K p.1))) : ℂ) = 1 := rfl
    rw [hg1]
    dsimp only [K, W, Λ, α]
    simp only [ClosedSubmodule.toSubmodule_top, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, htop]
    norm_num
  refine ⟨heK, hR, g, (4 : ℂ), ?_, ?_, ?_, ?_⟩
  · refine (isSquareIntegrableSection_iff _ _ _).mpr ⟨?_, ?_⟩
    · exact (isMeasurableSection_fiberSubspaceSeq_iff heK hR.stronglyMeasurableFiberSubspace).mpr
        ((isMeasurableSection_iff _ _).mpr fun _ ↦ Measurable.of_discrete)
    · rw [compProd_dirac_unit]
      exact Integrable.of_finite
  · rw [compProd_dirac_unit, hF_const]
    exact InnerProductSpace.weaklyIntegrable_of_integrable (integrable_const (4 : ℂ))
  · rw [compProd_dirac_unit, hF_const,
      InnerProductSpace.weakIntegral_eq_integral (integrable_const (4 : ℂ)), integral_dirac]
  · have hS_inv : Ring.inverse (relayFrameCLM heK hR.toBessel) (4 : ℂ) = (1 : ℂ) := by
      have happ := relayFrameCLM_apply_ringInverse_aux heK hR (4 : ℂ)
      rw [unitTwoWeightFrame_op_apply] at happ
      linear_combination (1 / 4 : ℂ) * happ
    have hdual_eval : ∀ p : Unit × Unit,
        (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
          (canonicalDualOp heK hR p.1
            ((canonicalDualSubspace heK hR p.1 : Submodule ℂ ℂ).starProjection (4 : ℂ))) =
          (1 : ℂ) := fun p ↦ by
      rw [canonicalDualOp_starProjection_canonicalDualSubspace, hS_inv]
      simp only [V, ClosedSubmodule.toSubmodule_top, ContinuousLinearMap.id_apply, htop]
    rw [compProd_dirac_unit]
    simp_rw [hdual_eval]
    rw [integral_dirac, integral_dirac, integral_dirac]
    change ¬ (‖(1 : ℂ)‖ ^ 2 = (2 : ℝ) ^ 2 * ‖(1 : ℂ)‖ ^ 2 +
      ‖(1 : ℂ) - ((2 : ℝ) ^ 2 : ℂ) • (1 : ℂ)‖ ^ 2)
    have h3 : ‖(1 : ℂ) - ((2 : ℝ) ^ 2 : ℂ) • (1 : ℂ)‖ = 3 := by
      have hc : (1 : ℂ) - ((2 : ℝ) ^ 2 : ℂ) • (1 : ℂ) = (-3 : ℂ) := by norm_num
      rw [hc]
      norm_num
    rw [h3, norm_one]
    norm_num

/-- **Counterexample to the positive `+1/2` exponent printed in Example 3.7** (`main.tex:378`):
on `H = ℂ`, `\Omega = \Omega_1 = Unit` with Dirac measures, `K_{()} = ℂ`, `W_{()} = V_{(),()} = ⊤`,
`\Lambda_{()} = id`, `\alpha_{(),()} = 2`, `(W, V, \Lambda, \alpha)` is a `(4, 4)`-continuous relay
fusion frame with `S_{\mathcal{R}} = 4 I` and `S_{\mathcal{R}}^{1/2} = 2 I`, so the printed tuple
`\{S_{\mathcal{R}}^{1/2} W_w, V_{w,v}, \Lambda_w \pi_{W_w} S_{\mathcal{R}}^{1/2}, \alpha_{w,v}\}`
evaluates to `16 ‖f‖²` rather than `1 ‖f‖²` and is NOT a Parseval continuous relay fusion frame. -/
theorem counterexample_ex3_7_sqrt_not_parseval :
    let K : Unit → Type := fun _ ↦ ℂ
    let eK : ℕ → ∀ w : Unit, K w := fun _ _ ↦ (1 : ℂ)
    let W : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
    let V : ∀ w : Unit, Unit → ClosedSubmodule ℂ (K w) := fun _ _ ↦ ⊤
    let Λ : ∀ w : Unit, ℂ →L[ℂ] K w := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let α : Unit → Unit → ℝ := fun _ _ ↦ 2
    let μ : Measure Unit := Measure.dirac ()
    let κ : Kernel Unit Unit := Kernel.const Unit (Measure.dirac ())
    ∃ (heK : IsFundamentalMeasurableSeq eK)
      (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ 4 4)
      (W_sqrt : Unit → ClosedSubmodule ℂ ℂ),
      (∀ w, (W_sqrt w : Submodule ℂ ℂ) =
        (W w : Submodule ℂ ℂ).map
          (CFC.sqrt (relayFrameCLM heK hR.toBessel)).toLinearMap) ∧
      ¬ IsParsevalContinuousRelayFusionFrame eK W_sqrt V
          (fun w ↦ (Λ w).comp ((W w : Submodule ℂ ℂ).starProjection.comp
            (CFC.sqrt (relayFrameCLM heK hR.toBessel)))) α μ κ := by
  intro K eK W V Λ α μ κ
  let heK := unitTwoWeightFrame.1
  let hR := unitTwoWeightFrame.2
  have hSP := isStrictlyPositive_relayFrameCLM heK hR
  let Qsqrt : ℂ ≃L[ℂ] ℂ := relayInvSqrtCLE heK hR
  let W_sqrt : Unit → ClosedSubmodule ℂ ℂ := fun w ↦
    { toSubmodule := (W w : Submodule ℂ ℂ).map
        (CFC.sqrt (relayFrameCLM heK hR.toBessel)).toLinearMap
      isClosed' := Qsqrt.isClosed_map (W w).isClosed }
  refine ⟨heK, hR, W_sqrt, fun _ ↦ rfl, fun hPars ↦ ?_⟩
  have hsqrt_apply :
      ∀ z : ℂ, CFC.sqrt (relayFrameCLM heK hR.toBessel) z = (2 : ℂ) * z := fun z ↦ by
    have hz : relayFrameCLM heK hR.toBessel z = ((4 : ℝ) : ℂ) • z := by
      rw [unitTwoWeightFrame_op_apply z, smul_eq_mul]
      norm_num
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [ContinuousLinearMap.cfcSqrt_apply_of_apply_eq_smul (μ := (4 : ℝ)) hSP.nonneg hz, h4,
      smul_eq_mul]
    norm_num
  have h1_mem : (1 : ℂ) ∈ (W_sqrt () : Submodule ℂ ℂ) := by
    change (1 : ℂ) ∈ (⊤ : Submodule ℂ ℂ).map
      (CFC.sqrt (relayFrameCLM heK hR.toBessel)).toLinearMap
    refine ⟨(2⁻¹ : ℂ), Submodule.mem_top, ?_⟩
    change CFC.sqrt (relayFrameCLM heK hR.toBessel) (2⁻¹ : ℂ) = 1
    rw [hsqrt_apply]
    norm_num
  have hup := (isParsevalContinuousRelayFusionFrame_iff.mp hPars).le_upper (1 : ℂ)
  rw [compProd_dirac_unit, integral_dirac] at hup
  have hW_sqrt1 : (W_sqrt () : Submodule ℂ ℂ).starProjection (1 : ℂ) = (1 : ℂ) :=
    Submodule.starProjection_eq_self_iff.mpr h1_mem
  have htop : ∀ x : ℂ, ((⊤ : Submodule ℂ ℂ).starProjection x : ℂ) = x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  simp only [hW_sqrt1, ContinuousLinearMap.comp_apply, hsqrt_apply, W, V, Λ, α,
    ClosedSubmodule.toSubmodule_top, ContinuousLinearMap.id_apply, htop, mul_one] at hup
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm2, norm_one] at hup
  norm_num at hup

end Counterexamples

end Papers.arxiv_2212_14708
