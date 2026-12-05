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

public import Papers.arxiv_2206_06735.LoopMetric

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Symplectization Cylinders, Energy, Gradient Flows, and Moduli Spaces

Cylinders, slice energies, perturbed Cauchy–Riemann gradient flow equations, and moduli spaces
from Section 1 (lines 97–206) and Section 2 (lines 336–371) of Urs Frauenfelder's *V-shaped
action functional with delay* (`arXiv:2206.06735v1`):

1. **Symplectization cylinders and projections**: `SymplectizationCylinder`, `cylSlice`,
   `cylTau` ($\tau(s) = \ln \int_0^1 e^{r(s, t)}\,dt$), `translateCylinder` ($\rho_* v$),
   `cylProj` ($\Pi_* v$), `cylPartialS` ($\partial_s v$), `cylPartialT` ($\partial_t v$), and
   `cylPartialSField`.
2. **Energy and finiteness**: `sliceEnergy`, `HasFiniteEnergy`, and `cylinderEnergy`.
3. **Gradient flow equations and moduli spaces**:
   `IsPerturbedCauchyRiemann` (`\eqref{percr}`), `IsActionThetaGradientFlow` (`\eqref{grad}`),
   `IsVShapedGradientFlow` (`\eqref{gradv}`/`\eqref{grad0}`), `IsVShapedDelayGradientFlow`
   (`\eqref{gradvd}`/`\eqref{grad1}`), `IsRabinowitzOneGradientFlow` (`\eqref{gradrab1}`),
   `IsRabinowitzTwoGradientFlow` (`\eqref{gradrab2}`), `ModuliSpaceOne` ($\mathcal{M}_1$),
   `ModuliSpaceOneBounded`, and `ModuliSpaceThree` ($\mathcal{M}_3$).

## Main declarations

- `Papers.arxiv_2206_06735.SymplectizationCylinder`, `Papers.arxiv_2206_06735.cylSlice`,
  `Papers.arxiv_2206_06735.cylTau`, `Papers.arxiv_2206_06735.translateCylinder`,
  `Papers.arxiv_2206_06735.cylProj`, `Papers.arxiv_2206_06735.cylPartialS`,
  `Papers.arxiv_2206_06735.cylPartialT`, `Papers.arxiv_2206_06735.cylPartialSField`.
- `Papers.arxiv_2206_06735.sliceEnergy`, `Papers.arxiv_2206_06735.HasFiniteEnergy`,
  `Papers.arxiv_2206_06735.cylinderEnergy`.
- `Papers.arxiv_2206_06735.IsPerturbedCauchyRiemann`,
  `Papers.arxiv_2206_06735.IsActionThetaGradientFlow`,
  `Papers.arxiv_2206_06735.IsVShapedGradientFlow`,
  `Papers.arxiv_2206_06735.IsVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.IsRabinowitzOneGradientFlow`,
  `Papers.arxiv_2206_06735.IsRabinowitzTwoGradientFlow`.
- `Papers.arxiv_2206_06735.ModuliSpaceOne`, `Papers.arxiv_2206_06735.ModuliSpaceOneBounded`,
  `Papers.arxiv_2206_06735.ModuliSpaceThree`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Sections 1–2):
  - Lines 97–120, 151–206, 336–371: gradient flow equations `\eqref{percr}`, `\eqref{grad}`,
    `\eqref{gradv}`/`\eqref{grad0}`, `\eqref{gradvd}`/`\eqref{grad1}`, `\eqref{gradrab1}`,
    `\eqref{gradrab2}`, and moduli spaces $\mathcal{M}_1$, $\mathcal{M}_3$.

## Formalization Notes

None in the definitions (the moduli bijection Theorem 3 is scoped to bounded delay in later
modules; see `ModuliBijection.lean` and `SphereThreeCounterexamples.lean`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2206_06735

section CylinderBasics

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A smooth cylinder $v : \mathbb{R} \times S^1 \to \mathbb{R} \times M$ in the symplectization.
-/
abbrev SymplectizationCylinder (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :=
  C^∞⟮𝓘(ℝ).prod 𝓘(ℝ), ℝ × AddCircle (1 : ℝ); 𝓘(ℝ).prod I, ℝ × M⟯

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The $s$-slice loop $v_s(t) = v(s, t)$ of a symplectization cylinder. -/
def cylSlice (v : SymplectizationCylinder I M) (s : ℝ) : SymplectizationLoop I M :=
  ⟨fun t ↦ v (s, t), v.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩

theorem cylSlice_def (v : SymplectizationCylinder I M) (s : ℝ) :
    (cylSlice v s : AddCircle (1 : ℝ) → ℝ × M) = fun t ↦ v (s, t) := (rfl)

@[simp, grind =]
theorem cylSlice_apply (v : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    cylSlice v s t = v (s, t) := (rfl)

/-- The delay factor $\tau(s) = \ln \!\left(\int_0^1 e^{r(s, t')}\,dt'\right)$ along a
symplectization cylinder. -/
def cylTau (v : SymplectizationCylinder I M) (s : ℝ) : ℝ :=
  Real.log (loopExpMean (cylSlice v s))

theorem cylTau_def (v : SymplectizationCylinder I M) (s : ℝ) :
    cylTau v s = Real.log (loopExpMean (cylSlice v s)) := (rfl)

/-- The slicewise exponential mean $s \mapsto \int_0^1 e^{r(s, t)}\,dt$ is smooth on $\mathbb{R}$.
-/
theorem contDiff_loopExpMean_cylSlice (v : SymplectizationCylinder I M) :
    ContDiff ℝ ∞ (fun s ↦ loopExpMean (cylSlice v s)) := by
  have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_snd)
  have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (v (p.1, (p.2 : AddCircle (1 : ℝ)))).1) := by
    rw [← contMDiff_iff_contDiff]
    exact Real.contDiff_exp.contMDiff.comp (v.contMDiff.comp hmap).fst
  simpa only [loopExpMean_def, cylSlice_apply] using hf.parametric_intervalIntegral

/-- The delay factor `cylTau v` is smooth on $\mathbb{R}$. -/
theorem contDiff_cylTau (v : SymplectizationCylinder I M) : ContDiff ℝ ∞ (cylTau v) :=
  (contDiff_loopExpMean_cylSlice v).log fun s ↦ (loopExpMean_pos (cylSlice v s)).ne'

/-- The $s$-dependent vertical translation $\rho_* v(s, t) = (r(s, t) + \rho(s), x(s, t))$ of a
symplectization cylinder. -/
def translateCylinder (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    SymplectizationCylinder I M :=
  ⟨fun p ↦ ((v p).1 + ρ p.1, (v p).2),
    (v.contMDiff.fst.add (hρ.contMDiff.comp contMDiff_fst)).prodMk v.contMDiff.snd⟩

theorem translateCylinder_def (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    (translateCylinder v ρ hρ : ℝ × AddCircle (1 : ℝ) → ℝ × M) =
      fun p ↦ ((v p).1 + ρ p.1, (v p).2) := (rfl)

@[simp, grind =]
theorem translateCylinder_apply (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (p : ℝ × AddCircle (1 : ℝ)) :
    translateCylinder v ρ hρ p = ((v p).1 + ρ p.1, (v p).2) := (rfl)

/-- Slicing a translated cylinder translates each slice loop by `ρ s`. -/
theorem cylSlice_translateCylinder (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (s : ℝ) :
    cylSlice (translateCylinder v ρ hρ) s = translateLoop (cylSlice v s) (ρ s) := by
  ext t <;> simp

/-- `cylTau` shifts additively under `translateCylinder`. -/
@[simp, grind =]
theorem cylTau_translateCylinder (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (s : ℝ) :
    cylTau (translateCylinder v ρ hρ) s = cylTau v s + ρ s := by
  rw [cylTau_def, cylSlice_translateCylinder, loopExpMean_translateLoop,
    Real.log_mul (Real.exp_pos _).ne' (loopExpMean_pos _).ne', Real.log_exp, cylTau_def,
    add_comm]

/-- Adding two smooth vertical shifts composes cleanly on cylinders. -/
theorem translateCylinder_translateCylinder (v : SymplectizationCylinder I M) (ρ₁ ρ₂ : ℝ → ℝ)
    (h₁ : ContDiff ℝ ∞ ρ₁) (h₂ : ContDiff ℝ ∞ ρ₂) :
    translateCylinder (translateCylinder v ρ₁ h₁) ρ₂ h₂ =
      translateCylinder v (fun s ↦ ρ₁ s + ρ₂ s) (h₁.add h₂) := by
  ext p <;> simp [add_assoc]

/-- The zero vertical shift leaves a cylinder invariant. -/
@[simp]
theorem translateCylinder_zero (v : SymplectizationCylinder I M) :
    translateCylinder v (fun _ ↦ 0) contDiff_const = v := by
  ext p <;> simp

/-- The cylinder-level normalization projection $\Pi_*(v)(s, t) = \Pi(v_s)(t) =
(r(s, t) - \tau(s), x(s, t))$. -/
def cylProj (v : SymplectizationCylinder I M) : SymplectizationCylinder I M :=
  ⟨fun p ↦ ((v p).1 - cylTau v p.1, (v p).2),
    (v.contMDiff.fst.sub ((contDiff_cylTau v).contMDiff.comp contMDiff_fst)).prodMk
      v.contMDiff.snd⟩

theorem cylProj_def (v : SymplectizationCylinder I M) :
    (cylProj v : ℝ × AddCircle (1 : ℝ) → ℝ × M) =
      fun p ↦ ((v p).1 - cylTau v p.1, (v p).2) := (rfl)

@[simp, grind =]
theorem cylProj_apply (v : SymplectizationCylinder I M) (p : ℝ × AddCircle (1 : ℝ)) :
    cylProj v p = ((v p).1 - cylTau v p.1, (v p).2) := (rfl)

/-- `cylProj` is vertical translation by `-cylTau v`. -/
theorem cylProj_eq_translateCylinder (v : SymplectizationCylinder I M) :
    cylProj v = translateCylinder v (fun s ↦ -cylTau v s) (contDiff_cylTau v).neg := by
  ext p <;> simp [sub_eq_add_neg]

/-- Slicing `cylProj v` at $s$ gives `loopProj (cylSlice v s)`. -/
theorem cylSlice_cylProj (v : SymplectizationCylinder I M) (s : ℝ) :
    cylSlice (cylProj v) s = loopProj (cylSlice v s) := by ext t <;> simp [cylTau_def]

/-- Every slice of `cylProj v` lies in $\overline{\mathcal{L}}$. -/
theorem isNormalizedLoop_cylSlice_cylProj (v : SymplectizationCylinder I M) (s : ℝ) :
    IsNormalizedLoop (cylSlice (cylProj v) s) := by
  rw [cylSlice_cylProj]
  exact isNormalizedLoop_loopProj (cylSlice v s)

/-- Every slice of `cylProj v` has zero delay parameter `cylTau`. -/
theorem cylTau_cylProj (v : SymplectizationCylinder I M) (s : ℝ) : cylTau (cylProj v) s = 0 := by
  rw [cylTau_def, (isNormalizedLoop_iff _).mp (isNormalizedLoop_cylSlice_cylProj v s),
    Real.log_one]

/-- `cylProj` fixes any cylinder whose slices all lie in $\overline{\mathcal{L}}$. -/
theorem cylProj_eq_self_of_forall_isNormalizedLoop {v : SymplectizationCylinder I M}
    (hv : ∀ s, IsNormalizedLoop (cylSlice v s)) : cylProj v = v := by
  ext p
  · simp [cylTau_def, (isNormalizedLoop_iff _).mp (hv p.1)]
  · simp

@[simp, grind =]
theorem cylProj_cylProj (v : SymplectizationCylinder I M) : cylProj (cylProj v) = cylProj v :=
  cylProj_eq_self_of_forall_isNormalizedLoop (isNormalizedLoop_cylSlice_cylProj v)

/-- `cylProj` is invariant under $s$-dependent vertical translations. -/
@[simp, grind =]
theorem cylProj_translateCylinder (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) : cylProj (translateCylinder v ρ hρ) = cylProj v := by
  ext p
  · simp [add_comm]
  · simp

/-- The $s$-partial derivative $\partial_s v(s, t)$ of a symplectization cylinder. -/
def cylPartialS (v : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    TangentSpace (𝓘(ℝ).prod I) (v (s, t)) :=
  mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) v (s, t) ((1 : ℝ), (0 : ℝ))

theorem cylPartialS_def (v : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    cylPartialS v s t = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) v (s, t) ((1 : ℝ), (0 : ℝ)) :=
  (rfl)

/-- Evaluated along $u \mapsto v(u, t)$, `cylPartialS v s t` equals the curve velocity in $s$. -/
theorem cylPartialS_eq_curveVelocity (v : SymplectizationCylinder I M) (s : ℝ)
    (t : AddCircle (1 : ℝ)) :
    cylPartialS v s t = Manifold.curveVelocity (𝓘(ℝ).prod I) (fun u ↦ v (u, t)) s := by
  have hinc : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun u : ℝ ↦ (u, t)) s
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
    (hasMFDerivAt_id s).prodMk (hasMFDerivAt_const t s)
  have hv : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) v (s, t) :=
    (v.contMDiff (s, t)).mdifferentiableAt (by simp)
  rw [Manifold.curveVelocity_apply, show (fun u ↦ v (u, t)) = v ∘ fun u ↦ (u, t) from rfl,
    mfderiv_comp s hv hinc.mdifferentiableAt, hinc.mfderiv]
  rfl

/-- The $t$-partial derivative $\partial_t v(s, t)$ of a symplectization cylinder. -/
def cylPartialT (v : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    TangentSpace (𝓘(ℝ).prod I) (v (s, t)) :=
  mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) v (s, t) ((0 : ℝ), (1 : ℝ))

theorem cylPartialT_def (v : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    cylPartialT v s t = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) v (s, t) ((0 : ℝ), (1 : ℝ)) :=
  (rfl)

end CylinderBasics

section CylinderDerivatives

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The $t$-partial derivative `cylPartialT v s t` agrees with `loopVelocity (cylSlice v s) t`. -/
theorem cylPartialT_eq_loopVelocity (v : SymplectizationCylinder I M) (s : ℝ)
    (t : AddCircle (1 : ℝ)) : cylPartialT v s t = loopVelocity (cylSlice v s) t := by
  have hinc : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun t' : AddCircle (1 : ℝ) ↦ (s, t')) t
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const s t).prodMk (hasMFDerivAt_id t)
  have hv : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) v (s, t) :=
    (v.contMDiff (s, t)).mdifferentiableAt (by simp)
  rw [loopVelocity_apply, cylSlice_def,
    show (fun t' ↦ v (s, t')) = v ∘ fun t' ↦ (s, t') from rfl,
    mfderiv_comp t hv hinc.mdifferentiableAt, hinc.mfderiv]
  rfl

/-- Smoothness of the $s$-partial derivative $(s, t) \mapsto (v(s, t), \partial_s v(s, t))$ into
$T(\mathbb{R} \times M)$. -/
theorem contMDiff_cylPartialS (v : SymplectizationCylinder I M) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I).tangent ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦ TotalSpace.mk' (ℝ × E) (v q) (cylPartialS v q.1 q.2)) := by
  have hunit : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦
        (TotalSpace.mk' (ℝ × ℝ) q ((1 : ℝ), (0 : ℝ)) :
          TangentBundle (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle (1 : ℝ)))) := by
    have h1 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ).tangent ∞
        (fun q : ℝ × AddCircle (1 : ℝ) ↦ (⟨q.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
      ((contMDiff_constVectorField (1 : ℝ)).comp contMDiff_fst).congr fun q ↦ by
        refine TotalSpace.ext rfl (heq_of_eq ?_)
        change (1 : ℝ) = constVectorField (1 : ℝ) q.1
        rw [constVectorField_apply]
        rfl
    have h2 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ).tangent ∞
        (fun q : ℝ × AddCircle (1 : ℝ) ↦
          (⟨q.2, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ) (AddCircle (1 : ℝ)))) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : AddCircle (1 : ℝ) → Type _)).comp
        contMDiff_snd
    exact (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)).congr fun _ ↦ rfl
  exact ((v.contMDiff.contMDiff_tangentMap le_rfl).comp hunit).congr fun _ ↦ rfl

/-- Smoothness of the $t$-partial derivative $(s, t) \mapsto (v(s, t), \partial_t v(s, t))$ into
$T(\mathbb{R} \times M)$. -/
theorem contMDiff_cylPartialT (v : SymplectizationCylinder I M) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I).tangent ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦ TotalSpace.mk' (ℝ × E) (v q) (cylPartialT v q.1 q.2)) := by
  have hunit : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)).tangent ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦
        (TotalSpace.mk' (ℝ × ℝ) q ((0 : ℝ), (1 : ℝ)) :
          TangentBundle (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle (1 : ℝ)))) := by
    have h1 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ).tangent ∞
        (fun q : ℝ × AddCircle (1 : ℝ) ↦ (⟨q.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)).comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ).tangent ∞
        (fun q : ℝ × AddCircle (1 : ℝ) ↦
          (⟨q.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) (AddCircle (1 : ℝ)))) :=
      ((AddCircle.contMDiff_timeVectorField 1).comp contMDiff_snd).congr fun q ↦ by
        refine TotalSpace.ext rfl (heq_of_eq ?_)
        change (1 : ℝ) = AddCircle.timeVectorField 1 q.2
        simp
    exact (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)).congr fun _ ↦ rfl
  exact ((v.contMDiff.contMDiff_tangentMap le_rfl).comp hunit).congr fun _ ↦ rfl

/-- The $s$-partial derivative viewed as a tangent vector in $T_{v_s} \mathcal{L}$ along the slice
`cylSlice v s`. -/
def cylPartialSField (v : SymplectizationCylinder I M) (s : ℝ) :
    LoopTangentVector I (cylSlice v s) where
  toFun t := cylPartialS v s t
  contMDiff_toFun := (contMDiff_cylPartialS v).comp (contMDiff_const.prodMk contMDiff_id)

theorem cylPartialSField_def (v : SymplectizationCylinder I M) (s : ℝ) :
    (cylPartialSField v s :
      (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (cylSlice v s t)) =
      fun t ↦ cylPartialS v s t := (rfl)

@[simp, grind =]
theorem cylPartialSField_apply (v : SymplectizationCylinder I M) (s : ℝ)
    (t : AddCircle (1 : ℝ)) : cylPartialSField v s t = cylPartialS v s t := (rfl)

end CylinderDerivatives

section EnergyAndFlows

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The $L^2$-energy density $s \mapsto g_J(\partial_s v(s, \cdot), \partial_s v(s, \cdot))$ of a
cylinder slice. -/
def sliceEnergy (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) (s : ℝ) : ℝ :=
  l2Metric α J (cylSlice v s) (cylPartialSField v s) (cylPartialSField v s)

theorem sliceEnergy_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) (s : ℝ) :
    sliceEnergy α J v s =
      l2Metric α J (cylSlice v s) (cylPartialSField v s) (cylPartialSField v s) := (rfl)

/-- The slice energy density $s \mapsto \text{sliceEnergy }\alpha\, J\, v\, s$ is continuous on
$\mathbb{R}$. -/
theorem continuous_sliceEnergy (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) : Continuous (sliceEnergy α J v) := by
  have hds := contMDiff_cylPartialS v
  have hJ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ))
      ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E))) ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦ TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E)) (v q)
        (J.tangentEndomorphism (q.2, v q))) :=
    ((J.contMDiff_tangentEndomorphism.of_le le_rfl).comp
      (contMDiff_snd.prodMk v.contMDiff)).congr fun _ ↦ rfl
  have hJds : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I).tangent ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦
        TotalSpace.mk' (ℝ × E) (v q) (J.freezeSmooth q.2 (v q) (cylPartialS v q.1 q.2))) := by
    refine (hJ.clm_bundle_apply hds).congr fun q ↦ ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    have he := DFunLike.congr_fun
      (ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism J q.2) (v q)
    exact (DFunLike.congr_fun he (cylPartialS v q.1 q.2)).trans
      (J.freeze_apply q.2 (v q) (cylPartialS v q.1 q.2))
  have hcont : Continuous (fun q : ℝ × AddCircle (1 : ℝ) ↦
      (SmoothForm.symplectizationForm α).eval₂ (v q) (cylPartialS v q.1 q.2)
        (J.freezeSmooth q.2 (v q) (cylPartialS v q.1 q.2))) := by
    have hω : IsSmoothForm (𝓘(ℝ).prod I) 0 (SmoothForm.symplectizationForm α).1 :=
      (SmoothForm.symplectizationForm α).isSmoothForm.of_le bot_le
    rw [continuous_iff_continuousAt]
    intro q₀
    simp_rw [SmoothBundleForm.eval₂_apply]
    exact hω.tendsto_apply (l := nhds q₀) (x := fun q ↦ v q) (x₀ := v q₀)
      (v := fun q i ↦ ![cylPartialS v q.1 q.2,
        J.freezeSmooth q.2 (v q) (cylPartialS v q.1 q.2)] i)
      (v₀ := ![cylPartialS v q₀.1 q₀.2,
        J.freezeSmooth q₀.2 (v q₀) (cylPartialS v q₀.1 q₀.2)])
      v.contMDiff.continuous.continuousAt
      (fun j ↦ by
        fin_cases j
        · exact hds.continuous.continuousAt
        · exact hJds.continuous.continuousAt)
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (SmoothForm.symplectizationForm α).eval₂ (v (s, (t : AddCircle (1 : ℝ))))
      (cylPartialS v s (t : AddCircle (1 : ℝ)))
      (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (s, (t : AddCircle (1 : ℝ))))
        (cylPartialS v s (t : AddCircle (1 : ℝ))))
  have hF : Continuous (Function.uncurry F) :=
    hcont.comp
      (continuous_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) 0).continuous.comp continuous_snd))
  have hEq : sliceEnergy α J v = fun s ↦ ∫ t in (0 : ℝ)..1, F s t := by
    funext s
    simp only [sliceEnergy_def, l2Metric_def, F]
    rfl
  rw [hEq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 1

/-- For an SFT-like family $J$ on a finite-dimensional contact manifold, `sliceEnergy` is
nonnegative. -/
theorem sliceEnergy_nonneg [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationCylinder I M) (s : ℝ) :
    0 ≤ sliceEnergy α J v s :=
  l2Metric_self_nonneg hα hJ (cylSlice v s) (cylPartialSField v s)

/-- Finite-energy predicate on a symplectization cylinder: `sliceEnergy α J v` is Lebesgue
integrable on $\mathbb{R}$. -/
def HasFiniteEnergy (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) : Prop :=
  Integrable (sliceEnergy α J v) volume

@[simp, grind =]
theorem hasFiniteEnergy_iff (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    HasFiniteEnergy α J v ↔ Integrable (sliceEnergy α J v) volume := Iff.rfl

/-- The extended-real total $L^2$-energy $\int_{-\infty}^\infty g_J(\partial_s v, \partial_s v)\,ds$
of a symplectization cylinder. -/
def cylinderEnergy (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (sliceEnergy α J v s)

theorem cylinderEnergy_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    cylinderEnergy α J v = ∫⁻ s, ENNReal.ofReal (sliceEnergy α J v s) := (rfl)

/-- For an SFT-like family $J$, a cylinder has finite energy if and only if its extended-real
energy is finite. -/
theorem hasFiniteEnergy_iff_cylinderEnergy_lt_top [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationCylinder I M) :
    HasFiniteEnergy α J v ↔ cylinderEnergy α J v < ⊤ := by
  have hmeas : AEStronglyMeasurable (sliceEnergy α J v) volume :=
    (continuous_sliceEnergy α J v).stronglyMeasurable.aestronglyMeasurable
  have hnorm : (∫⁻ s, ‖sliceEnergy α J v s‖ₑ) = cylinderEnergy α J v := by
    refine lintegral_congr fun s ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sliceEnergy_nonneg hα hJ v s)]
  rw [hasFiniteEnergy_iff, Integrable, HasFiniteIntegral, hnorm]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmeas, h⟩⟩

/-- The perturbed Cauchy–Riemann equation $\partial_s v + J_t(v)(\partial_t v - \tau R(v)) = 0$
with general Reeb perturbation $\tau : \mathbb{R} \to S^1 \to \mathbb{R}$. -/
def IsPerturbedCauchyRiemann (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (τ : ℝ → AddCircle (1 : ℝ) → ℝ) (v : SymplectizationCylinder I M) : Prop :=
  ∀ (s : ℝ) (t : AddCircle (1 : ℝ)),
    cylPartialS v s t +
      J.freezeSmooth t (v (s, t))
        (cylPartialT v s t - τ s t • SmoothForm.symplectizationReebField α (v (s, t))) = 0

theorem isPerturbedCauchyRiemann_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (τ : ℝ → AddCircle (1 : ℝ) → ℝ) (v : SymplectizationCylinder I M) :
    IsPerturbedCauchyRiemann α J τ v ↔
      ∀ (s : ℝ) (t : AddCircle (1 : ℝ)),
        cylPartialS v s t +
          J.freezeSmooth t (v (s, t))
            (cylPartialT v s t - τ s t • SmoothForm.symplectizationReebField α (v (s, t))) = 0 :=
  Iff.rfl

/-- The $L^2$-gradient flow equation $\partial_s v + \nabla \mathcal{A}_\theta(v_s) = 0$ for the
interpolating action functional $\mathcal{A}_\theta$. -/
def IsActionThetaGradientFlow (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (θ : ℝ) (v : SymplectizationCylinder I M) : Prop :=
  IsPerturbedCauchyRiemann α J (fun s t ↦ tauTheta θ (cylSlice v s) t) v

theorem isActionThetaGradientFlow_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (θ : ℝ) (v : SymplectizationCylinder I M) :
    IsActionThetaGradientFlow α J θ v ↔
      IsPerturbedCauchyRiemann α J (fun s t ↦ tauTheta θ (cylSlice v s) t) v := Iff.rfl

/-- Equivalence of `IsActionThetaGradientFlow` with the slicewise ODE
$\partial_s v(s) + \nabla \mathcal{A}_\theta(v_s) = 0$ in $T_{v_s} \mathcal{L}$. -/
theorem isActionThetaGradientFlow_iff_add_actionThetaGrad [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (θ : ℝ) (v : SymplectizationCylinder I M) :
    IsActionThetaGradientFlow α J θ v ↔
      ∀ s : ℝ, cylPartialSField v s + actionThetaGrad α hα J θ (cylSlice v s) = 0 := by
  rw [isActionThetaGradientFlow_def, isPerturbedCauchyRiemann_def]
  refine ⟨fun h s ↦ LoopTangentVector.ext_apply fun t ↦ ?_, fun h s t ↦ ?_⟩
  · simp only [LoopTangentVector.coe_add, LoopTangentVector.coe_zero, cylPartialSField_apply,
      actionThetaGrad_apply]
    rw [← cylPartialT_eq_loopVelocity]
    exact h s t
  · have hs := congrArg (fun ξ : LoopTangentVector I (cylSlice v s) ↦ ξ t) (h s)
    simp only [LoopTangentVector.coe_add, LoopTangentVector.coe_zero, cylPartialSField_apply,
      actionThetaGrad_apply] at hs
    rw [← cylPartialT_eq_loopVelocity] at hs
    exact hs

/-- The gradient flow PDE $\partial_s v + J_t(v)(\partial_t v - r R(v)) = 0$ of the V-shaped
action functional $\mathcal{A}_0$. -/
def IsVShapedGradientFlow (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) : Prop :=
  IsPerturbedCauchyRiemann α J (fun s t ↦ (v (s, t)).1) v

theorem isVShapedGradientFlow_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    IsVShapedGradientFlow α J v ↔ IsPerturbedCauchyRiemann α J (fun s t ↦ (v (s, t)).1) v :=
  Iff.rfl

/-- `IsVShapedGradientFlow` is the $\theta = 0$ specialization of `IsActionThetaGradientFlow`. -/
theorem isVShapedGradientFlow_iff_isActionThetaGradientFlow_zero (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    IsVShapedGradientFlow α J v ↔ IsActionThetaGradientFlow α J 0 v := by
  simp [isVShapedGradientFlow_def, isActionThetaGradientFlow_def]

/-- The delay gradient flow equation
$\partial_s v + J_t(v)\!\left(\partial_t v - \ln \!\left(\int_0^1 e^{r(s, t')}\,dt'\right)
R(v)\right) = 0$ of the V-shaped action functional with delay $\mathcal{A}_1$. -/
def IsVShapedDelayGradientFlow (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) : Prop :=
  IsPerturbedCauchyRiemann α J (fun s _ ↦ cylTau v s) v

theorem isVShapedDelayGradientFlow_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    IsVShapedDelayGradientFlow α J v ↔ IsPerturbedCauchyRiemann α J (fun s _ ↦ cylTau v s) v :=
  Iff.rfl

/-- `IsVShapedDelayGradientFlow` is the $\theta = 1$ specialization of `IsActionThetaGradientFlow`.
-/
theorem isVShapedDelayGradientFlow_iff_isActionThetaGradientFlow_one (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    IsVShapedDelayGradientFlow α J v ↔ IsActionThetaGradientFlow α J 1 v := by
  simp [isVShapedDelayGradientFlow_def, isActionThetaGradientFlow_def, cylTau_def]

/-- The gradient flow system for the Rabinowitz action functional $\mathcal{A}_2$:
$(v, \tau) \in C^\infty(\mathbb{R} \times S^1, \mathbb{R} \times M) \times C^\infty(\mathbb{R},
\mathbb{R})$ solving $\partial_s v + J_t(v)(\partial_t v - \tau(s) R(v)) = 0$ and
$\partial_s \tau(s) + \int_0^1 e^{r(s, t')}\,dt' = 1$. -/
def IsRabinowitzOneGradientFlow (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) (τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧
    IsPerturbedCauchyRiemann α J (fun s _ ↦ τ s) v ∧
    ∀ s : ℝ, deriv τ s + loopExpMean (cylSlice v s) = 1

theorem isRabinowitzOneGradientFlow_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) (τ : ℝ → ℝ) :
    IsRabinowitzOneGradientFlow α J v τ ↔
      ContDiff ℝ ∞ τ ∧
        IsPerturbedCauchyRiemann α J (fun s _ ↦ τ s) v ∧
        ∀ s : ℝ, deriv τ s + loopExpMean (cylSlice v s) = 1 := Iff.rfl

/-- The constrained gradient flow system for the Rabinowitz action functional $\mathcal{A}_3$:
$v$ solves $\partial_s v + J_t(v)(\partial_t v + \mathcal{A}_3(v_s) R(v)) = 0$ and
$v_s \in \overline{\mathcal{L}}$ for every $s \in \mathbb{R}$. -/
def IsRabinowitzTwoGradientFlow (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) : Prop :=
  IsPerturbedCauchyRiemann α J (fun s _ ↦ -actionThree α (cylSlice v s)) v ∧
    ∀ s : ℝ, IsNormalizedLoop (cylSlice v s)

theorem isRabinowitzTwoGradientFlow_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    IsRabinowitzTwoGradientFlow α J v ↔
      IsPerturbedCauchyRiemann α J (fun s _ ↦ -actionThree α (cylSlice v s)) v ∧
        ∀ s : ℝ, IsNormalizedLoop (cylSlice v s) := Iff.rfl

/-- The moduli space $\mathcal{M}_1$ of finite-energy gradient flow cylinders for $\mathcal{A}_1$.
-/
def ModuliSpaceOne (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    Set (SymplectizationCylinder I M) :=
  {v | HasFiniteEnergy α J v ∧ IsVShapedDelayGradientFlow α J v}

theorem moduliSpaceOne_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    ModuliSpaceOne α J = {v | HasFiniteEnergy α J v ∧ IsVShapedDelayGradientFlow α J v} := (rfl)

@[simp, grind =]
theorem mem_moduliSpaceOne_iff (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    v ∈ ModuliSpaceOne α J ↔ HasFiniteEnergy α J v ∧ IsVShapedDelayGradientFlow α J v := Iff.rfl

/-- The subset of finite-energy gradient flow cylinders for $\mathcal{A}_1$ whose delay factor
`cylTau v` is bounded below on $\mathbb{R}$. -/
def ModuliSpaceOneBounded (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    Set (SymplectizationCylinder I M) :=
  {v | HasFiniteEnergy α J v ∧ IsVShapedDelayGradientFlow α J v ∧
    BddBelow (Set.range (cylTau v))}

theorem moduliSpaceOneBounded_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    ModuliSpaceOneBounded α J =
      {v | HasFiniteEnergy α J v ∧ IsVShapedDelayGradientFlow α J v ∧
        BddBelow (Set.range (cylTau v))} := (rfl)

@[simp, grind =]
theorem mem_moduliSpaceOneBounded_iff (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    v ∈ ModuliSpaceOneBounded α J ↔
      HasFiniteEnergy α J v ∧ IsVShapedDelayGradientFlow α J v ∧
        BddBelow (Set.range (cylTau v)) := Iff.rfl

/-- Every bounded-delay solution in `ModuliSpaceOneBounded α J` lies in `ModuliSpaceOne α J`. -/
theorem moduliSpaceOneBounded_subset_moduliSpaceOne (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    ModuliSpaceOneBounded α J ⊆ ModuliSpaceOne α J := fun _ hv ↦ ⟨hv.1, hv.2.1⟩

/-- The moduli space $\mathcal{M}_3$ of finite-energy gradient flow cylinders for $\mathcal{A}_3$.
-/
def ModuliSpaceThree (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    Set (SymplectizationCylinder I M) :=
  {v | HasFiniteEnergy α J v ∧ IsRabinowitzTwoGradientFlow α J v}

theorem moduliSpaceThree_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤) :
    ModuliSpaceThree α J = {v | HasFiniteEnergy α J v ∧ IsRabinowitzTwoGradientFlow α J v} := (rfl)

@[simp, grind =]
theorem mem_moduliSpaceThree_iff (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    v ∈ ModuliSpaceThree α J ↔ HasFiniteEnergy α J v ∧ IsRabinowitzTwoGradientFlow α J v := Iff.rfl

end EnergyAndFlows

end Papers.arxiv_2206_06735
