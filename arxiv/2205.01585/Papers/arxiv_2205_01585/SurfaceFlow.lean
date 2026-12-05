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

public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2205_01585.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2205_01585.GreenIdentities

/-!
# Free-Surface ODE Flow Representation and Exact Volume Conservation

Free-surface potential-flow parametrization $\mathcal{G}^\epsilon$, geometric wall invariance,
interior wall avoidance, non-self-intersection, small-amplitude existence, and exact fluid area
conservation for Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls*
(`arXiv:2205.01585v1`), §2.1 and §2.2.

## Main declarations

- `Papers.arxiv_2205_01585.IsWedgeFlowCurve`, `Papers.arxiv_2205_01585.IsSurfaceFlowFamily`,
  `Papers.arxiv_2205_01585.IsSurfaceFlowMap`, `Papers.arxiv_2205_01585.surfaceFlowMap_injOn`.
- `Papers.arxiv_2205_01585.surfaceFlowMap_mem_wedgeBoundary_iff`,
  `Papers.arxiv_2205_01585.exists_surfaceFlowMap_small_eps`,
  `Papers.arxiv_2205_01585.fluidVolume_surfaceFlow_eq`.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.1--§2.2 (lines 284--500).

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_01585
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped NNReal Real InnerProductSpace Topology
/-! ### 1. Exact ODE Surface Flow Representation and Geometric Properties -/

/-- An integral curve $\tau \mapsto \gamma(\tau)$ of $\nabla V$ on $[[0, \epsilon]]$ starting at
$r_0$ and remaining in the closed $45^\circ$ wedge $\mathcal{W}$. -/
def IsWedgeFlowCurve (V : Plane → ℝ) (ε : ℝ) (r₀ : Plane) (γ : ℝ → Plane) : Prop :=
  γ 0 = r₀ ∧ IsIntegralCurveOn γ (fun _ ↦ gradient V) (uIcc 0 ε) ∧
    ∀ τ ∈ uIcc 0 ε, γ τ ∈ wedgeDomain

theorem isWedgeFlowCurve_def (V : Plane → ℝ) (ε : ℝ) (r₀ : Plane) (γ : ℝ → Plane) :
    IsWedgeFlowCurve V ε r₀ γ ↔
      γ 0 = r₀ ∧ IsIntegralCurveOn γ (fun _ ↦ gradient V) (uIcc 0 ε) ∧
        ∀ τ ∈ uIcc 0 ε, γ τ ∈ wedgeDomain := by rfl

/-- A family $(\tau, s) \mapsto r(\tau, s)$ of wedge integral curves of $\nabla V$ starting on the
flat rest surface $[s, B]$ for $s \in [-B, B]$. -/
def IsSurfaceFlowFamily (V : Plane → ℝ) (B ε : ℝ) (r : ℝ → ℝ → Plane) : Prop :=
  ∀ s ∈ Icc (-B) B, IsWedgeFlowCurve V ε (point2 s B) (fun τ ↦ r τ s)

theorem isSurfaceFlowFamily_def (V : Plane → ℝ) (B ε : ℝ) (r : ℝ → ℝ → Plane) :
    IsSurfaceFlowFamily V B ε r ↔
      ∀ s ∈ Icc (-B) B, IsWedgeFlowCurve V ε (point2 s B) (fun τ ↦ r τ s) := by rfl

/-- A free-surface parametrization $\mathcal{G}^\epsilon : \mathbb{R} \to \mathbb{R}^2$ obtained as
the time-$\epsilon$ evaluation $s \mapsto r(\epsilon, s)$ of a wedge surface-flow family on
$[-B, B]$. -/
def IsSurfaceFlowMap (V : Plane → ℝ) (B ε : ℝ) (G : ℝ → Plane) : Prop :=
  ∃ r : ℝ → ℝ → Plane, IsSurfaceFlowFamily V B ε r ∧ ∀ s ∈ Icc (-B) B, G s = r ε s

theorem isSurfaceFlowMap_def (V : Plane → ℝ) (B ε : ℝ) (G : ℝ → Plane) :
    IsSurfaceFlowMap V B ε G ↔
      ∃ r : ℝ → ℝ → Plane, IsSurfaceFlowFamily V B ε r ∧ ∀ s ∈ Icc (-B) B, G s = r ε s := by rfl

private lemma contDiffOn_gradient_harmonicAt (V : Plane → ℝ) :
    ContDiffOn ℝ 1 (gradient V) {p | HarmonicAt V p} :=
  fun _ hp ↦ (contDiffAt_gradient_of_contDiffAt hp.1).contDiffWithinAt
private lemma gradient_neg_apply (u : Plane → ℝ) (p : Plane) :
    gradient (fun q ↦ -u q) p = -gradient u p := by
  change gradient (-u) p = -gradient u p
  rw [gradient_eq_point2, gradient_eq_point2, ← point2_neg]
  simp [partialX_def, partialY_def, fderiv_neg]
private lemma harmonicAt_neg {u : Plane → ℝ} {p : Plane} (hu : HarmonicAt u p) :
    HarmonicAt (fun q ↦ -u q) p := by
  have h1 : partialX (fun z ↦ -u z) = -partialX u :=
    funext fun z ↦ by change partialX (-u) z = _; simp [partialX_def, fderiv_neg]
  have h2 : partialY (fun z ↦ -u z) = -partialY u :=
    funext fun z ↦ by change partialY (-u) z = _; simp [partialY_def, fderiv_neg]
  refine ⟨hu.1.neg, ?_⟩
  filter_upwards [(isOpen_setOfPred_harmonicAt u).mem_nhds hu] with q hq
  rw [Pi.zero_apply, laplacian_eq_partialXX_add_partialYY hq.1.neg]
  have hxx : partialXX (fun z ↦ -u z) q = -partialXX u q := by
    rw [partialXX_def, h1, partialXX_def, partialX_def, fderiv_neg]; simp [partialX_def]
  have hyy : partialYY (fun z ↦ -u z) q = -partialYY u q := by
    rw [partialYY_def, h2, partialYY_def, partialY_def, fderiv_neg]; simp [partialY_def]
  linarith [partialXX_add_partialYY_eq_zero_of_harmonicAt hq]
private lemma isWedgePotential_neg {V : Plane → ℝ} (hV : IsWedgePotential V) :
    IsWedgePotential (fun q ↦ -V q) := by
  have hx : ∀ q, partialX (fun z ↦ -V z) q = -partialX V q := fun q ↦ by
    change partialX (-V) q = _; simp [partialX_def, fderiv_neg]
  have hy : ∀ q, partialY (fun z ↦ -V z) q = -partialY V q := fun q ↦ by
    change partialY (-V) q = _; simp [partialY_def, fderiv_neg]
  rw [isWedgePotential_def, satisfiesWallNeumann_iff]
  exact ⟨fun _ hr ↦ harmonicAt_neg (hV.harmonicAt hr),
    fun y h ↦ by rw [hx, hy, hV.wallNeumann.partialX_eq_partialY h],
    fun y h ↦ by rw [hx, hy, hV.wallNeumann.partialX_neg_eq_neg_partialY h, neg_neg]⟩
private lemma isIntegralCurveOn_neg_Icc {v : Plane → Plane} {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ v) (Icc (-T) 0)) :
    IsIntegralCurveOn (fun τ ↦ γ (-τ)) (fun _ p ↦ -v p) (Icc 0 T) := fun τ hτ ↦ by
  have hmaps : MapsTo Neg.neg (Icc 0 T) (Icc (-T) 0) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa [Function.comp_def] using
    (hγ (-τ) (hmaps hτ)).scomp τ (hasDerivAt_neg τ).hasDerivWithinAt hmaps
private lemma isIntegralCurveOn_sub_uIcc {v : Plane → Plane} {γ : ℝ → Plane} {ε : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ v) (uIcc 0 ε)) :
    IsIntegralCurveOn (fun τ ↦ γ (ε - τ)) (fun _ p ↦ -v p) (uIcc 0 ε) := fun τ hτ ↦ by
  have hmaps : MapsTo (fun t ↦ ε - t) (uIcc 0 ε) (uIcc 0 ε) := fun t ht ↦ by
    rcases le_total 0 ε with hε | hε
    · rw [uIcc_of_le hε] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [uIcc_of_ge hε] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := (hasDerivAt_const τ ε).sub (hasDerivAt_id' τ)
  simp only [zero_sub] at h1
  simpa [Function.comp_def] using (hγ (ε - τ) (hmaps hτ)).scomp τ h1.hasDerivWithinAt hmaps
private lemma eqOn_Icc_of_contDiffOn_open {U : Set Plane} (hU : IsOpen U) {v : Plane → Plane}
    (hv : ContDiffOn ℝ 1 v U) {T : ℝ} (hT : 0 ≤ T) {γ₁ γ₂ : ℝ → Plane}
    (hγ₁ : IsIntegralCurveOn γ₁ (fun _ ↦ v) (Icc 0 T))
    (hγ₂ : IsIntegralCurveOn γ₂ (fun _ ↦ v) (Icc 0 T))
    (hU₁ : ∀ τ ∈ Icc 0 T, γ₁ τ ∈ U) (hU₂ : ∀ τ ∈ Icc 0 T, γ₂ τ ∈ U)
    (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · intro τ hτ; rw [Icc_self, mem_singleton_iff] at hτ; subst hτ; exact h0
  obtain ⟨_, _, -, -, -, _, -, -, huniq_Ico, -⟩ :=
    ODE.exists_maximalSolutionOn_open hU hv (hU₁ 0 ⟨le_rfl, hT⟩)
  have hnhds0 : ∀ τ ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici 0] τ := fun τ hτ ↦
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hτ.2, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  have h1 := (huniq_Ico T γ₁ hTpos rfl fun τ hτ ↦ ⟨hU₁ τ ⟨hτ.1, hτ.2.le⟩,
    (hγ₁ τ ⟨hτ.1, hτ.2.le⟩).mono_of_mem_nhdsWithin (hnhds0 τ hτ)⟩).2
  have h2 := (huniq_Ico T γ₂ hTpos h0.symm fun τ hτ ↦ ⟨hU₂ τ ⟨hτ.1, hτ.2.le⟩,
    (hγ₂ τ ⟨hτ.1, hτ.2.le⟩).mono_of_mem_nhdsWithin (hnhds0 τ hτ)⟩).2
  have heq_Ico : EqOn γ₁ γ₂ (Ico 0 T) := fun τ hτ ↦ (h1 hτ).trans (h2 hτ).symm
  intro τ hτ
  rcases eq_or_lt_of_le hτ.2 with hτeq | hlt
  · subst hτeq
    have hnhds : Ico 0 τ ∈ 𝓝[<] τ :=
      mem_of_superset (Ioo_mem_nhdsLT hTpos) fun s hs ↦ ⟨hs.1.le, hs.2⟩
    have hle : 𝓝[<] τ ≤ 𝓝[Icc 0 τ] τ :=
      nhdsWithin_le_iff.mpr (mem_of_superset hnhds fun s hs ↦ ⟨hs.1, hs.2.le⟩)
    exact tendsto_nhds_unique ((hγ₁.continuousWithinAt ⟨hT, le_rfl⟩).mono_left hle)
      (((hγ₂.continuousWithinAt ⟨hT, le_rfl⟩).mono_left hle).congr'
        (Filter.Eventually.mono hnhds fun s hs ↦ (heq_Ico hs).symm))
  · exact heq_Ico ⟨hτ.1, hlt⟩
private lemma eqOn_uIcc_of_harmonicAt {V : Plane → ℝ} {ε : ℝ} {γ₁ γ₂ : ℝ → Plane}
    (hγ₁ : IsIntegralCurveOn γ₁ (fun _ ↦ gradient V) (uIcc 0 ε))
    (hγ₂ : IsIntegralCurveOn γ₂ (fun _ ↦ gradient V) (uIcc 0 ε))
    (hU₁ : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (γ₁ τ)) (hU₂ : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (γ₂ τ))
    (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (uIcc 0 ε) := by
  rcases le_total 0 ε with hε | hε
  · rw [uIcc_of_le hε] at *
    exact eqOn_Icc_of_contDiffOn_open (isOpen_setOfPred_harmonicAt V)
      (contDiffOn_gradient_harmonicAt V) hε hγ₁ hγ₂ hU₁ hU₂ h0
  · rw [uIcc_of_ge hε] at *
    have hneg : EqOn (fun τ ↦ γ₁ (-τ)) (fun τ ↦ γ₂ (-τ)) (Icc 0 (-ε)) :=
      eqOn_Icc_of_contDiffOn_open (isOpen_setOfPred_harmonicAt V)
        (contDiffOn_gradient_harmonicAt V).neg (by linarith)
        (isIntegralCurveOn_neg_Icc (by simpa using hγ₁))
        (isIntegralCurveOn_neg_Icc (by simpa using hγ₂))
        (fun τ hτ ↦ hU₁ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        (fun τ hτ ↦ hU₂ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) (by simpa using h0)
    exact fun τ hτ ↦ by simpa using hneg (x := -τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
/-- Uniqueness of wedge integral curves of $\nabla V$ on $[[0, \epsilon]]$: two curves starting at
the same initial point $r_0$ agree everywhere on $[[0, \epsilon]]$. -/
theorem wedgeFlowCurve_eqOn {V : Plane → ℝ} (hV : IsWedgePotential V) {ε : ℝ} {r₀ : Plane}
    {γ₁ γ₂ : ℝ → Plane} (hγ₁ : IsWedgeFlowCurve V ε r₀ γ₁) (hγ₂ : IsWedgeFlowCurve V ε r₀ γ₂) :
    EqOn γ₁ γ₂ (uIcc 0 ε) :=
  eqOn_uIcc_of_harmonicAt hγ₁.2.1 hγ₂.2.1
    (fun τ hτ ↦ hV.harmonicAt (hγ₁.2.2 τ hτ)) (fun τ hτ ↦ hV.harmonicAt (hγ₂.2.2 τ hτ))
    (hγ₁.1.trans hγ₂.1.symm)
/-- Uniqueness of the surface flow map $\mathcal{G}^\epsilon$ on $[-B, B]$ for a given wedge
potential $V$. -/
theorem surfaceFlowMap_eqOn {V : Plane → ℝ} (hV : IsWedgePotential V) {B ε : ℝ}
    {G₁ G₂ : ℝ → Plane} (hG₁ : IsSurfaceFlowMap V B ε G₁) (hG₂ : IsSurfaceFlowMap V B ε G₂) :
    EqOn G₁ G₂ (Icc (-B) B) := by
  obtain ⟨r₁, hr₁, hG₁_eq⟩ := hG₁; obtain ⟨r₂, hr₂, hG₂_eq⟩ := hG₂
  exact fun s hs ↦ by
    rw [hG₁_eq s hs, hG₂_eq s hs]; exact wedgeFlowCurve_eqOn hV (hr₁ s hs) (hr₂ s hs) right_mem_uIcc
/-- Non-self-intersection (injectivity) of the free-surface flow map $\mathcal{G}^\epsilon$ on
$[-B, B]$, deduced by backward uniqueness of integral curves of $\nabla V$. -/
theorem surfaceFlowMap_injOn {V : Plane → ℝ} (hV : IsWedgePotential V) {B ε : ℝ}
    {G : ℝ → Plane} (hG : IsSurfaceFlowMap V B ε G) : InjOn G (Icc (-B) B) := by
  obtain ⟨r, hr, hG_eq⟩ := hG; intro s₁ hs₁ s₂ hs₂ heq
  have h1 := hr s₁ hs₁; have h2 := hr s₂ hs₂
  have hsub_mem : ∀ τ ∈ uIcc 0 ε, ε - τ ∈ uIcc 0 ε := fun τ hτ ↦ by
    rcases le_total 0 ε with hε | hε
    · rw [uIcc_of_le hε] at hτ ⊢; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    · rw [uIcc_of_ge hε] at hτ ⊢; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hrev₁ : IsIntegralCurveOn (fun τ ↦ r (ε - τ) s₁)
      (fun _ ↦ gradient (fun q ↦ -V q)) (uIcc 0 ε) := by
    simpa [funext (gradient_neg_apply V)] using isIntegralCurveOn_sub_uIcc h1.2.1
  have hrev₂ : IsIntegralCurveOn (fun τ ↦ r (ε - τ) s₂)
      (fun _ ↦ gradient (fun q ↦ -V q)) (uIcc 0 ε) := by
    simpa [funext (gradient_neg_apply V)] using isIntegralCurveOn_sub_uIcc h2.2.1
  have hback := eqOn_uIcc_of_harmonicAt (V := fun q ↦ -V q) hrev₁ hrev₂
    (fun τ hτ ↦ (isWedgePotential_neg hV).harmonicAt (h1.2.2 (ε - τ) (hsub_mem τ hτ)))
    (fun τ hτ ↦ (isWedgePotential_neg hV).harmonicAt (h2.2.2 (ε - τ) (hsub_mem τ hτ)))
    (by simpa [hG_eq s₁ hs₁, hG_eq s₂ hs₂] using heq) right_mem_uIcc
  simpa [sub_self, h1.1, h2.1, point2_eq_iff] using hback
private lemma zero_invariant_Icc {V : Plane → ℝ} (hV : IsWedgePotential V) {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → Plane} (hγ : IsIntegralCurveOn γ (fun _ ↦ gradient V) (Icc 0 T))
    (hU : ∀ τ ∈ Icc 0 T, HarmonicAt V (γ τ)) (h0 : γ 0 = 0) : ∀ τ ∈ Icc 0 T, γ τ = 0 := by
  have hconst : IsIntegralCurveOn (fun _ : ℝ ↦ (0 : Plane)) (fun _ ↦ gradient V) (Icc 0 T) := by
    intro τ _
    change HasDerivWithinAt (fun _ : ℝ ↦ (0 : Plane)) (gradient V 0) (Icc 0 T) τ
    rw [hV.gradient_zero]; exact (hasDerivAt_const τ (0 : Plane)).hasDerivWithinAt
  exact fun τ hτ ↦ eqOn_Icc_of_contDiffOn_open (isOpen_setOfPred_harmonicAt V)
    (contDiffOn_gradient_harmonicAt V) hT hγ hconst hU (fun _ _ ↦ hV.harmonicAt (by simp)) h0 hτ
private lemma wall_ray_invariant_Icc {V : Plane → ℝ} (hV : IsWedgePotential V)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (htang : ∀ y > 0, partialX V (point2 (sgn * y) y) = sgn * partialY V (point2 (sgn * y) y))
    {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → Plane}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ gradient V) (Icc 0 T))
    (hU : ∀ τ ∈ Icc 0 T, HarmonicAt V (γ τ))
    (h0 : 0 < γ 0 1 ∧ γ 0 0 = sgn * γ 0 1) :
    ∀ τ ∈ Icc 0 T, 0 < γ τ 1 ∧ γ τ 0 = sgn * γ τ 1 := by
  let ray : Set Plane := {r | 0 < r 1 ∧ r 0 = sgn * r 1}
  have hray_sub : ray ⊆ wedgeDomain := fun r ⟨hy, hx⟩ ↦ by
    rw [mem_wedgeDomain_iff, hx, abs_mul, abs_of_pos hy]; rcases hsgn with rfl | rfl <;> simp
  let S : Set ℝ := {τ ∈ Icc 0 T | ∀ σ ∈ Icc 0 τ, γ σ ∈ ray}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, fun σ hσ ↦ by
    rw [Icc_self, mem_singleton_iff] at hσ; subst hσ; exact h0⟩
  let τstar : ℝ := sSup S
  have hlub : IsLUB S τstar := isLUB_csSup ⟨0, h0S⟩ ⟨T, fun _ hτ ↦ hτ.1.2⟩
  have hτ_range : τstar ∈ Icc 0 T := ⟨hlub.1 h0S, hlub.2 fun _ hτ ↦ hτ.1.2⟩
  have hbefore : ∀ σ ∈ Ico 0 τstar, γ σ ∈ ray := fun σ hσ ↦ by
    obtain ⟨τ, hτS, hστ, -⟩ := hlub.exists_between hσ.2; exact hτS.2 σ ⟨hσ.1, hστ.le⟩
  have hτ_ray : γ τstar ∈ ray := by
    rcases eq_or_lt_of_le hτ_range.1 with h0eq | hpos
    · rw [← h0eq]; exact h0
    have hnhds : Ico 0 τstar ∈ 𝓝[<] τstar :=
      mem_of_superset (Ioo_mem_nhdsLT hpos) fun s hs ↦ ⟨hs.1.le, hs.2⟩
    have hcont_lt : Tendsto γ (𝓝[<] τstar) (𝓝 (γ τstar)) :=
      (hγ.continuousOn.continuousWithinAt hτ_range).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset hnhds fun s hs ↦ ⟨hs.1, hs.2.le.trans hτ_range.2⟩))
    have hc0 := (contDiff_coord0 (n := 1)).continuous.continuousAt.tendsto.comp hcont_lt
    have hc1 := (contDiff_coord1 (n := 1)).continuous.continuousAt.tendsto.comp hcont_lt
    have hx_eq : γ τstar 0 = sgn * γ τstar 1 :=
      tendsto_nhds_unique hc0 ((hc1.const_mul sgn).congr'
        (Filter.Eventually.mono hnhds fun s hs ↦ (hbefore s hs).2.symm))
    have hy_nonneg : 0 ≤ γ τstar 1 :=
      ge_of_tendsto hc1 (Filter.Eventually.mono hnhds fun s hs ↦ (hbefore s hs).1.le)
    rcases eq_or_lt_of_le hy_nonneg with hy0 | hypos
    · exfalso
      have hγτ0 : γ τstar = 0 := by
        rw [← point2_eta (γ τstar), hx_eq, ← hy0, mul_zero, point2_zero_zero]
      have hrev : IsIntegralCurveOn (fun t ↦ γ (τstar - t))
          (fun _ ↦ gradient (fun q ↦ -V q)) (Icc 0 τstar) := by
        have hc := isIntegralCurveOn_sub_uIcc (ε := τstar)
          (by rw [uIcc_of_le hpos.le]; exact hγ.mono (Icc_subset_Icc_right hτ_range.2))
        rw [uIcc_of_le hpos.le] at hc; simpa [funext (gradient_neg_apply V)] using hc
      have hzb := zero_invariant_Icc (isWedgePotential_neg hV) hpos.le hrev
        (fun t ht ↦ (isWedgePotential_neg hV).harmonicAt (by
          rcases eq_or_lt_of_le (show τstar - t ≤ τstar by linarith [ht.1]) with heq | hlt
          · rw [heq, hγτ0]; simp
          · exact hray_sub (hbefore (τstar - t) ⟨by linarith [ht.2], hlt⟩)))
        (by simpa using hγτ0) τstar ⟨hpos.le, le_rfl⟩
      simp only [sub_self] at hzb; have : γ 0 1 = 0 := by rw [hzb]; simp
      linarith [h0.1]
    · exact ⟨hypos, hx_eq⟩
  have hτS : τstar ∈ S := ⟨hτ_range, fun σ hσ ↦ by
    rcases eq_or_lt_of_le hσ.2 with rfl | hlt; exacts [hτ_ray, hbefore σ ⟨hσ.1, hlt⟩]⟩
  have hτ_eq_T : τstar = T := by
    by_contra hne; have hltT : τstar < T := lt_of_le_of_ne hτ_range.2 hne
    let y₀ : ℝ := γ τstar 1; have hy₀ : 0 < y₀ := hτ_ray.1
    have hp₀ : point2 (sgn * y₀) y₀ = γ τstar := by rw [← hτ_ray.2, point2_eta]
    let f1 : ℝ → ℝ := fun y ↦ partialY V (point2 (sgn * y) y)
    have hf1_cd : ContDiffAt ℝ 1 f1 y₀ :=
      ContDiffAt.comp (g := partialY V) (f := fun y ↦ point2 (sgn * y) y) y₀
        (contDiffAt_partialY (k := 1) (hp₀ ▸ (hU τstar hτ_range).1))
        (contDiff_point2 (contDiff_const.mul contDiff_id) contDiff_id).contDiffAt
    obtain ⟨y, hy_init, δ₁, hδ₁, hy_ode⟩ :=
      hf1_cd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τstar
    obtain ⟨δ₂, hδ₂, hball_pos⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hy_ode τstar ⟨by linarith, by linarith⟩).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (hy_init.symm ▸ hy₀)))
    let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (T - τstar)
    have hδpos : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (sub_pos.mpr hltT)
    let α : ℝ → Plane := fun s ↦ point2 (sgn * y (τstar + s)) (y (τstar + s))
    have hy_pos_on : ∀ s ∈ Icc 0 δ, 0 < y (τstar + s) := fun s hs ↦ by
      apply hball_pos; rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (min (δ₁ / 2) (δ₂ / 2)) (T - τstar),
        min_le_right (δ₁ / 2) (δ₂ / 2)]
    have hα_ray : ∀ s ∈ Icc 0 δ, α s ∈ ray :=
      fun s hs ↦ ⟨by simpa [α] using hy_pos_on s hs, by simp [α]⟩
    have hα_ic : IsIntegralCurveOn α (fun _ ↦ gradient V) (Icc 0 δ) := fun s hs ↦ by
      have hmem_Ioo : τstar + s ∈ Ioo (τstar - δ₁) (τstar + δ₁) :=
        ⟨by linarith [hs.1, hδ₁], by
          linarith [hs.2, min_le_left (min (δ₁ / 2) (δ₂ / 2)) (T - τstar),
            min_le_left (δ₁ / 2) (δ₂ / 2)]⟩
      have hyd : HasDerivAt (fun u ↦ y (τstar + u)) (f1 (y (τstar + s))) s := by
        simpa [Function.comp_def] using
          (hy_ode (τstar + s) hmem_Ioo).comp s ((hasDerivAt_id' s).const_add τstar)
      have hαd := hasDerivAt_point2 (hyd.const_mul sgn) hyd
      change HasDerivWithinAt α (gradient V (α s)) (Icc 0 δ) s
      rw [gradient_eq_point2]; dsimp [α, f1]; rw [htang (y (τstar + s)) (hy_pos_on s hs)]
      exact hαd.hasDerivWithinAt
    have hγ_shift : IsIntegralCurveOn (fun s ↦ γ (τstar + s)) (fun _ ↦ gradient V) (Icc 0 δ) :=
      fun s hs ↦ by
        have hmaps : MapsTo (fun u ↦ τstar + u) (Icc 0 δ) (Icc 0 T) := fun u hu ↦
          ⟨by linarith [hτ_range.1, hu.1],
            by linarith [hu.2, min_le_right (min (δ₁ / 2) (δ₂ / 2)) (T - τstar)]⟩
        simpa [Function.comp_def] using
          (hγ (τstar + s) (hmaps hs)).scomp s
            ((hasDerivAt_id' s).const_add τstar).hasDerivWithinAt hmaps
    have heq_shift := eqOn_Icc_of_contDiffOn_open (isOpen_setOfPred_harmonicAt V)
      (contDiffOn_gradient_harmonicAt V) hδpos.le hγ_shift hα_ic
      (fun s hs ↦ hU (τstar + s) ⟨by linarith [hτ_range.1, hs.1],
        by linarith [hs.2, min_le_right (min (δ₁ / 2) (δ₂ / 2)) (T - τstar)]⟩)
      (fun s hs ↦ hV.harmonicAt (hray_sub (hα_ray s hs))) (by simp [α, hy_init, hp₀])
    have hmemS_plus : τstar + δ ∈ S :=
      ⟨⟨by linarith [hτ_range.1, hδpos],
        by linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) (T - τstar)]⟩, fun σ hσ ↦ by
        rcases le_or_gt σ τstar with hle | hgt
        · exact hτS.2 σ ⟨hσ.1, hle⟩
        · have hs : σ - τstar ∈ Icc 0 δ := ⟨by linarith, by linarith [hσ.2]⟩
          have heq_σ : γ (τstar + (σ - τstar)) = α (σ - τstar) := heq_shift hs
          rw [add_sub_cancel] at heq_σ; rw [heq_σ]; exact hα_ray (σ - τstar) hs⟩
    linarith [hlub.1 hmemS_plus]
  rw [hτ_eq_T] at hτS; exact hτS.2
private lemma wall_ray_invariant_uIcc {V : Plane → ℝ} (hV : IsWedgePotential V)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (htang : ∀ {W : Plane → ℝ}, IsWedgePotential W →
      ∀ y > 0, partialX W (point2 (sgn * y) y) = sgn * partialY W (point2 (sgn * y) y))
    {ε : ℝ} {γ : ℝ → Plane} (hγ : IsIntegralCurveOn γ (fun _ ↦ gradient V) (uIcc 0 ε))
    (hU : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (γ τ)) (h0 : 0 < γ 0 1 ∧ γ 0 0 = sgn * γ 0 1) :
    ∀ τ ∈ uIcc 0 ε, 0 < γ τ 1 ∧ γ τ 0 = sgn * γ τ 1 := by
  rcases le_total 0 ε with hε | hε
  · rw [uIcc_of_le hε] at *; exact wall_ray_invariant_Icc hV hsgn (htang hV) hε hγ hU h0
  · rw [uIcc_of_ge hε] at *
    have hneg_ic : IsIntegralCurveOn (fun τ ↦ γ (-τ))
        (fun _ ↦ gradient (fun q ↦ -V q)) (Icc 0 (-ε)) := by
      simpa [funext (gradient_neg_apply V)] using isIntegralCurveOn_neg_Icc (by simpa using hγ)
    have h := wall_ray_invariant_Icc (isWedgePotential_neg hV) hsgn
      (htang (isWedgePotential_neg hV)) (by linarith) hneg_ic
      (fun τ hτ ↦ harmonicAt_neg (hU (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
      (by simpa using h0)
    exact fun τ hτ ↦ by simpa using h (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
private lemma wedgeBoundary_invariant_uIcc {V : Plane → ℝ} (hV : IsWedgePotential V) {ε : ℝ}
    {γ : ℝ → Plane} (hγ : IsIntegralCurveOn γ (fun _ ↦ gradient V) (uIcc 0 ε))
    (hU : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (γ τ)) (h0 : γ 0 ∈ wedgeBoundary) :
    ∀ τ ∈ uIcc 0 ε, γ τ ∈ wedgeBoundary := by
  rw [wedgeBoundary_eq_zero_union_walls] at h0
  rcases h0 with (h0z | h0R) | h0L
  · intro τ hτ; rw [wedgeBoundary_eq_zero_union_walls]; left; left
    rcases le_total 0 ε with hε | hε
    · rw [uIcc_of_le hε] at *; exact zero_invariant_Icc hV hε hγ hU h0z τ hτ
    · rw [uIcc_of_ge hε] at *
      have hneg_ic : IsIntegralCurveOn (fun t ↦ γ (-t))
          (fun _ ↦ gradient (fun q ↦ -V q)) (Icc 0 (-ε)) := by
        simpa [funext (gradient_neg_apply V)] using isIntegralCurveOn_neg_Icc (by simpa using hγ)
      simpa using zero_invariant_Icc (isWedgePotential_neg hV) (by linarith) hneg_ic
        (fun t ht ↦ harmonicAt_neg (hU (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩))
        (by simpa using h0z) (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  · intro τ hτ; rw [wedgeBoundary_eq_zero_union_walls]; left; right
    simpa using wall_ray_invariant_uIcc hV (Or.inl rfl)
      (fun hW y hy ↦ by simpa using hW.wallNeumann.partialX_eq_partialY hy)
      hγ hU (by simpa using h0R) τ hτ
  · intro τ hτ; rw [wedgeBoundary_eq_zero_union_walls]; right
    simpa using wall_ray_invariant_uIcc hV (Or.inr rfl)
      (fun hW y hy ↦ by simpa using hW.wallNeumann.partialX_neg_eq_neg_partialY hy)
      hγ hU (by simpa using h0L) τ hτ
private lemma wedgeBoundary_backward_uIcc {V : Plane → ℝ} (hV : IsWedgePotential V) {ε : ℝ}
    {γ : ℝ → Plane} (hγ : IsIntegralCurveOn γ (fun _ ↦ gradient V) (uIcc 0 ε))
    (hU : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (γ τ)) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ uIcc 0 ε)
    (hbd : γ τ₀ ∈ wedgeBoundary) : γ 0 ∈ wedgeBoundary := by
  have hsub : uIcc 0 τ₀ ⊆ uIcc 0 ε := uIcc_subset_uIcc left_mem_uIcc hτ₀
  have hsub_mem : ∀ t ∈ uIcc 0 τ₀, τ₀ - t ∈ uIcc 0 τ₀ := fun t ht ↦ by
    rcases le_total 0 τ₀ with h0 | h0
    · rw [uIcc_of_le h0] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [uIcc_of_ge h0] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev : IsIntegralCurveOn (fun t ↦ γ (τ₀ - t))
      (fun _ ↦ gradient (fun q ↦ -V q)) (uIcc 0 τ₀) := by
    simpa [funext (gradient_neg_apply V)] using isIntegralCurveOn_sub_uIcc (hγ.mono hsub)
  simpa using wedgeBoundary_invariant_uIcc (isWedgePotential_neg hV) hrev
    (fun t ht ↦ harmonicAt_neg (hU (τ₀ - t) (hsub (hsub_mem t ht))))
    (by simpa using hbd) τ₀ right_mem_uIcc
private lemma wedgeInterior_invariant_uIcc {V : Plane → ℝ} (hV : IsWedgePotential V) {ε : ℝ}
    {γ : ℝ → Plane} (hγ : IsIntegralCurveOn γ (fun _ ↦ gradient V) (uIcc 0 ε))
    (hU : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (γ τ)) (h0 : γ 0 ∈ wedgeInterior) :
    ∀ τ ∈ uIcc 0 ε, γ τ ∈ wedgeInterior := by
  intro τ hτ; by_contra hnot
  rw [mem_wedgeInterior_iff, not_lt] at hnot
  let g : ℝ → ℝ := fun σ ↦ γ σ 1 - |γ σ 0|
  have hγc : ContinuousOn γ (uIcc 0 τ) := hγ.continuousOn.mono (uIcc_subset_uIcc left_mem_uIcc hτ)
  have hg_cont : ContinuousOn g (uIcc 0 τ) :=
    ((contDiff_coord1 (n := 1)).continuous.comp_continuousOn hγc).sub
      ((contDiff_coord0 (n := 1)).continuous.comp_continuousOn hγc).abs
  have hg0 : 0 < g 0 := sub_pos.mpr (mem_wedgeInterior_iff _ |>.mp h0)
  have hgτ : g τ ≤ 0 := sub_nonpos.mpr hnot
  obtain ⟨σ, hσ, hgσ⟩ := intermediate_value_uIcc hg_cont
    (by rw [uIcc_of_ge (hgτ.trans hg0.le)]; exact ⟨hgτ, hg0.le⟩)
  exact Set.disjoint_left.mp disjoint_wedgeInterior_wedgeBoundary h0
    (wedgeBoundary_backward_uIcc hV hγ hU (uIcc_subset_uIcc left_mem_uIcc hτ hσ)
      (by rw [mem_wedgeBoundary_iff]; exact sub_eq_zero.mp hgσ))
/-- Right-endpoint permanence: $\mathcal{G}^\epsilon(B)$ remains on the open right rigid wall for
$B > 0$. -/
theorem surfaceFlowMap_right_endpoint_mem_rightWall {B ε : ℝ} (hB : 0 < B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) {G : ℝ → Plane} (hG : IsSurfaceFlowMap V B ε G) :
    G B ∈ rightWall := by
  obtain ⟨r, hr, hG_eq⟩ := hG; have hmem : B ∈ Icc (-B) B := ⟨by linarith, le_rfl⟩
  have h0_eq : r 0 B = point2 B B := (hr B hmem).1
  rw [hG_eq B hmem]
  simpa using wall_ray_invariant_uIcc hV (Or.inl rfl)
    (fun hW y hy ↦ by simpa using hW.wallNeumann.partialX_eq_partialY hy)
    (hr B hmem).2.1 (fun τ hτ ↦ hV.harmonicAt ((hr B hmem).2.2 τ hτ))
    (by rw [h0_eq]; simp [hB]) ε right_mem_uIcc
/-- Left-endpoint permanence: $\mathcal{G}^\epsilon(-B)$ remains on the open left rigid wall for
$B > 0$. -/
theorem surfaceFlowMap_left_endpoint_mem_leftWall {B ε : ℝ} (hB : 0 < B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) {G : ℝ → Plane} (hG : IsSurfaceFlowMap V B ε G) :
    G (-B) ∈ leftWall := by
  obtain ⟨r, hr, hG_eq⟩ := hG; have hmem : -B ∈ Icc (-B) B := ⟨le_rfl, by linarith⟩
  have h0_eq : r 0 (-B) = point2 (-B) B := (hr (-B) hmem).1
  rw [hG_eq (-B) hmem]
  simpa using wall_ray_invariant_uIcc hV (Or.inr rfl)
    (fun hW y hy ↦ by simpa using hW.wallNeumann.partialX_neg_eq_neg_partialY hy)
    (hr (-B) hmem).2.1 (fun τ hτ ↦ hV.harmonicAt ((hr (-B) hmem).2.2 τ hτ))
    (by rw [h0_eq]; simp [hB]) ε right_mem_uIcc
/-- Both free-surface endpoints $\mathcal{G}^\epsilon(B)$ and $\mathcal{G}^\epsilon(-B)$ lie on the
inclined boundary $\partial\mathcal{W}$ for $B > 0$. -/
theorem surfaceFlowMap_endpoints_mem_wedgeBoundary {B ε : ℝ} (hB : 0 < B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) {G : ℝ → Plane} (hG : IsSurfaceFlowMap V B ε G) :
    G B ∈ wedgeBoundary ∧ G (-B) ∈ wedgeBoundary := by
  rw [wedgeBoundary_eq_zero_union_walls]
  exact ⟨Or.inl (Or.inr (surfaceFlowMap_right_endpoint_mem_rightWall hB hV hG)),
    Or.inr (surfaceFlowMap_left_endpoint_mem_leftWall hB hV hG)⟩
/-- Interior points $s \in (-B, B)$ of the free surface $\mathcal{G}^\epsilon$ strictly avoid the
rigid walls and remain in the open wedge interior. -/
theorem surfaceFlowMap_interior_mem_wedgeInterior {B ε s : ℝ} (hs : s ∈ Ioo (-B) B)
    {V : Plane → ℝ} (hV : IsWedgePotential V) {G : ℝ → Plane} (hG : IsSurfaceFlowMap V B ε G) :
    G s ∈ wedgeInterior := by
  obtain ⟨r, hr, hG_eq⟩ := hG; have hs_Icc : s ∈ Icc (-B) B := Ioo_subset_Icc_self hs
  have h0_eq : r 0 s = point2 s B := (hr s hs_Icc).1
  rw [hG_eq s hs_Icc]
  exact wedgeInterior_invariant_uIcc hV (hr s hs_Icc).2.1
    (fun τ hτ ↦ hV.harmonicAt ((hr s hs_Icc).2.2 τ hτ))
    (by rw [h0_eq]; simp [abs_lt, hs.1, hs.2]) ε right_mem_uIcc
/-- For $s \in [-B, B]$, the free surface $\mathcal{G}^\epsilon(s)$ intersects the rigid wall
$\partial\mathcal{W}$ if and only if $s = -B$ or $s = B$. -/
theorem surfaceFlowMap_mem_wedgeBoundary_iff {B ε s : ℝ} (hs : s ∈ Icc (-B) B) {V : Plane → ℝ}
    (hV : IsWedgePotential V) {G : ℝ → Plane} (hG : IsSurfaceFlowMap V B ε G) :
    G s ∈ wedgeBoundary ↔ s = -B ∨ s = B := by
  obtain ⟨r, hr, hG_eq⟩ := hG; have h1 := hr s hs
  have h0_eq : r 0 s = point2 s B := h1.1
  have hU : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (r τ s) := fun τ hτ ↦ hV.harmonicAt (h1.2.2 τ hτ)
  have hiff : point2 s B ∈ wedgeBoundary ↔ r ε s ∈ wedgeBoundary :=
    ⟨fun h ↦ wedgeBoundary_invariant_uIcc hV h1.2.1 hU (by rwa [h0_eq]) ε right_mem_uIcc,
      fun h ↦ h0_eq ▸ wedgeBoundary_backward_uIcc hV h1.2.1 hU right_mem_uIcc h⟩
  rw [hG_eq s hs, ← hiff, mem_wedgeBoundary_iff, point2_zero_apply, point2_one_apply]
  have hB : 0 ≤ B := by linarith [hs.1, hs.2]
  constructor
  · intro habs
    rcases le_or_gt 0 s with hs0 | hs0
    · right; rw [abs_of_nonneg hs0] at habs; exact habs.symm
    · left; rw [abs_of_neg hs0] at habs; linarith
  · rintro (rfl | rfl) <;> simp [abs_of_nonneg hB]
/-- Local existence of the surface flow map $\mathcal{G}^\epsilon$ for small $|\epsilon|$: for any
$B \in \mathbb{R}$ and wedge potential $V$, there exists $\epsilon_0 > 0$ such that
$\mathcal{G}^\epsilon$ exists whenever $|\epsilon| \le \epsilon_0$. -/
theorem exists_surfaceFlowMap_small_eps (B : ℝ) {V : Plane → ℝ}
    (hV : IsWedgePotential V) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ∃ G : ℝ → Plane, IsSurfaceFlowMap V B ε G := by
  let U : Set Plane := {p | HarmonicAt V p}
  let SB : Set Plane := (fun s : ℝ ↦ point2 s B) '' Icc (-B) B
  have hSB_compact : IsCompact SB :=
    isCompact_Icc.image (continuous_point2 continuous_id continuous_const)
  have hSB_sub : SB ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩; exact hV.harmonicAt (by simp [abs_le, hs.1, hs.2])
  obtain ⟨δ, hδpos, hδU⟩ :=
    hSB_compact.exists_thickening_subset_open (isOpen_setOfPred_harmonicAt V) hSB_sub
  let a : ℝ := δ / 2; have hapos : 0 < a := half_pos hδpos
  have hK_U : cthickening a SB ⊆ U :=
    (cthickening_subset_thickening' hδpos (half_lt_self hδpos) SB).trans hδU
  obtain ⟨M, hM⟩ := hSB_compact.cthickening.exists_bound_of_continuousOn
    ((contDiffOn_gradient_harmonicAt V).continuousOn.mono hK_U)
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩; let aNN : ℝ≥0 := ⟨a, hapos.le⟩
  let ε₀ : ℝ := a / ((L : ℝ) + 1); have hε₀ : 0 < ε₀ := by positivity
  let t0_mem : (0 : ℝ) ∈ Icc (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  let t0 : Icc (-ε₀) ε₀ := ⟨0, t0_mem⟩
  have hexists : ∀ s ∈ Icc (-B) B, ∃ α : ℝ → Plane, α 0 = point2 s B ∧
      (∀ τ ∈ Icc (-ε₀) ε₀, HasDerivWithinAt α (gradient V (α τ)) (Icc (-ε₀) ε₀) τ) ∧
      ∀ τ ∈ Icc (-ε₀) ε₀, α τ ∈ U := by
    intro s hs
    have hball_K : closedBall (point2 s B) a ⊆ cthickening a SB := by
      rw [hSB_compact.cthickening_eq_biUnion_closedBall hapos.le]
      exact subset_biUnion_of_mem (u := fun x ↦ closedBall x a)
        (mem_image_of_mem (fun σ ↦ point2 σ B) hs)
    obtain ⟨Ks, hLip⟩ := ((contDiffOn_gradient_harmonicAt V).mono
      (hball_K.trans hK_U)).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    have hm : (L : ℝ) * max (ε₀ - (t0 : ℝ)) ((t0 : ℝ) - (-ε₀)) ≤ (aNN : ℝ) - (0 : ℝ≥0) := by
      change (L : ℝ) * max (ε₀ - 0) (0 - (-ε₀)) ≤ a - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      calc (L : ℝ) * (a / ((L : ℝ) + 1)) = ((L : ℝ) / ((L : ℝ) + 1)) * a := by ring
        _ ≤ 1 * a := by gcongr; rw [div_le_one (by positivity)]; linarith [L.2]
        _ = a := one_mul a
    have hpl : IsPicardLindelof (fun _ ↦ gradient V) t0 (point2 s B) aNN 0 L Ks :=
      IsPicardLindelof.of_time_independent (fun x hx ↦ (hM x (hball_K hx)).trans (le_max_left _ _))
        hLip hm
    have hx0 : point2 s B ∈ closedBall (point2 s B) ((0 : ℝ≥0) : ℝ) := by simp
    obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx0
    refine ⟨β.compProj, ?_, fun τ hτ ↦ ?_,
      fun _ _ ↦ hK_U (hball_K (β.compProj_mem_closedBall hpl.mul_max_le))⟩
    · change β.compProj t0 = _; rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
    · refine (ODE.hasDerivWithinAt_picard_Icc t0_mem hpl.continuousOn_uncurry
        β.continuous_compProj.continuousOn (fun _ _ ↦ β.compProj_mem_closedBall hpl.mul_max_le)
        (point2 s B) hτ).congr_of_mem (fun t' ht' ↦ ?_) hτ
      have h1 : (ODE.FunSpace.next hpl hx0 β).compProj t' = β.compProj t' :=
        congrArg (fun g : ODE.FunSpace t0 (point2 s B) 0 L ↦ g.compProj t') hβ
      rw [← h1, ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  classical
  choose α hα using hexists
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  let r : ℝ → ℝ → Plane := fun τ s ↦ if hs : s ∈ Icc (-B) B then α s hs τ else 0
  refine ⟨fun s ↦ r ε s, r, fun s hs ↦ ?_, fun _ _ ↦ rfl⟩
  rw [show (fun τ ↦ r τ s) = α s hs from funext fun _ ↦ dite_eq_left hs]
  have hsub_ε : uIcc 0 ε ⊆ Icc (-ε₀) ε₀ := by
    obtain ⟨h1, h2⟩ := abs_le.mp hε; exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨h1, h2⟩
  have hic : IsIntegralCurveOn (α s hs) (fun _ ↦ gradient V) (uIcc 0 ε) :=
    IsIntegralCurveOn.mono (fun τ hτ ↦ (hα s hs).2.1 τ hτ) hsub_ε
  have hU_mem : ∀ τ ∈ uIcc 0 ε, HarmonicAt V (α s hs τ) := fun τ hτ ↦ (hα s hs).2.2 τ (hsub_ε hτ)
  have hs0 : α s hs 0 ∈ wedgeDomain := by rw [(hα s hs).1]; simp [abs_le, hs.1, hs.2]
  refine ⟨(hα s hs).1, hic, ?_⟩
  rcases eq_or_lt_of_le (mem_wedgeDomain_iff _ |>.mp hs0) with hbd | hint
  · exact fun τ hτ ↦ wedgeBoundary_subset_wedgeDomain
      (wedgeBoundary_invariant_uIcc hV hic hU_mem (mem_wedgeBoundary_iff _ |>.mpr hbd.symm) τ hτ)
  · exact fun τ hτ ↦ wedgeInterior_subset_wedgeDomain
      (wedgeInterior_invariant_uIcc hV hic hU_mem (mem_wedgeInterior_iff _ |>.mpr hint) τ hτ)
/-! ### Exact Fluid Volume Conservation Along Surface Flow Families -/
private lemma partial2_comm {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F))
    {τ s : ℝ} {g : ℝ → ℝ} (hg : ∀ᶠ σ in 𝓝 s, fderiv ℝ (Function.uncurry F) (τ, σ) (1, 0) = g σ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (F q.1) q.2) (τ, s) (1, 0) = deriv g s := by
  have hs_eq : ∀ t σ, deriv (F t) σ = fderiv ℝ (Function.uncurry F) (t, σ) (0, 1) := fun t σ ↦
    ((hF.differentiable (by norm_num) (t, σ)).hasFDerivAt.comp_hasDerivAt σ
      ((hasDerivAt_const σ t).prodMk (hasDerivAt_id' σ))).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (τ, s) :=
    (hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero (τ, s)
  let L01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let L10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hL : fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (F q.1) q.2) (τ, s) (1, 0) =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (τ, s) (1, 0) (0, 1) := by
    rw [show (fun q : ℝ × ℝ ↦ deriv (F q.1) q.2) = L01 ∘ fderiv ℝ (Function.uncurry F) from
      funext fun q ↦ hs_eq q.1 q.2, (L01.hasFDerivAt.comp (τ, s) hfd.hasFDerivAt).fderiv]; rfl
  have hR : fderiv ℝ (fderiv ℝ (Function.uncurry F)) (τ, s) (0, 1) (1, 0) =
      deriv (fun σ ↦ fderiv ℝ (Function.uncurry F) (τ, σ) (1, 0)) s := by
    have hcomp : HasDerivAt (fun σ ↦ fderiv ℝ (Function.uncurry F) (τ, σ) (1, 0))
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (τ, s) (0, 1) (1, 0)) s :=
      (L10.hasFDerivAt.comp (τ, s) hfd.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_const s τ).prodMk (hasDerivAt_id' s))
    exact hcomp.deriv.symm
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry F) (τ, s) :=
    (hF.contDiffAt (x := (τ, s))).isSymmSndFDerivAt (by simp)
  rw [hL, hsymm.eq (1, 0) (0, 1), hR, Filter.EventuallyEq.deriv_eq hg]
private lemma fderiv_coord_gradient (V : Plane → ℝ) (p : Plane) :
    fderiv ℝ (fun q : Plane ↦ q 0) p (gradient V p) = partialX V p ∧
      fderiv ℝ (fun q : Plane ↦ q 1) p (gradient V p) = partialY V p := by
  let e₀ : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have h0 : fderiv ℝ (fun z : Plane ↦ z 0) p = innerSL ℝ e₀ := by
    rw [show (fun z : Plane ↦ z 0) = fun z : Plane ↦ ⟪e₀, z⟫_ℝ from
      funext fun z ↦ by simp [e₀, EuclideanSpace.inner_single_left]]
    exact (innerSL ℝ e₀).fderiv
  have h1 : fderiv ℝ (fun z : Plane ↦ z 1) p = innerSL ℝ e₁ := by
    rw [show (fun z : Plane ↦ z 1) = fun z : Plane ↦ ⟪e₁, z⟫_ℝ from
      funext fun z ↦ by simp [e₁, EuclideanSpace.inner_single_left]]
    exact (innerSL ℝ e₁).fderiv
  rw [h0, h1]
  simp [e₀, e₁, innerSL_apply_apply, partialX_def, partialY_def]
/-- Exact conservation of fluid volume along any $C^2$ surface-flow family:
$\mathrm{fluidVolume}(B, X(\epsilon, \cdot), Y(\epsilon, \cdot)) = B^2$ (Equation
 and §2.1, lines 351--356). -/
theorem fluidVolume_surfaceFlow_eq {B ε : ℝ} (hB : 0 < B) {V : Plane → ℝ} (hV : IsWedgePotential V)
    {r : ℝ → ℝ → Plane} (hr_cd : ContDiff ℝ 2 (Function.uncurry r))
    (hr : IsSurfaceFlowFamily V B ε r) :
    fluidVolume B (fun s ↦ r ε s 0) (fun s ↦ r ε s 1) = B ^ 2 := by
  have hleB : -B ≤ B := by linarith
  let X : ℝ → ℝ → ℝ := fun τ s ↦ r τ s 0; let Y : ℝ → ℝ → ℝ := fun τ s ↦ r τ s 1
  have hvol0 : fluidVolume B (X 0) (Y 0) = B ^ 2 := by
    have hX0 : ∀ s ∈ Icc (-B) B, X 0 s = s := fun s hs ↦ by
      simpa [X] using congrArg (fun p : Plane ↦ p 0) (hr s hs).1
    have hY0 : ∀ s ∈ Icc (-B) B, Y 0 s = B := fun s hs ↦ by
      simpa [Y] using congrArg (fun p : Plane ↦ p 1) (hr s hs).1
    rw [fluidVolume_def, intervalIntegral.integral_of_le hleB, integral_Ioc_eq_integral_Ioo]
    have heq_Ioo : EqOn (fun s ↦ Y 0 s * deriv (X 0) s - X 0 s * deriv (Y 0) s)
        (fun _ ↦ B) (Ioo (-B) B) := fun s hs ↦ by
      have hevX : X 0 =ᶠ[𝓝 s] id :=
        Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun σ hσ ↦ hX0 σ (Ioo_subset_Icc_self hσ)
      have hevY : Y 0 =ᶠ[𝓝 s] fun _ ↦ B :=
        Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun σ hσ ↦ hY0 σ (Ioo_subset_Icc_self hσ)
      dsimp only; rw [hX0 s (Ioo_subset_Icc_self hs), hY0 s (Ioo_subset_Icc_self hs),
        hevX.deriv_eq, deriv_id, hevY.deriv_eq, deriv_const]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo heq_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hleB, intervalIntegral.integral_const, smul_eq_mul]; ring
  rcases eq_or_ne ε 0 with rfl | hε_ne
  · exact hvol0
  have hX_cd : ContDiff ℝ 2 (Function.uncurry X) := (contDiff_coord0 (n := 2)).comp hr_cd
  have hY_cd : ContDiff ℝ 2 (Function.uncurry Y) := (contDiff_coord1 (n := 2)).comp hr_cd
  let Xs : ℝ → ℝ → ℝ := fun τ s ↦ deriv (X τ) s; let Ys : ℝ → ℝ → ℝ := fun τ s ↦ deriv (Y τ) s
  have hXs_eq : ∀ t s, Xs t s = fderiv ℝ (Function.uncurry X) (t, s) (0, 1) := fun t s ↦
    ((hX_cd.differentiable (by norm_num) (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))).deriv
  have hYs_eq : ∀ t s, Ys t s = fderiv ℝ (Function.uncurry Y) (t, s) (0, 1) := fun t s ↦
    ((hY_cd.differentiable (by norm_num) (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))).deriv
  have hXs_cd : ContDiff ℝ 1 (Function.uncurry Xs) := by
    rw [show Function.uncurry Xs = fun q ↦ fderiv ℝ (Function.uncurry X) q (0, 1) from
      funext fun q ↦ hXs_eq q.1 q.2]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
      (hX_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hYs_cd : ContDiff ℝ 1 (Function.uncurry Ys) := by
    rw [show Function.uncurry Ys = fun q ↦ fderiv ℝ (Function.uncurry Y) q (0, 1) from
      funext fun q ↦ hYs_eq q.1 q.2]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
      (hY_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  let I : ℝ → ℝ → ℝ := fun t s ↦ Y t s * Xs t s - X t s * Ys t s
  have hI_cd : ContDiff ℝ 1 (Function.uncurry I) :=
    ((hY_cd.of_le (by norm_num)).mul hXs_cd).sub ((hX_cd.of_le (by norm_num)).mul hYs_cd)
  let It : ℝ → ℝ → ℝ := fun t s ↦ fderiv ℝ (Function.uncurry I) (t, s) (1, 0)
  have hIt_cont : Continuous (Function.uncurry It) :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hI_cd.continuous_fderiv one_ne_zero)
  have hInt_It_zero : ∀ τ ∈ uIcc 0 ε, (∫ s in (-B)..B, It τ s) = 0 := by
    intro τ hτ; have hud := uniqueDiffOn_uIcc hε_ne.symm τ hτ
    have hXt_eq : ∀ s ∈ Icc (-B) B,
        fderiv ℝ (Function.uncurry X) (τ, s) (1, 0) = partialX V (r τ s) := fun s hs ↦ by
      have hd1 := ((hX_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ s))).hasDerivWithinAt (s := uIcc 0 ε)
      have hd2 := ((contDiff_coord0 (n := 1)).differentiable one_ne_zero
        (r τ s)).hasFDerivAt.comp_hasDerivWithinAt τ ((hr s hs).2.1 τ hτ)
      rw [(fderiv_coord_gradient V (r τ s)).1] at hd2
      exact (hd1.derivWithin hud).symm.trans (hd2.derivWithin hud)
    have hYt_eq : ∀ s ∈ Icc (-B) B,
        fderiv ℝ (Function.uncurry Y) (τ, s) (1, 0) = partialY V (r τ s) := fun s hs ↦ by
      have hd1 := ((hY_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ s))).hasDerivWithinAt (s := uIcc 0 ε)
      have hd2 := ((contDiff_coord1 (n := 1)).differentiable one_ne_zero
        (r τ s)).hasFDerivAt.comp_hasDerivWithinAt τ ((hr s hs).2.1 τ hτ)
      rw [(fderiv_coord_gradient V (r τ s)).2] at hd2
      exact (hd1.derivWithin hud).symm.trans (hd2.derivWithin hud)
    let K : ℝ → ℝ → ℝ := fun θ s ↦
      partialY V (θ • r τ s) * Xs τ s - partialX V (θ • r τ s) * Ys τ s
    let G : ℝ → ℝ → ℝ := fun θ s ↦
      X τ s * partialY V (θ • r τ s) - Y τ s * partialX V (θ • r τ s)
    let Gt : ℝ → ℝ → ℝ := fun θ s ↦
      K θ s + θ * (X τ s * (partialXY V (θ • r τ s) * Xs τ s + partialYY V (θ • r τ s) * Ys τ s) -
        Y τ s * (partialXX V (θ • r τ s) * Xs τ s + partialYX V (θ • r τ s) * Ys τ s))
    have hsmul_W : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-B) B, θ • r τ s ∈ wedgeDomain :=
      fun θ hθ s hs ↦ by
        rw [mem_wedgeDomain_iff]
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hθ.1]
        exact mul_le_mul_of_nonneg_left (mem_wedgeDomain_iff _ |>.mp ((hr s hs).2.2 τ hτ)) hθ.1
    have hr_c : Continuous (fun σ ↦ r τ σ) :=
      hr_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hGt_cont : ContinuousOn (Function.uncurry Gt) (Icc (0 : ℝ) 1 ×ˢ Icc (-B) B) := by
      intro q hq; have hcd := hV.contDiffAt (hsmul_W q.1 hq.1 q.2 hq.2)
      let p : ℝ × ℝ → Plane := fun z ↦ z.1 • r τ z.2
      have hp : ContinuousAt p q := (continuous_fst.smul (hr_c.comp continuous_snd)).continuousAt
      have hcx : ContinuousAt (fun z : ℝ × ℝ ↦ r τ z.2 0) q :=
        (contDiff_coord0 (n := 1)).continuous.continuousAt.comp
          (hr_c.comp continuous_snd).continuousAt
      have hcy : ContinuousAt (fun z : ℝ × ℝ ↦ r τ z.2 1) q :=
        (contDiff_coord1 (n := 1)).continuous.continuousAt.comp
          (hr_c.comp continuous_snd).continuousAt
      have hcxs : ContinuousAt (fun z : ℝ × ℝ ↦ Xs τ z.2) q :=
        hXs_cd.continuous.continuousAt.comp
          ((continuous_const (y := τ)).prodMk continuous_snd).continuousAt
      have hcys : ContinuousAt (fun z : ℝ × ℝ ↦ Ys τ z.2) q :=
        hYs_cd.continuous.continuousAt.comp
          ((continuous_const (y := τ)).prodMk continuous_snd).continuousAt
      have hVx := ContinuousAt.comp (g := partialX V) (f := p)
        (contDiffAt_partialX (k := 1) hcd).continuousAt hp
      have hVy := ContinuousAt.comp (g := partialY V) (f := p)
        (contDiffAt_partialY (k := 1) hcd).continuousAt hp
      have hVxx : ContinuousAt (fun z : ℝ × ℝ ↦ partialXX V (p z)) q := by
        simp_rw [funext (partialXX_def V)]
        exact ContinuousAt.comp (g := partialX (partialX V)) (f := p)
          (contDiffAt_partialX (k := 0) (contDiffAt_partialX (k := 1) hcd)).continuousAt hp
      have hVxy : ContinuousAt (fun z : ℝ × ℝ ↦ partialXY V (p z)) q := by
        simp_rw [funext (partialXY_def V)]
        exact ContinuousAt.comp (g := partialX (partialY V)) (f := p)
          (contDiffAt_partialX (k := 0) (contDiffAt_partialY (k := 1) hcd)).continuousAt hp
      have hVyx : ContinuousAt (fun z : ℝ × ℝ ↦ partialYX V (p z)) q := by
        simp_rw [funext (partialYX_def V)]
        exact ContinuousAt.comp (g := partialY (partialX V)) (f := p)
          (contDiffAt_partialY (k := 0) (contDiffAt_partialX (k := 1) hcd)).continuousAt hp
      have hVyy : ContinuousAt (fun z : ℝ × ℝ ↦ partialYY V (p z)) q := by
        simp_rw [funext (partialYY_def V)]
        exact ContinuousAt.comp (g := partialY (partialY V)) (f := p)
          (contDiffAt_partialY (k := 0) (contDiffAt_partialY (k := 1) hcd)).continuousAt hp
      exact (((hVy.mul hcxs).sub (hVx.mul hcys)).add (continuousAt_fst.mul
        ((hcx.mul ((hVxy.mul hcxs).add (hVyy.mul hcys))).sub
          (hcy.mul ((hVxx.mul hcxs).add (hVyx.mul hcys)))))).continuousWithinAt
    have hGt_int_θ : ∀ s ∈ Icc (-B) B, (∫ θ in (0 : ℝ)..1, Gt θ s) = K 1 s := fun s hs ↦ by
      have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ t * K t s) (Gt θ s) θ := fun θ hθ ↦ by
        rw [uIcc_of_le zero_le_one] at hθ
        have hharm := hV.harmonicAt (hsmul_W θ hθ s hs)
        have hpt : ∀ t : ℝ, t • r τ s = point2 (t * X τ s) (t * Y τ s) := fun t ↦ by
          rw [point2_smul, point2_eta]
        have hdY := hasDerivAt_comp_point2 (u := partialY V)
          (hpt θ ▸ (contDiffAt_partialY (k := 1) hharm.1).differentiableAt one_ne_zero)
          (hasDerivAt_mul_const (X τ s)) (hasDerivAt_mul_const (Y τ s))
        have hdX := hasDerivAt_comp_point2 (u := partialX V)
          (hpt θ ▸ (contDiffAt_partialX (k := 1) hharm.1).differentiableAt one_ne_zero)
          (hasDerivAt_mul_const (X τ s)) (hasDerivAt_mul_const (Y τ s))
        simp only [← hpt, ← partialXX_def, ← partialXY_def, ← partialYX_def, ← partialYY_def]
          at hdX hdY
        convert (hasDerivAt_id' θ).mul ((hdY.mul_const (Xs τ s)).sub (hdX.mul_const (Ys τ s)))
          using 1
        dsimp [Gt, K]
        have hyy : partialYY V (θ • r τ s) = -partialXX V (θ • r τ s) :=
          eq_neg_of_add_eq_zero_right (partialXX_add_partialYY_eq_zero_of_harmonicAt hharm)
        rw [partialXY_eq_partialYX hharm.1, hyy]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hGt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun θ hθ ↦ ⟨hθ, hs⟩)).intervalIntegrable_of_Icc zero_le_one)]; simp
    have hR_wall : r τ B ∈ rightWall := by
      have hmem : B ∈ Icc (-B) B := ⟨by linarith, le_rfl⟩
      have h0_eq : r 0 B = point2 B B := (hr B hmem).1
      simpa using wall_ray_invariant_uIcc hV (Or.inl rfl)
        (fun hW y hy ↦ by simpa using hW.wallNeumann.partialX_eq_partialY hy)
        (hr B hmem).2.1 (fun t ht ↦ hV.harmonicAt ((hr B hmem).2.2 t ht))
        (by rw [h0_eq]; simp [hB]) τ hτ
    have hL_wall : r τ (-B) ∈ leftWall := by
      have hmem : -B ∈ Icc (-B) B := ⟨le_rfl, by linarith⟩
      have h0_eq : r 0 (-B) = point2 (-B) B := (hr (-B) hmem).1
      simpa using wall_ray_invariant_uIcc hV (Or.inr rfl)
        (fun hW y hy ↦ by simpa using hW.wallNeumann.partialX_neg_eq_neg_partialY hy)
        (hr (-B) hmem).2.1 (fun t ht ↦ hV.harmonicAt ((hr (-B) hmem).2.2 t ht))
        (by rw [h0_eq]; simp [hB]) τ hτ
    obtain ⟨hRy_pos, hRx_eq⟩ := mem_rightWall_iff _ |>.mp hR_wall
    obtain ⟨hLy_pos, hLx_eq⟩ := mem_leftWall_iff _ |>.mp hL_wall
    have hGt_int_s : ∀ θ ∈ Icc (0 : ℝ) 1, (∫ s in (-B)..B, Gt θ s) = 0 := fun θ hθ ↦ by
      have hd : ∀ s ∈ uIcc (-B) B, HasDerivAt (G θ) (Gt θ s) s := fun s hs ↦ by
        have hs' : s ∈ Icc (-B) B := uIcc_of_le hleB ▸ hs
        have hcd := hV.contDiffAt (hsmul_W θ hθ s hs')
        have hXd : HasDerivAt (X τ) (Xs τ s) s := by
          rw [hXs_eq τ s]
          exact (hX_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_const s τ).prodMk (hasDerivAt_id' s))
        have hYd : HasDerivAt (Y τ) (Ys τ s) s := by
          rw [hYs_eq τ s]
          exact (hY_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_const s τ).prodMk (hasDerivAt_id' s))
        have hpt : ∀ u, θ • r τ u = point2 (θ * X τ u) (θ * Y τ u) := fun u ↦ by
          rw [point2_smul, point2_eta]
        have hVyd := hasDerivAt_comp_point2 (u := partialY V)
          (hpt s ▸ (contDiffAt_partialY (k := 1) hcd).differentiableAt one_ne_zero)
          (hXd.const_mul θ) (hYd.const_mul θ)
        have hVxd := hasDerivAt_comp_point2 (u := partialX V)
          (hpt s ▸ (contDiffAt_partialX (k := 1) hcd).differentiableAt one_ne_zero)
          (hXd.const_mul θ) (hYd.const_mul θ)
        simp only [← hpt, ← partialXX_def, ← partialXY_def, ← partialYX_def, ← partialYY_def]
          at hVxd hVyd
        convert (hXd.mul hVyd).sub (hYd.mul hVxd) using 1; dsimp [Gt, K]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hGt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs ↦ ⟨hθ, hs⟩)).intervalIntegrable_of_Icc hleB)]
      have hpR : θ • r τ B = point2 (θ * r τ B 1) (θ * r τ B 1) := by
        conv_lhs => rw [← point2_eta (r τ B), hRx_eq, ← point2_smul]
      have hpL : θ • r τ (-B) = point2 (-(θ * r τ (-B) 1)) (θ * r τ (-B) 1) := by
        conv_lhs => rw [← point2_eta (r τ (-B)), hLx_eq, ← point2_smul]; simp [mul_neg]
      dsimp [G, X, Y]
      rw [hpR, hpL, hRx_eq, hLx_eq,
        hV.partialX_eq_partialY_nonneg (mul_nonneg hθ.1 hRy_pos.le),
        hV.partialX_neg_eq_neg_partialY_nonneg (mul_nonneg hθ.1 hLy_pos.le)]; ring
    have hK1_zero : (∫ s in (-B)..B, K 1 s) = 0 := by
      have hcongr1 : (∫ s in (-B)..B, K 1 s) = ∫ s in (-B)..B, ∫ θ in (0 : ℝ)..1, Gt θ s :=
        intervalIntegral.integral_congr fun s hs ↦ (hGt_int_θ s (uIcc_of_le hleB ▸ hs)).symm
      have h01 : (0 : ℝ) ≤ 1 := zero_le_one
      have hswap := (intervalIntegral_intervalIntegral_swap (a := (0 : ℝ)) (b := (1 : ℝ))
        (c := -B) (d := B)
        ((hGt_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono (uIoc_of_le h01 ▸ Ioc_subset_Icc_self)
            (uIoc_of_le hleB ▸ Ioc_subset_Icc_self)))).symm
      have hcongr2 : (∫ θ in (0 : ℝ)..1, ∫ s in (-B)..B, Gt θ s) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le h01] at hθ; exact hGt_int_s θ hθ
      rw [hcongr1, hswap, hcongr2, intervalIntegral.integral_zero]
    let Bnd : ℝ → ℝ := fun s ↦ Y τ s * partialX V (r τ s) - X τ s * partialY V (r τ s)
    have hVx_c : ContinuousOn (fun s ↦ partialX V (r τ s)) (Icc (-B) B) := fun s hs ↦
      ((contDiffAt_partialX (k := 1) (hV.contDiffAt ((hr s hs).2.2 τ hτ))).continuousAt.comp
        hr_c.continuousAt).continuousWithinAt
    have hVy_c : ContinuousOn (fun s ↦ partialY V (r τ s)) (Icc (-B) B) := fun s hs ↦
      ((contDiffAt_partialY (k := 1) (hV.contDiffAt ((hr s hs).2.2 τ hτ))).continuousAt.comp
        hr_c.continuousAt).continuousWithinAt
    have hBnd_cont : ContinuousOn Bnd (Icc (-B) B) :=
      (((hY_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        hVx_c).sub ((hX_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        hVy_c))
    have hBnd_deriv : ∀ s ∈ Ioo (-B) B, HasDerivAt Bnd (It τ s - 2 * K 1 s) s := by
      intro s hs; have hs' : s ∈ Icc (-B) B := Ioo_subset_Icc_self hs
      have hXd : HasDerivAt (X τ) (Xs τ s) s := by
        rw [hXs_eq τ s]
        exact (hX_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s τ).prodMk (hasDerivAt_id' s))
      have hYd : HasDerivAt (Y τ) (Ys τ s) s := by
        rw [hYs_eq τ s]
        exact (hY_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s τ).prodMk (hasDerivAt_id' s))
      have hr_diff : DifferentiableAt ℝ (fun σ ↦ r τ σ) s :=
        (hr_cd.differentiable (by norm_num) (τ, s)).comp s
          ((differentiableAt_const τ).prodMk differentiableAt_id)
      have hVxd : DifferentiableAt ℝ (fun σ ↦ partialX V (r τ σ)) s :=
        ((contDiffAt_partialX (k := 1) (hV.contDiffAt ((hr s hs').2.2 τ hτ))).differentiableAt
          one_ne_zero).comp s hr_diff
      have hVyd : DifferentiableAt ℝ (fun σ ↦ partialY V (r τ σ)) s :=
        ((contDiffAt_partialY (k := 1) (hV.contDiffAt ((hr s hs').2.2 τ hτ))).differentiableAt
          one_ne_zero).comp s hr_diff
      have hd_t := (hasDerivAt_id' τ).prodMk (hasDerivAt_const τ s)
      have h1 := ((hY_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt τ
        hd_t).mul ((hXs_cd.differentiable one_ne_zero (τ, s)).hasFDerivAt.comp_hasDerivAt τ hd_t)
      have h2 := ((hX_cd.differentiable (by norm_num) (τ, s)).hasFDerivAt.comp_hasDerivAt τ
        hd_t).mul ((hYs_cd.differentiable one_ne_zero (τ, s)).hasFDerivAt.comp_hasDerivAt τ hd_t)
      have h3 := (hI_cd.differentiable one_ne_zero (τ, s)).hasFDerivAt.comp_hasDerivAt τ hd_t
      have hXst : fderiv ℝ (Function.uncurry Xs) (τ, s) (1, 0) =
          deriv (fun σ ↦ partialX V (r τ σ)) s :=
        partial2_comm hX_cd (Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun σ hσ ↦
          hXt_eq σ (Ioo_subset_Icc_self hσ))
      have hYst : fderiv ℝ (Function.uncurry Ys) (τ, s) (1, 0) =
          deriv (fun σ ↦ partialY V (r τ σ)) s :=
        partial2_comm hY_cd (Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun σ hσ ↦
          hYt_eq σ (Ioo_subset_Icc_self hσ))
      have hIt_val : It τ s =
          partialY V (r τ s) * Xs τ s + Y τ s * deriv (fun σ ↦ partialX V (r τ σ)) s -
            (partialX V (r τ s) * Ys τ s + X τ s * deriv (fun σ ↦ partialY V (r τ σ)) s) := by
        dsimp [It]; rw [h3.unique (h1.sub h2)]; dsimp only [Function.comp_def, Function.uncurry]
        rw [hXt_eq s hs', hYt_eq s hs', hXst, hYst]
      convert (hYd.mul hVxd.hasDerivAt).sub (hXd.mul hVyd.hasDerivAt) using 1
      rw [hIt_val]; dsimp [K]; simp only [one_smul]; ring
    have hK1_int : IntervalIntegrable (fun s ↦ 2 * K 1 s) volume (-B) B := by
      have hKc : ContinuousOn (K 1) (Icc (-B) B) := by
        rw [show K 1 = fun s ↦ partialY V (r τ s) * Xs τ s - partialX V (r τ s) * Ys τ s from
          funext fun s ↦ by dsimp [K]; simp]
        exact (hVy_c.mul (hXs_cd.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn).sub
          (hVx_c.mul (hYs_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      exact (continuousOn_const.mul hKc).intervalIntegrable_of_Icc hleB
    have hIt_int : IntervalIntegrable (It τ) volume (-B) B :=
      (hIt_cont.comp (continuous_const.prodMk
        continuous_id)).continuousOn.intervalIntegrable_of_Icc hleB
    have hftc_bnd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hleB hBnd_cont hBnd_deriv
      (hIt_int.sub hK1_int)
    rw [intervalIntegral.integral_sub hIt_int hK1_int, intervalIntegral.integral_const_mul,
      hK1_zero, mul_zero, sub_zero] at hftc_bnd
    have hpR : r τ B = point2 (r τ B 1) (r τ B 1) := by
      conv_lhs => rw [← point2_eta (r τ B), hRx_eq]
    have hpL : r τ (-B) = point2 (-(r τ (-B) 1)) (r τ (-B) 1) := by
      conv_lhs => rw [← point2_eta (r τ (-B)), hLx_eq]
    rw [hftc_bnd]; dsimp [Bnd, X, Y]
    rw [hRx_eq, hLx_eq, hpR, hpL, hV.wallNeumann.partialX_eq_partialY hRy_pos,
      hV.wallNeumann.partialX_neg_eq_neg_partialY hLy_pos]; ring
  have hIdiff : (∫ s in (-B)..B, I ε s) - (∫ s in (-B)..B, I 0 s) = 0 := by
    have hI_int : ∀ τ : ℝ, IntervalIntegrable (I τ) volume (-B) B := fun τ ↦
      (hI_cd.continuous.comp ((continuous_const (y := τ)).prodMk
        continuous_id)).continuousOn.intervalIntegrable_of_Icc (μ := volume) hleB
    have hsub := (intervalIntegral.integral_sub (hI_int ε) (hI_int 0)).symm
    have hftc_t : ∀ s ∈ uIcc (-B) B, I ε s - I 0 s = ∫ τ in (0 : ℝ)..ε, It τ s := fun s _ ↦ by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) ε, HasDerivAt (fun t ↦ I t s) (It τ s) τ := fun τ _ ↦ by
        have hfd : HasFDerivAt (Function.uncurry I) (fderiv ℝ (Function.uncurry I) (τ, s)) (τ, s) :=
          (hI_cd.differentiable one_ne_zero (τ, s)).hasFDerivAt
        exact hfd.comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ s))
      have hint : IntervalIntegrable (fun τ ↦ It τ s) volume 0 ε :=
        (hIt_cont.comp (continuous_id.prodMk (continuous_const (y := s)))).intervalIntegrable 0 ε
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
    have hswap := intervalIntegral_intervalIntegral_swap (F := fun s τ ↦ It τ s)
      (a := -B) (b := B) (c := 0) (d := ε)
      (((hIt_cont.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    rw [hsub, intervalIntegral.integral_congr hftc_t, hswap,
      intervalIntegral.integral_congr fun τ hτ ↦ hInt_It_zero τ hτ, intervalIntegral.integral_zero]
  rw [fluidVolume_def]
  rw [fluidVolume_def] at hvol0
  linarith [hvol0, hIdiff]

end Papers.arxiv_2205_01585
