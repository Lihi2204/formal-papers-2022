/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.SetLasalle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Singularly Perturbed Second-Order Averaging Definitions (`arXiv:2203.16808v1`)

Core mathematical definitions and regularity/API foundations for Section II and Appendix A of
Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired
3D Source Seeking* (`arXiv:2203.16808v1`, `2022-03-31`,
`3d_source_seeking.tex`):

1. **Time-varying spatial regularity (`Papers.arxiv_2203_16808.ContDiffParam`,
`Papers.arxiv_2203_16808.ContDiffSpatial`)**: $C^{k,0}$
   regularity in state and time (continuous spatial derivatives up to order `k` jointly in state
   and time), closure under linear operations, evaluation, `fderiv`, composition, and uniform
   compact bounds/Lipschitz estimates in the periodic case.
2. **Original singularly perturbed system and regularity
(`Papers.arxiv_2203_16808.singPertTotalX`,
   `Papers.arxiv_2203_16808.singPertTotalY`, `Papers.arxiv_2203_16808.IsSingPertSolIn`,
   `Papers.arxiv_2203_16808.IsSingPertSolOn`, `Papers.arxiv_2203_16808.IsRegularSingPert`)**:
   the interconnected two-timescale oscillatory system and standing regularity assumptions
   (spatial $C^{3-i, 0}$ regularity, codomain $\mathbb{R}^m$ for $g_i$, $T$-periodicity, zero mean
   of $f_1$, $C^3$ quasi-steady manifold $\varphi_0$, Hurwitz operator $A$, and fixed-$\omega$
   local Lipschitz / uniform-in-$(t, \omega)$ compact boundedness of $f_3, g_3$).
3. **Reduced-order and averaged vector fields (`Papers.arxiv_2203_16808.reducedC`,
`Papers.arxiv_2203_16808.reducedB1`,
   `Papers.arxiv_2203_16808.periodicBVPMatrix`, `Papers.arxiv_2203_16808.periodicBVPSol`,
   `Papers.arxiv_2203_16808.reducedPhi1`, `Papers.arxiv_2203_16808.reducedTildeF1`,
   `Papers.arxiv_2203_16808.reducedTildeF2`, `Papers.arxiv_2203_16808.reducedAvgField`,
   `Papers.arxiv_2203_16808.IsReducedSolIn`, `Papers.arxiv_2203_16808.IsReducedSolOn`)**.
4. **Singular semi-global practical uniform asymptotic stability
(`Papers.arxiv_2203_16808.IsSingularlySPUASOn`,
   `Papers.arxiv_2203_16808.IsSingularlySPUAS`)**: practical uniform stability, attractivity on
   `[t₀ + T_f, ∞)` and
   `[t₀ + T_f / ω, ∞)`, and global boundedness on `[t₀, ∞)`.

## Main declarations

* `Papers.arxiv_2203_16808.ContDiffParam`, `Papers.arxiv_2203_16808.ContDiffSpatial`,
  `Papers.arxiv_2203_16808.IsRegularSingPert`.
* `Papers.arxiv_2203_16808.singPertFastVectorField`,
  `Papers.arxiv_2203_16808.singPertBoundaryVectorField`,
  `Papers.arxiv_2203_16808.singPertTotalX`,
  `Papers.arxiv_2203_16808.singPertTotalY`, `Papers.arxiv_2203_16808.IsSingPertSolIn`,
  `Papers.arxiv_2203_16808.IsSingPertSolOn`.
* `Papers.arxiv_2203_16808.reducedC`, `Papers.arxiv_2203_16808.reducedB1`,
  `Papers.arxiv_2203_16808.reducedB2`, `Papers.arxiv_2203_16808.periodicBVPMatrix`,
  `Papers.arxiv_2203_16808.periodicBVPSol`,
  `Papers.arxiv_2203_16808.reducedPhi1`, `Papers.arxiv_2203_16808.reducedPhi2`,
  `Papers.arxiv_2203_16808.reducedTildeF1`, `Papers.arxiv_2203_16808.reducedTildeF2`,
  `Papers.arxiv_2203_16808.reducedAvgField`, `Papers.arxiv_2203_16808.IsReducedSolIn`,
  `Papers.arxiv_2203_16808.IsReducedSolOn`.
* `Papers.arxiv_2203_16808.IsSingularlySPUASOn`, `Papers.arxiv_2203_16808.IsSingularlySPUAS`.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`):
  - : `Papers.arxiv_2203_16808.singPertFastVectorField`,
    `Papers.arxiv_2203_16808.singPertBoundaryVectorField`,
    `Papers.arxiv_2203_16808.singPertTotalX`, `Papers.arxiv_2203_16808.singPertTotalY`,
    `Papers.arxiv_2203_16808.IsSingPertSolIn`, `Papers.arxiv_2203_16808.IsSingPertSolOn`.
  - `\thlabel{asmp:A}`:
    `Papers.arxiv_2203_16808.ContDiffParam`,
    `Papers.arxiv_2203_16808.ContDiffSpatial`, `Papers.arxiv_2203_16808.IsRegularSingPert`.
  - , ,
    , , ,
    : `Papers.arxiv_2203_16808.reducedC`,
    `Papers.arxiv_2203_16808.reducedB1`, `Papers.arxiv_2203_16808.reducedB2`,
    `Papers.arxiv_2203_16808.periodicBVPMatrix`,
    `Papers.arxiv_2203_16808.periodicBVPSol`, `Papers.arxiv_2203_16808.reducedPhi1`,
    `Papers.arxiv_2203_16808.reducedPhi2`, `Papers.arxiv_2203_16808.reducedTildeF1`,
    `Papers.arxiv_2203_16808.reducedTildeF2`, `Papers.arxiv_2203_16808.reducedAvgField`,
    `Papers.arxiv_2203_16808.IsReducedSolIn`, `Papers.arxiv_2203_16808.IsReducedSolOn`.
  - `\thlabel{defn:A}`: `Papers.arxiv_2203_16808.IsSingularlySPUASOn`,
    `Papers.arxiv_2203_16808.IsSingularlySPUAS`.

## Formalization Notes

1. In `\thlabel{asmp:A}`, items 1–2 state slicewise $\mathcal{C}^{3-i}$ regularity plus joint
   $\mathcal{C}^0$ continuity (with $\mathbb{R}^n$ written for $\mathbb{R}^m$ as codomain of $g_i$
   in item 2), and item 4 omits uniform boundedness of $(f_3, g_3)$ on compact $(x, y)$-sets for
   $t \in \mathbb{R}$ and large $\omega \ge \omega_0 > 0$ (which is explicitly used at line 422);
   `Papers.arxiv_2203_16808.IsRegularSingPert` incorporates joint spatial-derivative continuity
   (`Papers.arxiv_2203_16808.ContDiffSpatial`)
   and uniform compact remainder bounds.
2. In `\thlabel{defn:A}`, forward stability, attractivity, and boundedness are written on
   $[0, \infty)$, $[T_f, \infty)$, and $[T_f / \omega, \infty)$ rather than $[t_0, \infty)$,
   $[t_0 + T_f, \infty)$, and $[t_0 + T_f / \omega, \infty)$ for trajectories initialized at $t_0$;
   `Papers.arxiv_2203_16808.IsSingularlySPUASOn` and `Papers.arxiv_2203_16808.IsSingularlySPUAS`
   use the forward-time intervals from $t_0$.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2203_16808

open ODE

/-! ### 1. Time-Varying Spatial Regularity (`C^{k,0}`) -/

section Regularity

open scoped ContDiff

universe u

variable {E F G H₁ E' : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A time-varying map `b : E → ℝ → G` has **`C^{k,0}` parametric regularity** if each fixed-`τ`
slice `x ↦ b x τ` is `ContDiff ℝ k` and every spatial iterated Fréchet derivative of order `j ≤ k`
is jointly continuous on `E × ℝ`. -/
def ContDiffParam (k : ℕ) (b : E → ℝ → G) : Prop :=
  (∀ τ : ℝ, ContDiff ℝ k (fun x : E ↦ b x τ)) ∧
    (∀ j : ℕ, j ≤ k →
      Continuous (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x : E ↦ b x q.2) q.1))

/-- Definitional unfolding of `Papers.arxiv_2203_16808.ContDiffParam`. -/
theorem contDiffParam_def (k : ℕ) (b : E → ℝ → G) :
    ContDiffParam k b =
      ((∀ τ : ℝ, ContDiff ℝ k (fun x : E ↦ b x τ)) ∧
        (∀ j : ℕ, j ≤ k →
          Continuous (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x : E ↦ b x q.2) q.1))) := rfl

/-- Characterization of `Papers.arxiv_2203_16808.ContDiffParam`. -/
@[simp, grind =]
theorem contDiffParam_iff {k : ℕ} {b : E → ℝ → G} :
    ContDiffParam k b ↔
      (∀ τ : ℝ, ContDiff ℝ k (fun x : E ↦ b x τ)) ∧
        (∀ j : ℕ, j ≤ k →
          Continuous (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x : E ↦ b x q.2) q.1)) := Iff.rfl

/-- Slice `C^k` regularity from `Papers.arxiv_2203_16808.ContDiffParam`. -/
theorem ContDiffParam.contDiff {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k b) (τ : ℝ) :
    ContDiff ℝ k (fun x : E ↦ b x τ) := hb.1 τ

/-- Joint continuity of `j`-th spatial derivatives (`j ≤ k`) from
`Papers.arxiv_2203_16808.ContDiffParam`. -/
theorem ContDiffParam.continuous_iteratedFDeriv {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k b)
    {j : ℕ} (hj : j ≤ k) :
    Continuous (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x : E ↦ b x q.2) q.1) := hb.2 j hj

/-- Joint continuity of `b` on `E × ℝ` from `Papers.arxiv_2203_16808.ContDiffParam`. -/
theorem ContDiffParam.continuous {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k b) :
    Continuous (fun q : E × ℝ ↦ b q.1 q.2) := by
  have h0 := hb.continuous_iteratedFDeriv (Nat.zero_le k)
  have hfun : (fun q : E × ℝ ↦ b q.1 q.2) =
      (continuousMultilinearCurryFin0 ℝ E G) ∘
        (fun q : E × ℝ ↦ iteratedFDeriv ℝ 0 (fun x : E ↦ b x q.2) q.1) := by
    ext q; simp [continuousMultilinearCurryFin0_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin0 ℝ E G).continuous.comp h0

/-- Joint continuity of the spatial Fréchet derivative `fderiv` when `1 ≤ k`. -/
theorem ContDiffParam.continuous_fderiv {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k b)
    (hk : 1 ≤ k) : Continuous (fun q : E × ℝ ↦ fderiv ℝ (fun x : E ↦ b x q.2) q.1) := by
  have h1 := hb.continuous_iteratedFDeriv hk
  have hfun : (fun q : E × ℝ ↦ fderiv ℝ (fun x : E ↦ b x q.2) q.1) =
      (continuousMultilinearCurryFin1 ℝ E G) ∘
        (fun q : E × ℝ ↦ iteratedFDeriv ℝ 1 (fun x : E ↦ b x q.2) q.1) := by
    ext q v; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]
  exact (continuousMultilinearCurryFin1 ℝ E G).continuous.comp h1

/-- Monotonicity of `Papers.arxiv_2203_16808.ContDiffParam` in the regularity order `k`. -/
theorem ContDiffParam.of_le {k₁ k₂ : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k₂ b)
    (hle : k₁ ≤ k₂) : ContDiffParam k₁ b :=
  ⟨fun τ ↦ (hb.contDiff τ).of_le (by exact_mod_cast hle),
    fun j hj ↦ hb.continuous_iteratedFDeriv (hj.trans hle)⟩

/-- Taking spatial `fderiv` drops parametric regularity order by `1`. -/
theorem ContDiffParam.fderiv_right {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam (k + 1) b) :
    ContDiffParam k (fun x τ ↦ fderiv ℝ (fun y ↦ b y τ) x) := by
  refine ⟨fun τ ↦ (hb.contDiff τ).fderiv_right (by exact_mod_cast le_rfl), fun j hj ↦ ?_⟩
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) G →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) (E →L[ℝ] G) :=
    (continuousMultilinearCurryRightEquiv' ℝ j E G).toContinuousLinearEquiv.toContinuousLinearMap
  have hfun :
      (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ fderiv ℝ (fun y ↦ b y q.2) x) q.1) =
        L ∘ (fun q : E × ℝ ↦ iteratedFDeriv ℝ (j + 1) (fun x ↦ b x q.2) q.1) := by
    ext q v x
    simp [L, iteratedFDeriv_succ_eq_comp_right]
  rw [hfun]
  exact L.continuous.comp (hb.continuous_iteratedFDeriv (Nat.succ_le_succ hj))

/-- Time-independent `ContDiff ℝ k` maps belong to `Papers.arxiv_2203_16808.ContDiffParam k`. -/
theorem contDiffParam_const_time {k : ℕ} {φ : E → G} (hφ : ContDiff ℝ k φ) :
    ContDiffParam k (fun x _ ↦ φ x) :=
  ⟨fun _ ↦ hφ, fun j hj ↦
    (hφ.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp continuous_fst⟩

/-- Constant-in-state continuous-in-time maps belong to `Papers.arxiv_2203_16808.ContDiffParam k`.
-/
theorem contDiffParam_const_space {k : ℕ} {v : ℝ → G} (hv : Continuous v) :
    ContDiffParam k (fun _ : E ↦ v) := by
  refine ⟨fun _ ↦ contDiff_const, fun j _ ↦ ?_⟩
  rcases j with _ | j
  · have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ 0 (fun _ : E ↦ v q.2) q.1) =
        (continuousMultilinearCurryFin0 ℝ E G).symm ∘ (v ∘ Prod.snd) := by
      ext q; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp (hv.comp continuous_snd)
  · have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ (j + 1) (fun _ : E ↦ v q.2) q.1) =
        fun _ ↦ 0 := by
      ext q m
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) (v q.2), Pi.zero_apply]
    rw [hfun]; exact continuous_const

/-- Right-translation in time preserves `Papers.arxiv_2203_16808.ContDiffParam`. -/
theorem ContDiffParam.add_time {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k b) (θ : ℝ) :
    ContDiffParam k (fun x τ ↦ b x (τ + θ)) :=
  ⟨fun τ ↦ hb.contDiff (τ + θ), fun _ hj ↦
    (hb.continuous_iteratedFDeriv hj).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))⟩

/-- Sum of two `Papers.arxiv_2203_16808.ContDiffParam k` families. -/
theorem ContDiffParam.add {k : ℕ} {b₁ b₂ : E → ℝ → G} (h₁ : ContDiffParam k b₁)
    (h₂ : ContDiffParam k b₂) : ContDiffParam k (fun x τ ↦ b₁ x τ + b₂ x τ) := by
  refine ⟨fun τ ↦ (h₁.contDiff τ).add (h₂.contDiff τ), fun j hj ↦ ?_⟩
  have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ b₁ x q.2 + b₂ x q.2) q.1) =
      fun q : E × ℝ ↦
        iteratedFDeriv ℝ j (fun x ↦ b₁ x q.2) q.1 +
          iteratedFDeriv ℝ j (fun x ↦ b₂ x q.2) q.1 := by
    ext q v
    have hd := congrFun (iteratedFDeriv_add
      ((h₁.contDiff q.2).of_le (by exact_mod_cast hj))
      ((h₂.contDiff q.2).of_le (by exact_mod_cast hj))) q.1
    change (iteratedFDeriv ℝ j ((fun x ↦ b₁ x q.2) + fun x ↦ b₂ x q.2) q.1) v = _
    simpa [Pi.add_apply] using congrArg (fun M ↦ M v) hd
  rw [hfun]
  exact (h₁.continuous_iteratedFDeriv hj).add (h₂.continuous_iteratedFDeriv hj)

/-- Negation of a `Papers.arxiv_2203_16808.ContDiffParam k` family. -/
theorem ContDiffParam.neg {k : ℕ} {b : E → ℝ → G} (h : ContDiffParam k b) :
    ContDiffParam k (fun x τ ↦ -b x τ) := by
  refine ⟨fun τ ↦ (h.contDiff τ).neg, fun j hj ↦ ?_⟩
  have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ -b x q.2) q.1) =
      fun q : E × ℝ ↦ -iteratedFDeriv ℝ j (fun x ↦ b x q.2) q.1 := by
    ext q v
    have hd := congrFun (iteratedFDeriv_neg (𝕜 := ℝ) (i := j) (f := fun x ↦ b x q.2)) q.1
    change (iteratedFDeriv ℝ j (-(fun x ↦ b x q.2)) q.1) v = _
    simpa [Pi.neg_apply] using congrArg (fun M ↦ M v) hd
  rw [hfun]
  exact (h.continuous_iteratedFDeriv hj).neg

/-- Difference of two `Papers.arxiv_2203_16808.ContDiffParam k` families. -/
theorem ContDiffParam.sub {k : ℕ} {b₁ b₂ : E → ℝ → G} (h₁ : ContDiffParam k b₁)
    (h₂ : ContDiffParam k b₂) : ContDiffParam k (fun x τ ↦ b₁ x τ - b₂ x τ) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant continuous linear map post-composition preserves
`Papers.arxiv_2203_16808.ContDiffParam`. -/
theorem ContDiffParam.comp_clm {k : ℕ} (L : G →L[ℝ] H₁) {b : E → ℝ → G}
    (hb : ContDiffParam k b) : ContDiffParam k (fun x τ ↦ L (b x τ)) := by
  refine ⟨fun τ ↦ L.contDiff.comp (hb.contDiff τ), fun j hj ↦ ?_⟩
  have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ L (b x q.2)) q.1) =
      fun q : E × ℝ ↦
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fun x ↦ b x q.2) q.1) := by
    ext q v
    change (iteratedFDeriv ℝ j (L ∘ fun x ↦ b x q.2) q.1) v = _
    rw [L.iteratedFDeriv_comp_left ((hb.contDiff q.2).contDiffAt) (by exact_mod_cast hj)]
  rw [hfun]
  have hlin : Continuous (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) G ↦
      L.compContinuousMultilinearMap M) :=
    ContinuousLinearMap.compContinuousMultilinearMapL (𝕜 := ℝ)
      (fun _ : Fin j ↦ E) G H₁ L |>.continuous
  exact hlin.comp (hb.continuous_iteratedFDeriv hj)

/-- Pairing two `Papers.arxiv_2203_16808.ContDiffParam k` families into `G × H₁` preserves
`ContDiffParam k`. -/
theorem ContDiffParam.prodMk {k : ℕ} {b₁ : E → ℝ → G} {b₂ : E → ℝ → H₁}
    (h₁ : ContDiffParam k b₁) (h₂ : ContDiffParam k b₂) :
    ContDiffParam k (fun x τ ↦ (b₁ x τ, b₂ x τ)) := by
  refine ⟨fun τ ↦ (h₁.contDiff τ).prodMk (h₂.contDiff τ), fun j hj ↦ ?_⟩
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j ↦ E) G H₁
  have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ (b₁ x q.2, b₂ x q.2)) q.1) =
      L ∘ (fun q : E × ℝ ↦
        (iteratedFDeriv ℝ j (fun x ↦ b₁ x q.2) q.1,
          iteratedFDeriv ℝ j (fun x ↦ b₂ x q.2) q.1)) := by
    funext q
    exact iteratedFDeriv_prodMk
      (((h₁.contDiff q.2).of_le (by exact_mod_cast hj)).contDiffAt (x := q.1))
      (((h₂.contDiff q.2).of_le (by exact_mod_cast hj)).contDiffAt (x := q.1))
      le_rfl
  rw [hfun]
  exact L.continuous.comp
    ((h₁.continuous_iteratedFDeriv hj).prodMk (h₂.continuous_iteratedFDeriv hj))

/-- Post-composition by a `C^k` map `Φ : G → H₁` preserves `Papers.arxiv_2203_16808.ContDiffParam
k`. -/
theorem ContDiffParam.comp_contDiff_left {k : ℕ} :
    ∀ {G H₁ : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] {Φ : G → H₁} {b : E → ℝ → G},
      ContDiff ℝ k Φ → ContDiffParam k b → ContDiffParam k (fun x τ ↦ Φ (b x τ)) := by
  induction k with
  | zero =>
    intro G H₁ _ _ _ _ Φ b hΦ hb
    refine ⟨fun τ ↦ hΦ.comp (hb.contDiff τ), fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ 0 (fun x ↦ Φ (b x q.2)) q.1) =
        (continuousMultilinearCurryFin0 ℝ E H₁).symm ∘
          (fun q : E × ℝ ↦ Φ (b q.1 q.2)) := by
      ext q; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E H₁).symm.continuous.comp
      (hΦ.continuous.comp hb.continuous)
  | succ k ih =>
    intro G H₁ _ _ _ _ Φ b hΦ hb
    refine ⟨fun τ ↦ hΦ.comp (hb.contDiff τ), fun j hj ↦ ?_⟩
    rcases j with _ | j
    · have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ 0 (fun x ↦ Φ (b x q.2)) q.1) =
          (continuousMultilinearCurryFin0 ℝ E H₁).symm ∘
            (fun q : E × ℝ ↦ Φ (b q.1 q.2)) := by
        ext q; simp
      rw [hfun]
      exact (continuousMultilinearCurryFin0 ℝ E H₁).symm.continuous.comp
        (hΦ.continuous.comp hb.continuous)
    · have hj_le : j ≤ k := Nat.succ_le_succ_iff.mp hj
      let H : E → ℝ → G × (E →L[ℝ] G) := fun x τ ↦ (b x τ, fderiv ℝ (fun y ↦ b y τ) x)
      let Ψ : G × (E →L[ℝ] G) → (E →L[ℝ] H₁) := fun p ↦ (fderiv ℝ Φ p.1).comp p.2
      have hH : ContDiffParam k H :=
        (hb.of_le (Nat.le_succ k)).prodMk hb.fderiv_right
      have hΨ : ContDiff ℝ k Ψ := by
        have hΦ' : ContDiff ℝ k (fderiv ℝ Φ) := hΦ.fderiv_right (by exact_mod_cast le_rfl)
        exact (hΦ'.comp contDiff_fst).clm_comp contDiff_snd
      have hrec := ih hΨ hH
      let L := (continuousMultilinearCurryRightEquiv' ℝ j E H₁).symm
      have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ (j + 1) (fun x ↦ Φ (b x q.2)) q.1) =
          L ∘ (fun q : E × ℝ ↦ iteratedFDeriv ℝ j (fun x ↦ Ψ (H x q.2)) q.1) := by
        ext q v
        have hchain : (fun x ↦ fderiv ℝ (fun y ↦ Φ (b y q.2)) x) = fun x ↦ Ψ (H x q.2) := by
          ext x w
          have hcomp := ((hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
            (((hb.contDiff q.2).differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
          change (fderiv ℝ (Φ ∘ fun y ↦ b y q.2) x) w = _
          rw [hcomp]
        rw [iteratedFDeriv_succ_eq_comp_right, hchain]
        simp [L]
      rw [hfun]
      exact L.continuous.comp (hrec.continuous_iteratedFDeriv hj_le)

/-- Pre-composition in the spatial variable by a `C^k` map `g : E' → E` preserves
`Papers.arxiv_2203_16808.ContDiffParam k`. -/
theorem ContDiffParam.comp_contDiff_right {k : ℕ} :
    ∀ {E E' G : Type u}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {b : E → ℝ → G} {g : E' → E},
      ContDiffParam k b → ContDiff ℝ k g → ContDiffParam k (fun x' τ ↦ b (g x') τ) := by
  induction k with
  | zero =>
    intro E E' G _ _ _ _ _ _ b g hb hg
    refine ⟨fun τ ↦ (hb.contDiff τ).comp hg, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    have hfun : (fun q : E' × ℝ ↦ iteratedFDeriv ℝ 0 (fun x' ↦ b (g x') q.2) q.1) =
        (continuousMultilinearCurryFin0 ℝ E' G).symm ∘
          (fun q : E' × ℝ ↦ b (g q.1) q.2) := by
      ext q; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E' G).symm.continuous.comp
      (hb.continuous.comp ((hg.continuous.comp continuous_fst).prodMk continuous_snd))
  | succ k ih =>
    intro E E' G _ _ _ _ _ _ b g hb hg
    refine ⟨fun τ ↦ (hb.contDiff τ).comp hg, fun j hj ↦ ?_⟩
    rcases j with _ | j
    · have hfun : (fun q : E' × ℝ ↦ iteratedFDeriv ℝ 0 (fun x' ↦ b (g x') q.2) q.1) =
          (continuousMultilinearCurryFin0 ℝ E' G).symm ∘
            (fun q : E' × ℝ ↦ b (g q.1) q.2) := by
        ext q; simp
      rw [hfun]
      exact (continuousMultilinearCurryFin0 ℝ E' G).symm.continuous.comp
        (hb.continuous.comp ((hg.continuous.comp continuous_fst).prodMk continuous_snd))
    · have hj_le : j ≤ k := Nat.succ_le_succ_iff.mp hj
      let db : E' → ℝ → (E →L[ℝ] G) :=
        fun x' τ ↦ fderiv ℝ (fun y ↦ b y τ) (g x')
      have hdb : ContDiffParam k db :=
        ih hb.fderiv_right (hg.of_le (by exact_mod_cast Nat.le_succ k))
      let dg : E' → ℝ → (E' →L[ℝ] E) := fun x' _ ↦ fderiv ℝ g x'
      have hdg : ContDiffParam k dg :=
        contDiffParam_const_time (hg.fderiv_right (by exact_mod_cast le_rfl))
      let pair : E' → ℝ → ((E →L[ℝ] G) × (E' →L[ℝ] E)) := fun x' τ ↦ (db x' τ, dg x' τ)
      have hpair : ContDiffParam k pair := hdb.prodMk hdg
      let compOp : ((E →L[ℝ] G) × (E' →L[ℝ] E)) → (E' →L[ℝ] G) := fun p ↦ p.1.comp p.2
      have hcompOp : ContDiff ℝ k compOp := contDiff_fst.clm_comp contDiff_snd
      have hrec : ContDiffParam k (fun x' τ ↦ compOp (pair x' τ)) :=
        hpair.comp_contDiff_left hcompOp
      let L := (continuousMultilinearCurryRightEquiv' ℝ j E' G).symm
      have hfun : (fun q : E' × ℝ ↦ iteratedFDeriv ℝ (j + 1) (fun x' ↦ b (g x') q.2) q.1) =
          L ∘ (fun q : E' × ℝ ↦ iteratedFDeriv ℝ j (fun x' ↦ compOp (pair x' q.2)) q.1) := by
        ext q v
        have hchain : (fun x' ↦ fderiv ℝ (fun y ↦ b (g y) q.2) x') =
            fun x' ↦ compOp (pair x' q.2) := by
          ext x' w
          have h1 := (((hb.contDiff q.2).differentiable (by simp)).differentiableAt.hasFDerivAt.comp
            x' ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
          change (fderiv ℝ ((fun y ↦ b y q.2) ∘ g) x') w = _
          rw [h1]
        rw [iteratedFDeriv_succ_eq_comp_right, hchain]
        simp [L]
      rw [hfun]
      exact L.continuous.comp (hrec.continuous_iteratedFDeriv hj_le)

/-- Continuous linear map application preserves `Papers.arxiv_2203_16808.ContDiffParam k`. -/
theorem ContDiffParam.clm_apply {k : ℕ} {A : E → ℝ → (G →L[ℝ] H₁)} {v : E → ℝ → G}
    (hA : ContDiffParam k A) (hv : ContDiffParam k v) :
    ContDiffParam k (fun x τ ↦ A x τ (v x τ)) :=
  (hA.prodMk hv).comp_contDiff_left (isBoundedBilinearMap_apply.contDiff.of_le le_top)

/-- Continuous linear map composition preserves `Papers.arxiv_2203_16808.ContDiffParam k`. -/
theorem ContDiffParam.clm_comp {k : ℕ} {A : E → ℝ → (G →L[ℝ] H₁)} {B : E → ℝ → (E' →L[ℝ] G)}
    (hA : ContDiffParam k A) (hB : ContDiffParam k B) :
    ContDiffParam k (fun x τ ↦ (A x τ).comp (B x τ)) :=
  (hA.prodMk hB).comp_contDiff_left (contDiff_fst.clm_comp contDiff_snd)

/-- Scalar-vector multiplication preserves `Papers.arxiv_2203_16808.ContDiffParam k` on
`Type`-level spaces. -/
theorem ContDiffParam.smul {E₀ G₀ : Type}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
    {k : ℕ} {a : E₀ → ℝ → ℝ} {v : E₀ → ℝ → G₀}
    (ha : ContDiffParam k a) (hv : ContDiffParam k v) :
    ContDiffParam k (fun x τ ↦ a x τ • v x τ) :=
  (ha.prodMk hv).comp_contDiff_left (isBoundedBilinearMap_smul.contDiff.of_le le_top)

/-- Periodic `Papers.arxiv_2203_16808.ContDiffParam k` maps and their spatial derivatives are
uniformly bounded on
`K × ℝ` for every compact subset `K ⊆ E`. -/
theorem ContDiffParam.periodic_exists_bound {k : ℕ} {b : E → ℝ → G} {T : ℝ}
    (hb : ContDiffParam k b) (hT : 0 < T) (hper : ∀ x τ, b x (τ + T) = b x τ)
    {K : Set E} (hK : IsCompact K) {j : ℕ} (hj : j ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ τ : ℝ, ‖iteratedFDeriv ℝ j (fun y ↦ b y τ) x‖ ≤ B := by
  have hcomp : IsCompact (K ×ˢ Icc (0 : ℝ) T) := hK.prod isCompact_Icc
  rcases (K ×ˢ Icc (0 : ℝ) T).eq_empty_or_nonempty with h_empty | _
  · refine ⟨0, le_rfl, fun x hx _ ↦ ?_⟩
    have hmem : (x, (0 : ℝ)) ∈ K ×ˢ Icc (0 : ℝ) T := ⟨hx, left_mem_Icc.mpr hT.le⟩
    rw [h_empty] at hmem
    exact False.elim hmem
  · obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
        (hb.continuous_iteratedFDeriv hj).continuousOn
    refine ⟨max B 0, le_max_right B 0, fun x hx τ ↦ ?_⟩
    have hper_deriv : ∀ y s, iteratedFDeriv ℝ j (fun z ↦ b z (s + T)) y =
        iteratedFDeriv ℝ j (fun z ↦ b z s) y := fun y s ↦ by
      have hfun : (fun z ↦ b z (s + T)) = fun z ↦ b z s := funext fun z ↦ hper z s
      rw [hfun]
    have hper_int : ∀ (m : ℤ) (y : E) (s : ℝ),
        iteratedFDeriv ℝ j (fun z ↦ b z (s + (m : ℝ) * T)) y =
          iteratedFDeriv ℝ j (fun z ↦ b z s) y := fun m y s ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have hstep : s + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (s + ((n : ℤ) : ℝ) * T) + T := by
          push_cast; ring
        have h1 := hper_deriv y (s + ((n : ℤ) : ℝ) * T)
        rw [← hstep] at h1
        simpa using h1.trans ih
      | pred n ih =>
        have hstep : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = s + ((-(n : ℤ) : ℤ) : ℝ) * T := by
          push_cast; ring
        have h1 := hper_deriv y (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
        rw [hstep] at h1
        simpa using h1.symm.trans ih
    let m : ℤ := ⌊τ / T⌋
    let τ₀ : ℝ := τ - (m : ℝ) * T
    have hτ₀_mem : τ₀ ∈ Icc 0 T := by
      have hm_le : (m : ℝ) ≤ τ / T := Int.floor_le (τ / T)
      have hlt_m : τ / T < (m : ℝ) + 1 := Int.lt_floor_add_one (τ / T)
      have h0 : 0 ≤ τ - (m : ℝ) * T := by
        have := mul_le_mul_of_nonneg_right hm_le hT.le
        rw [div_mul_cancel₀ _ hT.ne'] at this
        linarith
      have hT_le : τ - (m : ℝ) * T ≤ T := by
        have := mul_lt_mul_of_pos_right hlt_m hT
        rw [div_mul_cancel₀ _ hT.ne'] at this
        linarith
      exact ⟨h0, hT_le⟩
    have heq : iteratedFDeriv ℝ j (fun z ↦ b z τ) x =
        iteratedFDeriv ℝ j (fun z ↦ b z τ₀) x := by
      rw [← hper_int m x τ₀]
      congr 2; ext z; congr 1; simp [τ₀]
    rw [heq]
    exact (hB (x, τ₀) ⟨hx, hτ₀_mem⟩).trans (le_max_left B 0)

/-- A periodic `Papers.arxiv_2203_16808.ContDiffParam 0` map is uniformly bounded on `K × ℝ` for
compact `K`. -/
theorem ContDiffParam.periodic_exists_norm_le {k : ℕ} {b : E → ℝ → G} {T : ℝ}
    (hb : ContDiffParam k b) (hT : 0 < T) (hper : ∀ x τ, b x (τ + T) = b x τ)
    {K : Set E} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ τ : ℝ, ‖b x τ‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := hb.periodic_exists_bound hT hper hK (Nat.zero_le k)
  refine ⟨B, hB0, fun x hx τ ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_zero] using hB x hx τ

/-- A periodic `Papers.arxiv_2203_16808.ContDiffParam 1` map is uniformly Lipschitz on any closed
ball uniformly in
`τ ∈ ℝ`. -/
theorem ContDiffParam.periodic_exists_lipschitz_closedBall {k : ℕ} {b : E → ℝ → G} {T : ℝ}
    (hb : ContDiffParam k b) (hk : 1 ≤ k) (hT : 0 < T) (hper : ∀ x τ, b x (τ + T) = b x τ)
    [ProperSpace E] (x₀ : E) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ℝ, ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖b x τ - b y τ‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := hb.periodic_exists_bound hT hper (isCompact_closedBall x₀ R) hk
  refine ⟨L, hL0, fun τ x hx y hy ↦ ?_⟩
  refine (convex_closedBall x₀ R).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (hb.contDiff τ).differentiable (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)) w)
    (fun w hw ↦ ?_) hy hx
  simpa only [norm_iteratedFDeriv_one] using hL w hw τ

/-- A periodic `Papers.arxiv_2203_16808.ContDiffParam 1` map is uniformly Lipschitz on any compact
subset `K ⊆ E`
uniformly in `τ ∈ ℝ`. -/
theorem ContDiffParam.periodic_exists_lipschitzOn {k : ℕ} {b : E → ℝ → G} {T : ℝ}
    (hb : ContDiffParam k b) (hk : 1 ≤ k) (hT : 0 < T) (hper : ∀ x τ, b x (τ + T) = b x τ)
    [ProperSpace E] {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖b x τ - b y τ‖ ≤ L * ‖x - y‖ := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, le_rfl, fun _ _ hx ↦ False.elim hx⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    obtain ⟨L, hL0, hL⟩ := hb.periodic_exists_lipschitz_closedBall hk hT hper 0 R
    exact ⟨L, hL0, fun τ x hx y hy ↦ hL τ x (hR hx) y (hR hy)⟩

/-- Spatial $C^{k,0}$ regularity for bivariate time-dependent maps `f : E → F → ℝ → G`:
`(x, y) ↦ f x y τ` is `ContDiffParam k`. -/
def ContDiffSpatial (k : ℕ) (f : E → F → ℝ → G) : Prop :=
  ContDiffParam k (fun p : E × F ↦ fun τ ↦ f p.1 p.2 τ)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.ContDiffSpatial`. -/
theorem contDiffSpatial_def (k : ℕ) (f : E → F → ℝ → G) :
    ContDiffSpatial k f = ContDiffParam k (fun p : E × F ↦ fun τ ↦ f p.1 p.2 τ) := rfl

/-- Characterization of `Papers.arxiv_2203_16808.ContDiffSpatial`. -/
@[simp, grind =]
theorem contDiffSpatial_iff {k : ℕ} {f : E → F → ℝ → G} :
    ContDiffSpatial k f ↔ ContDiffParam k (fun p : E × F ↦ fun τ ↦ f p.1 p.2 τ) := Iff.rfl

/-- Slice regularity from `Papers.arxiv_2203_16808.ContDiffSpatial`. -/
theorem ContDiffSpatial.contDiff {k : ℕ} {f : E → F → ℝ → G} (hf : ContDiffSpatial k f) (τ : ℝ) :
    ContDiff ℝ k (fun p : E × F ↦ f p.1 p.2 τ) := ContDiffParam.contDiff hf τ

/-- Joint continuity from `Papers.arxiv_2203_16808.ContDiffSpatial`. -/
theorem ContDiffSpatial.continuous {k : ℕ} {f : E → F → ℝ → G} (hf : ContDiffSpatial k f) :
    Continuous (fun q : (E × F) × ℝ ↦ f q.1.1 q.1.2 q.2) :=
  ContDiffParam.continuous hf

/-- Substituting a `C^k` map `φ : E → F` into a `ContDiffSpatial k` map yields `ContDiffParam k`. -/
theorem ContDiffSpatial.comp_snd {k : ℕ} {f : E → F → ℝ → G} (hf : ContDiffSpatial k f)
    {φ : E → F} (hφ : ContDiff ℝ k φ) :
    ContDiffParam k (fun x τ ↦ f x (φ x) τ) :=
  ContDiffParam.comp_contDiff_right hf (contDiff_id.prodMk hφ)

/-- Shifting the second variable by a `C^k` map `(x, z) ↦ f x (z + φ x) τ` preserves
`Papers.arxiv_2203_16808.ContDiffSpatial k`. -/
theorem ContDiffSpatial.shift_snd {k : ℕ} {f : E → F → ℝ → G} (hf : ContDiffSpatial k f)
    {φ : E → F} (hφ : ContDiff ℝ k φ) :
    ContDiffSpatial k (fun x z τ ↦ f x (z + φ x) τ) :=
  ContDiffParam.comp_contDiff_right hf
    (contDiff_fst.prodMk (contDiff_snd.add (hφ.comp contDiff_fst)))

/-- Partial derivative with respect to the second variable `y` drops spatial order by `1`. -/
theorem ContDiffSpatial.fderiv_snd {k : ℕ} {f : E → F → ℝ → G} (hf : ContDiffSpatial (k + 1) f) :
    ContDiffSpatial k (fun x y τ ↦ fderiv ℝ (fun w ↦ f x w τ) y) := by
  let inrL : (E × F →L[ℝ] G) →L[ℝ] (F →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ F (E × F) G).flip (ContinuousLinearMap.inr ℝ E F)
  have hfun : (fun (p : E × F) (τ : ℝ) ↦ fderiv ℝ (fun w ↦ f p.1 w τ) p.2) =
      fun p τ ↦ inrL (fderiv ℝ (fun q : E × F ↦ f q.1 q.2 τ) p) := by
    ext p τ v
    have hdiff : DifferentiableAt ℝ (fun q : E × F ↦ f q.1 q.2 τ) p :=
      (ContDiffSpatial.contDiff hf τ).differentiable (by simp) p
    have hcomp := (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
    change fderiv ℝ ((fun q : E × F ↦ f q.1 q.2 τ) ∘ fun w ↦ (p.1, w)) p.2 v =
      fderiv ℝ (fun q : E × F ↦ f q.1 q.2 τ) p (0, v)
    rw [hcomp]
    rfl
  change ContDiffParam k (fun (p : E × F) τ ↦ fderiv ℝ (fun w ↦ f p.1 w τ) p.2)
  rw [hfun]
  exact ContDiffParam.fderiv_right hf |>.comp_clm inrL

end Regularity

/-! ### 2. Singularly Perturbed System, Assumption A, and Reduced/Averaged Objects -/

section SystemDefs

universe u

variable {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section FastAndBoundary

/-- Fast-timescale `O(√ω)` and `O(1)` right-hand side for the slow state `x`:
`√ω • f₁ x y (ω * t) + f₂ x y (ω * t)`. -/
noncomputable def singPertFastVectorField (f₁ f₂ : E → F → ℝ → E) (x : E) (y : F) (t ω : ℝ) : E :=
  Real.sqrt ω • f₁ x y (ω * t) + f₂ x y (ω * t)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Definitional unfolding of `Papers.arxiv_2203_16808.singPertFastVectorField`. -/
theorem singPertFastVectorField_def (f₁ f₂ : E → F → ℝ → E) (x : E) (y : F) (t ω : ℝ) :
    singPertFastVectorField f₁ f₂ x y t ω = Real.sqrt ω • f₁ x y (ω * t) + f₂ x y (ω * t) := rfl

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Evaluation of `Papers.arxiv_2203_16808.singPertFastVectorField`. -/
@[simp, grind =]
theorem singPertFastVectorField_apply (f₁ f₂ : E → F → ℝ → E) (x : E) (y : F) (t ω : ℝ) :
    singPertFastVectorField f₁ f₂ x y t ω = Real.sqrt ω • f₁ x y (ω * t) + f₂ x y (ω * t) := rfl

/-- Singularly perturbed right-hand side for the fast state `y`:
`ω • A (y - φ₀ x) + √ω • g₁ x y (ω * t) + g₂ x y (ω * t)`. -/
noncomputable def singPertBoundaryVectorField (φ₀ : E → F) (A : F →L[ℝ] F)
    (g₁ g₂ : E → F → ℝ → F) (x : E) (y : F) (t ω : ℝ) : F :=
  ω • A (y - φ₀ x) + Real.sqrt ω • g₁ x y (ω * t) + g₂ x y (ω * t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Definitional unfolding of `Papers.arxiv_2203_16808.singPertBoundaryVectorField`. -/
theorem singPertBoundaryVectorField_def (φ₀ : E → F) (A : F →L[ℝ] F)
    (g₁ g₂ : E → F → ℝ → F) (x : E) (y : F) (t ω : ℝ) :
    singPertBoundaryVectorField φ₀ A g₁ g₂ x y t ω =
      ω • A (y - φ₀ x) + Real.sqrt ω • g₁ x y (ω * t) + g₂ x y (ω * t) := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Evaluation of `Papers.arxiv_2203_16808.singPertBoundaryVectorField`. -/
@[simp, grind =]
theorem singPertBoundaryVectorField_apply (φ₀ : E → F) (A : F →L[ℝ] F)
    (g₁ g₂ : E → F → ℝ → F) (x : E) (y : F) (t ω : ℝ) :
    singPertBoundaryVectorField φ₀ A g₁ g₂ x y t ω =
      ω • A (y - φ₀ x) + Real.sqrt ω • g₁ x y (ω * t) + g₂ x y (ω * t) := rfl

/-- Total slow-state right-hand side:
`singPertFastVectorField f₁ f₂ x y t ω + (√ω)⁻¹ • f₃ x y t ω`. -/
noncomputable def singPertTotalX (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (ω t : ℝ) (x : E) (y : F) : E :=
  singPertFastVectorField f₁ f₂ x y t ω + (Real.sqrt ω)⁻¹ • f₃ x y t ω

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Definitional unfolding of `Papers.arxiv_2203_16808.singPertTotalX`. -/
theorem singPertTotalX_def (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (ω t : ℝ) (x : E) (y : F) :
    singPertTotalX f₁ f₂ f₃ ω t x y =
      singPertFastVectorField f₁ f₂ x y t ω + (Real.sqrt ω)⁻¹ • f₃ x y t ω := rfl

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Evaluation of `Papers.arxiv_2203_16808.singPertTotalX`. -/
@[simp, grind =]
theorem singPertTotalX_apply (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (ω t : ℝ) (x : E) (y : F) :
    singPertTotalX f₁ f₂ f₃ ω t x y =
      Real.sqrt ω • f₁ x y (ω * t) + f₂ x y (ω * t) + (Real.sqrt ω)⁻¹ • f₃ x y t ω := rfl

/-- Total fast-state right-hand side:
`singPertBoundaryVectorField φ₀ A g₁ g₂ x y t ω + (√ω)⁻¹ • g₃ x y t ω`. -/
noncomputable def singPertTotalY (φ₀ : E → F) (A : F →L[ℝ] F) (g₁ g₂ : E → F → ℝ → F)
    (g₃ : E → F → ℝ → ℝ → F) (ω t : ℝ) (x : E) (y : F) : F :=
  singPertBoundaryVectorField φ₀ A g₁ g₂ x y t ω + (Real.sqrt ω)⁻¹ • g₃ x y t ω

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Definitional unfolding of `Papers.arxiv_2203_16808.singPertTotalY`. -/
theorem singPertTotalY_def (φ₀ : E → F) (A : F →L[ℝ] F) (g₁ g₂ : E → F → ℝ → F)
    (g₃ : E → F → ℝ → ℝ → F) (ω t : ℝ) (x : E) (y : F) :
    singPertTotalY φ₀ A g₁ g₂ g₃ ω t x y =
      singPertBoundaryVectorField φ₀ A g₁ g₂ x y t ω + (Real.sqrt ω)⁻¹ • g₃ x y t ω := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Evaluation of `Papers.arxiv_2203_16808.singPertTotalY`. -/
@[simp, grind =]
theorem singPertTotalY_apply (φ₀ : E → F) (A : F →L[ℝ] F) (g₁ g₂ : E → F → ℝ → F)
    (g₃ : E → F → ℝ → ℝ → F) (ω t : ℝ) (x : E) (y : F) :
    singPertTotalY φ₀ A g₁ g₂ g₃ ω t x y =
      ω • A (y - φ₀ x) + Real.sqrt ω • g₁ x y (ω * t) + g₂ x y (ω * t) +
        (Real.sqrt ω)⁻¹ • g₃ x y t ω := rfl

end FastAndBoundary

/-- Solution predicate for the singularly perturbed oscillatory system on a time interval `I`
starting from `(x₀, y₀)` at `t₀`, with slow state constrained to `X ⊆ E`. -/
def IsSingPertSolIn (X : Set E) (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F) (φ₀ : E → F) (A : F →L[ℝ] F)
    (ω : ℝ) (I : Set ℝ) (t₀ : ℝ) (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F) : Prop :=
  x t₀ = x₀ ∧ y t₀ = y₀ ∧
    ∀ t ∈ I, x t ∈ X ∧
      HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) I t ∧
      HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) I t

/-- Definitional unfolding of `Papers.arxiv_2203_16808.IsSingPertSolIn`. -/
theorem isSingPertSolIn_def (X : Set E) (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F) (φ₀ : E → F) (A : F →L[ℝ] F)
    (ω : ℝ) (I : Set ℝ) (t₀ : ℝ) (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F) :
    IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω I t₀ x₀ y₀ x y =
      (x t₀ = x₀ ∧ y t₀ = y₀ ∧
        ∀ t ∈ I, x t ∈ X ∧
          HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) I t ∧
          HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) I t) := rfl

/-- Characterization of `Papers.arxiv_2203_16808.IsSingPertSolIn`. -/
@[simp, grind =]
theorem isSingPertSolIn_iff {X : Set E} {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F}
    {ω : ℝ} {I : Set ℝ} {t₀ : ℝ} {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F} :
    IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω I t₀ x₀ y₀ x y ↔
      x t₀ = x₀ ∧ y t₀ = y₀ ∧
        ∀ t ∈ I, x t ∈ X ∧
          HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) I t ∧
          HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) I t := Iff.rfl

/-- Unconstrained solution predicate `IsSingPertSolOn := IsSingPertSolIn Set.univ`. -/
def IsSingPertSolOn (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F) (φ₀ : E → F) (A : F →L[ℝ] F)
    (ω : ℝ) (I : Set ℝ) (t₀ : ℝ) (x₀ : E) (y₀ : F) (x : ℝ → E) (y : ℝ → F) : Prop :=
  IsSingPertSolIn univ f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω I t₀ x₀ y₀ x y

/-- Characterization of `Papers.arxiv_2203_16808.IsSingPertSolOn`. -/
@[simp, grind =]
theorem isSingPertSolOn_iff {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F} {φ₀ : E → F} {A : F →L[ℝ] F}
    {ω : ℝ} {I : Set ℝ} {t₀ : ℝ} {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F} :
    IsSingPertSolOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω I t₀ x₀ y₀ x y ↔
      x t₀ = x₀ ∧ y t₀ = y₀ ∧
        ∀ t ∈ I,
          HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) I t ∧
          HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) I t := by
  simp [IsSingPertSolOn]

/-- Standing regularity assumptions for singularly perturbed second-order averaging:
1. `f₁ ∈ C^{2,0}`, `f₂ ∈ C^{1,0}` jointly in spatial derivatives and `τ`;
2. `g₁ ∈ C^{2,0}`, `g₂ ∈ C^{1,0}` with codomain `F`;
3. `0 < T` is a common period of `f₁, f₂, g₁, g₂` in `τ`;
4. for large `ω ≥ ω₀`, `(f₃, g₃)` is continuous, locally Lipschitz in `(x, y)` on compact sets
   for fixed `(ω, [a, b])`, and bounded on compact `(x, y)`-sets uniformly in `t ∈ ℝ, ω ≥ ω₀`;
5. `∫_0^T f₁(x, y, s) ds = 0`, `φ₀ ∈ C³`, and `A` is Hurwitz stable. -/
def IsRegularSingPert [FiniteDimensional ℝ F]
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) : Prop :=
  ContDiffSpatial 2 f₁ ∧
  ContDiffSpatial 1 f₂ ∧
  ContDiffSpatial 2 g₁ ∧
  ContDiffSpatial 1 g₂ ∧
  0 < T ∧
  (∀ x y τ, f₁ x y (τ + T) = f₁ x y τ ∧ f₂ x y (τ + T) = f₂ x y τ ∧
    g₁ x y (τ + T) = g₁ x y τ ∧ g₂ x y (τ + T) = g₂ x y τ) ∧
  (∃ ω₀ > (0 : ℝ),
    ContinuousOn (fun q : ((E × F) × ℝ) × ℝ ↦
      (f₃ q.1.1.1 q.1.1.2 q.1.2 q.2, g₃ q.1.1.1 q.1.1.2 q.1.2 q.2)) (univ ×ˢ Ici ω₀) ∧
    (∀ ω ≥ ω₀, ∀ K : Set (E × F), IsCompact K → ∀ a b : ℝ, ∃ L : ℝ,
      ∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖f₃ p₁.1 p₁.2 t ω - f₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
        ‖g₃ p₁.1 p₁.2 t ω - g₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖) ∧
    (∀ K : Set (E × F), IsCompact K → ∃ B : ℝ, ∀ ω ≥ ω₀, ∀ t : ℝ, ∀ p ∈ K,
      ‖f₃ p.1 p.2 t ω‖ ≤ B ∧ ‖g₃ p.1 p.2 t ω‖ ≤ B)) ∧
  (∀ x y, ∫ s in (0 : ℝ)..T, f₁ x y s = 0) ∧
  ContDiff ℝ 3 φ₀ ∧
  A.IsHurwitzStable

/-- Definitional unfolding of `Papers.arxiv_2203_16808.IsRegularSingPert`. -/
theorem isRegularSingPert_def [FiniteDimensional ℝ F]
    (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ) :
    IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T =
      (ContDiffSpatial 2 f₁ ∧ ContDiffSpatial 1 f₂ ∧
       ContDiffSpatial 2 g₁ ∧ ContDiffSpatial 1 g₂ ∧ 0 < T ∧
       (∀ x y τ, f₁ x y (τ + T) = f₁ x y τ ∧ f₂ x y (τ + T) = f₂ x y τ ∧
         g₁ x y (τ + T) = g₁ x y τ ∧ g₂ x y (τ + T) = g₂ x y τ) ∧
       (∃ ω₀ > (0 : ℝ),
         ContinuousOn (fun q : ((E × F) × ℝ) × ℝ ↦
           (f₃ q.1.1.1 q.1.1.2 q.1.2 q.2, g₃ q.1.1.1 q.1.1.2 q.1.2 q.2)) (univ ×ˢ Ici ω₀) ∧
         (∀ ω ≥ ω₀, ∀ K : Set (E × F), IsCompact K → ∀ a b : ℝ, ∃ L : ℝ,
           ∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
             ‖f₃ p₁.1 p₁.2 t ω - f₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
             ‖g₃ p₁.1 p₁.2 t ω - g₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖) ∧
         (∀ K : Set (E × F), IsCompact K → ∃ B : ℝ, ∀ ω ≥ ω₀, ∀ t : ℝ, ∀ p ∈ K,
           ‖f₃ p.1 p.2 t ω‖ ≤ B ∧ ‖g₃ p.1 p.2 t ω‖ ≤ B)) ∧
       (∀ x y, ∫ s in (0 : ℝ)..T, f₁ x y s = 0) ∧
       ContDiff ℝ 3 φ₀ ∧
       A.IsHurwitzStable) := rfl

/-- Characterization of `Papers.arxiv_2203_16808.IsRegularSingPert`. -/
@[grind =]
theorem isRegularSingPert_iff [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ} :
    IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T ↔
      (ContDiffSpatial 2 f₁ ∧ ContDiffSpatial 1 f₂ ∧
       ContDiffSpatial 2 g₁ ∧ ContDiffSpatial 1 g₂ ∧ 0 < T ∧
       (∀ x y τ, f₁ x y (τ + T) = f₁ x y τ ∧ f₂ x y (τ + T) = f₂ x y τ ∧
         g₁ x y (τ + T) = g₁ x y τ ∧ g₂ x y (τ + T) = g₂ x y τ) ∧
       (∃ ω₀ > (0 : ℝ),
         ContinuousOn (fun q : ((E × F) × ℝ) × ℝ ↦
           (f₃ q.1.1.1 q.1.1.2 q.1.2 q.2, g₃ q.1.1.1 q.1.1.2 q.1.2 q.2)) (univ ×ˢ Ici ω₀) ∧
         (∀ ω ≥ ω₀, ∀ K : Set (E × F), IsCompact K → ∀ a b : ℝ, ∃ L : ℝ,
           ∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
             ‖f₃ p₁.1 p₁.2 t ω - f₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
             ‖g₃ p₁.1 p₁.2 t ω - g₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖) ∧
         (∀ K : Set (E × F), IsCompact K → ∃ B : ℝ, ∀ ω ≥ ω₀, ∀ t : ℝ, ∀ p ∈ K,
           ‖f₃ p.1 p.2 t ω‖ ≤ B ∧ ‖g₃ p.1 p.2 t ω‖ ≤ B)) ∧
       (∀ x y, ∫ s in (0 : ℝ)..T, f₁ x y s = 0) ∧
       ContDiff ℝ 3 φ₀ ∧
       A.IsHurwitzStable) := Iff.rfl

/-- Coupling operator `C(x, y, τ) = ∂_w f₁(x, w, τ)|_{w = y}`. -/
noncomputable def reducedC (f₁ : E → F → ℝ → E) (x : E) (y : F) (τ : ℝ) : F →L[ℝ] E :=
  fderiv ℝ (fun w ↦ f₁ x w τ) y

/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedC`. -/
theorem reducedC_def (f₁ : E → F → ℝ → E) (x : E) (y : F) (τ : ℝ) :
    reducedC f₁ x y τ = fderiv ℝ (fun w ↦ f₁ x w τ) y := rfl

/-- First-order boundary-layer forcing `b₁(x, τ) = g₁(x, φ₀ x, τ) - ∂_x φ₀(x) f₁(x, φ₀ x, τ)`. -/
noncomputable def reducedB1 (φ₀ : E → F) (f₁ : E → F → ℝ → E) (g₁ : E → F → ℝ → F)
    (x : E) (τ : ℝ) : F :=
  g₁ x (φ₀ x) τ - fderiv ℝ φ₀ x (f₁ x (φ₀ x) τ)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedB1`. -/
theorem reducedB1_def (φ₀ : E → F) (f₁ : E → F → ℝ → E) (g₁ : E → F → ℝ → F)
    (x : E) (τ : ℝ) :
    reducedB1 φ₀ f₁ g₁ x τ = g₁ x (φ₀ x) τ - fderiv ℝ φ₀ x (f₁ x (φ₀ x) τ) := rfl

/-- The periodic monodromy defect operator `Id - exp(T • A)` on `F`. -/
noncomputable def periodicBVPMatrix (A : F →L[ℝ] F) (T : ℝ) : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - NormedSpace.exp (T • A)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Definitional unfolding of `Papers.arxiv_2203_16808.periodicBVPMatrix`. -/
theorem periodicBVPMatrix_def (A : F →L[ℝ] F) (T : ℝ) :
    periodicBVPMatrix A T = ContinuousLinearMap.id ℝ F - NormedSpace.exp (T • A) := rfl

/-- Explicit solution formula for the linear non-homogeneous `T`-periodic boundary value problem
`∂_τ φ = A φ + b(x, τ)`, `φ(x, τ) = φ(x, τ + T)`. -/
noncomputable def periodicBVPSol (A : F →L[ℝ] F) (T : ℝ) (b : E → ℝ → F) (x : E) (τ : ℝ) : F :=
  (periodicBVPMatrix A T).inverse
    (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (b x (s + τ)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Definitional unfolding of `Papers.arxiv_2203_16808.periodicBVPSol`. -/
theorem periodicBVPSol_def (A : F →L[ℝ] F) (T : ℝ) (b : E → ℝ → F) (x : E) (τ : ℝ) :
    periodicBVPSol A T b x τ =
      (periodicBVPMatrix A T).inverse
        (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (b x (s + τ))) := rfl

/-- First-order periodic corrector `φ₁(x, τ)` solving `∂_τ φ₁ = A φ₁ + b₁(x, τ)`. -/
noncomputable def reducedPhi1 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (τ : ℝ) : F :=
  periodicBVPSol A T (reducedB1 φ₀ f₁ g₁) x τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedPhi1`. -/
theorem reducedPhi1_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (τ : ℝ) :
    reducedPhi1 φ₀ A T f₁ g₁ x τ = periodicBVPSol A T (reducedB1 φ₀ f₁ g₁) x τ := rfl

/-- Second-order boundary-layer forcing
`b₂(x, τ) = g₂(x, φ₀ x, τ) - ∂_x φ₀(x) f₂(x, φ₀ x, τ)
  - ∂_x φ₁(x, τ) f₁(x, φ₀ x, τ) + ∂_w g₁(x, w, τ)|_{w = φ₀ x} φ₁(x, τ)`. -/
noncomputable def reducedB2 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (τ : ℝ) : F :=
  g₂ x (φ₀ x) τ - fderiv ℝ φ₀ x (f₂ x (φ₀ x) τ) -
    fderiv ℝ (fun z ↦ reducedPhi1 φ₀ A T f₁ g₁ z τ) x (f₁ x (φ₀ x) τ) +
    fderiv ℝ (fun w ↦ g₁ x w τ) (φ₀ x) (reducedPhi1 φ₀ A T f₁ g₁ x τ)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedB2`. -/
theorem reducedB2_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (τ : ℝ) :
    reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x τ =
      g₂ x (φ₀ x) τ - fderiv ℝ φ₀ x (f₂ x (φ₀ x) τ) -
        fderiv ℝ (fun z ↦ reducedPhi1 φ₀ A T f₁ g₁ z τ) x (f₁ x (φ₀ x) τ) +
        fderiv ℝ (fun w ↦ g₁ x w τ) (φ₀ x) (reducedPhi1 φ₀ A T f₁ g₁ x τ) := rfl

/-- Second-order periodic corrector `φ₂(x, τ)` solving `∂_τ φ₂ = A φ₂ + b₂(x, τ)`. -/
noncomputable def reducedPhi2 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (τ : ℝ) : F :=
  periodicBVPSol A T (reducedB2 φ₀ A T f₁ f₂ g₁ g₂) x τ

/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedPhi2`. -/
theorem reducedPhi2_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ g₂ : E → F → ℝ → F) (x : E) (τ : ℝ) :
    reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ =
      periodicBVPSol A T (reducedB2 φ₀ A T f₁ f₂ g₁ g₂) x τ := rfl

/-- First reduced-order time-varying vector field `\tilde{f}_1(x, τ) = f₁(x, φ₀ x, τ)`. -/
def reducedTildeF1 (φ₀ : E → F) (f₁ : E → F → ℝ → E) (x : E) (τ : ℝ) : E :=
  f₁ x (φ₀ x) τ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedTildeF1`. -/
theorem reducedTildeF1_def (φ₀ : E → F) (f₁ : E → F → ℝ → E) (x : E) (τ : ℝ) :
    reducedTildeF1 φ₀ f₁ x τ = f₁ x (φ₀ x) τ := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Evaluation of `Papers.arxiv_2203_16808.reducedTildeF1`. -/
@[simp, grind =]
theorem reducedTildeF1_apply (φ₀ : E → F) (f₁ : E → F → ℝ → E) (x : E) (τ : ℝ) :
    reducedTildeF1 φ₀ f₁ x τ = f₁ x (φ₀ x) τ := rfl

/-- Second reduced-order time-varying vector field
`\tilde{f}_2(x, τ) = f₂(x, φ₀ x, τ) + C(x, φ₀ x, τ) φ₁(x, τ)`. -/
noncomputable def reducedTildeF2 (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (τ : ℝ) : E :=
  f₂ x (φ₀ x) τ + reducedC f₁ x (φ₀ x) τ (reducedPhi1 φ₀ A T f₁ g₁ x τ)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedTildeF2`. -/
theorem reducedTildeF2_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) (τ : ℝ) :
    reducedTildeF2 φ₀ A T f₁ f₂ g₁ x τ =
      f₂ x (φ₀ x) τ + reducedC f₁ x (φ₀ x) τ (reducedPhi1 φ₀ A T f₁ g₁ x τ) := rfl

/-- Reduced-order averaged vector field `\bar{f}(x)`:
`T⁻¹ ∫_0^T (\tilde{f}_2(x, τ₁) + ½ [∫_0^{τ₁} \tilde{f}_1(·, τ₂) dτ₂, \tilde{f}_1(·, τ₁)](x)) dτ₁`.
-/
noncomputable def reducedAvgField (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) : E :=
  T⁻¹ • ∫ τ₁ in (0 : ℝ)..T,
    (reducedTildeF2 φ₀ A T f₁ f₂ g₁ x τ₁ +
      (1 / 2 : ℝ) • VectorField.lieBracket ℝ
        (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 φ₀ f₁ w τ₂)
        (fun w ↦ reducedTildeF1 φ₀ f₁ w τ₁) x)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.reducedAvgField`. -/
theorem reducedAvgField_def (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (x : E) :
    reducedAvgField φ₀ A T f₁ f₂ g₁ x =
      T⁻¹ • ∫ τ₁ in (0 : ℝ)..T,
        (reducedTildeF2 φ₀ A T f₁ f₂ g₁ x τ₁ +
          (1 / 2 : ℝ) • VectorField.lieBracket ℝ
            (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, reducedTildeF1 φ₀ f₁ w τ₂)
            (fun w ↦ reducedTildeF1 φ₀ f₁ w τ₁) x) := rfl

/-- Solution predicate for the reduced-order oscillatory ODE
`\dot{\tilde{x}} = √ω \tilde{f}_1(\tilde{x}, ω t) + \tilde{f}_2(\tilde{x}, ω t)` inside
`X ⊆ E` on interval `I`. -/
def IsReducedSolIn (X : Set E) (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (ω : ℝ)
    (I : Set ℝ) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ I, x t ∈ X ∧
    HasDerivWithinAt x
      (Real.sqrt ω • reducedTildeF1 φ₀ f₁ (x t) (ω * t) +
        reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x t) (ω * t)) I t

/-- Characterization of `Papers.arxiv_2203_16808.IsReducedSolIn`. -/
@[simp, grind =]
theorem isReducedSolIn_iff {X : Set E} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {g₁ : E → F → ℝ → F} {ω : ℝ}
    {I : Set ℝ} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsReducedSolIn X φ₀ A T f₁ f₂ g₁ ω I t₀ x₀ x ↔
      x t₀ = x₀ ∧ ∀ t ∈ I, x t ∈ X ∧
        HasDerivWithinAt x
          (Real.sqrt ω • reducedTildeF1 φ₀ f₁ (x t) (ω * t) +
            reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x t) (ω * t)) I t := Iff.rfl

/-- Unconstrained solution predicate for the reduced-order oscillatory system (`X = Set.univ`). -/
def IsReducedSolOn (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) (ω : ℝ)
    (I : Set ℝ) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  IsReducedSolIn univ φ₀ A T f₁ f₂ g₁ ω I t₀ x₀ x

/-- Singular semi-global practical uniform asymptotic stability (SPUAS) on `X ⊆ E`:
`S` is nonempty inside `X`, global forward solutions in `X` exist for sufficiently large `ω`, and
uniform stability (`t ≥ t₀`), uniform global attractivity (`t₁ ≥ t₀ + T_f` for `x`,
`t₂ ≥ t₀ + T_f / ω` for `y - φ₀ x`), and uniform global boundedness (`t ≥ t₀`) hold. -/
def IsSingularlySPUASOn (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (φ₀ : E → F) (A : F →L[ℝ] F) (X S : Set E) : Prop :=
  S.Nonempty ∧ S ⊆ X ∧
    (∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ),
      ∃ δ_x > (0 : ℝ), ∃ δ_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
      ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
        ‖y₀ - φ₀ x₀‖ < δ_z →
          (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
          (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
            ∀ t ≥ t₀, x t ∈ thickening ε_x S ∧ ‖y t - φ₀ (x t)‖ < ε_z)) ∧
    (∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ), ∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
      ∃ T_f > (0 : ℝ), ∃ ω_star > (0 : ℝ),
      ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
        ‖y₀ - φ₀ x₀‖ < δ_z →
          (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
          (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
            (∀ t₁ ≥ t₀ + T_f, x t₁ ∈ thickening ε_x S) ∧
            (∀ t₂ ≥ t₀ + T_f / ω, ‖y t₂ - φ₀ (x t₂)‖ < ε_z))) ∧
    (∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
      ∃ ε_x > (0 : ℝ), ∃ ε_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
      ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
        ‖y₀ - φ₀ x₀‖ < δ_z →
          (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
          (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
            ∀ t ≥ t₀, x t ∈ thickening ε_x S ∧ ‖y t - φ₀ (x t)‖ < ε_z))

/-- Definitional unfolding of `Papers.arxiv_2203_16808.IsSingularlySPUASOn`. -/
theorem isSingularlySPUASOn_def (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (φ₀ : E → F) (A : F →L[ℝ] F) (X S : Set E) :
    IsSingularlySPUASOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A X S =
      (S.Nonempty ∧ S ⊆ X ∧
        (∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ),
          ∃ δ_x > (0 : ℝ), ∃ δ_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
          ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
            ‖y₀ - φ₀ x₀‖ < δ_z →
              (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
              (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
                ∀ t ≥ t₀, x t ∈ thickening ε_x S ∧ ‖y t - φ₀ (x t)‖ < ε_z)) ∧
        (∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ), ∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
          ∃ T_f > (0 : ℝ), ∃ ω_star > (0 : ℝ),
          ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
            ‖y₀ - φ₀ x₀‖ < δ_z →
              (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
              (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
                (∀ t₁ ≥ t₀ + T_f, x t₁ ∈ thickening ε_x S) ∧
                (∀ t₂ ≥ t₀ + T_f / ω, ‖y t₂ - φ₀ (x t₂)‖ < ε_z))) ∧
        (∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
          ∃ ε_x > (0 : ℝ), ∃ ε_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
          ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
            ‖y₀ - φ₀ x₀‖ < δ_z →
              (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
              (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
                ∀ t ≥ t₀, x t ∈ thickening ε_x S ∧ ‖y t - φ₀ (x t)‖ < ε_z))) := rfl

/-- Unconstrained singular semi-global practical uniform asymptotic stability on `E`
(`X = Set.univ`). -/
def IsSingularlySPUAS (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (φ₀ : E → F) (A : F →L[ℝ] F) (S : Set E) : Prop :=
  IsSingularlySPUASOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A univ S

/-- Definitional unfolding of `Papers.arxiv_2203_16808.IsSingularlySPUAS`. -/
theorem isSingularlySPUAS_def (f₁ f₂ : E → F → ℝ → E) (f₃ : E → F → ℝ → ℝ → E)
    (g₁ g₂ : E → F → ℝ → F) (g₃ : E → F → ℝ → ℝ → F)
    (φ₀ : E → F) (A : F →L[ℝ] F) (S : Set E) :
    IsSingularlySPUAS f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A S =
      IsSingularlySPUASOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A univ S := rfl

end SystemDefs

end Papers.arxiv_2203_16808
