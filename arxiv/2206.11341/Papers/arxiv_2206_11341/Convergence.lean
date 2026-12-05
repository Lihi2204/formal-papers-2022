module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Jordana, Bilal Hammoud, Justin
   Carpentier, Ludovic Righetti, "Stagewise Newton Method for Dynamic Game Control with
   Imperfect State Observation", arXiv:2206.11341 (v1), https://arxiv.org/abs/2206.11341v1, DOI:
   https://doi.org/10.1109/LCSYS.2022.3184657. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11341.MeritFunction
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global and Local Convergence Guarantees (Proposition 4)

Formalizes Proposition 4 (`method.tex:194-203`) of Armand Jordana, Bilal Hammoud, Justin
Carpentier, and Ludovic Righetti, *Stagewise Newton Method for Dynamic Game Control with
Imperfect State Observation* (`arXiv:2206.11341v1`), proving global and local convergence
directly for Algorithm 1 iterates `z (i + 1) = z i + α i • stagewiseNewtonStep ... (z i)`
(using the merit function `meritFunction` and expected decrease identity from `MeritFunction.lean`;
the cooperative case `μ < 0` in Section III-E is formalized in `Cooperative.lean`):

1. **Global Weak-Wolfe convergence** (`global_weakWolfe_convergence_trajObjective`): for damped
   Algorithm 1 updates `z (i + 1) = z i + α i • stagewiseNewtonStep ... (z i)` under
   `StagewiseNonsingular`, uniformly bounded inverse Hessian norm, `L`-Lipschitz gradient of
   `f_M` on the initial sublevel set, and weak Wolfe step lengths `α i`, proves
   `Tendsto (fun i ↦ ‖gradient J (z i)‖) atTop (𝓝 0)` via Zoutendijk's theorem and
   `cluster_point_isStationaryPoint_of_tendsto_norm_gradient`.
2. **Local quadratic convergence**
   (`local_quadratic_convergence_stagewiseNewton_of_nondegenerate`,
   `local_quadratic_convergence_stagewiseNewton_of_contDiffAt_three`): near a nondegenerate
   critical point `zStar` (`TauCeti.IsNondegenerateCriticalPoint J zStar` or `C^3` with
   invertible Hessian) where `StagewiseNonsingular` holds on a neighborhood, undamped Algorithm 1
   iterates `z (i + 1) = z i + stagewiseNewtonStep ... (z i)` satisfy
   `‖z i - zStar‖ ≤ (C * ‖z 0 - zStar‖) ^ (2 ^ i) / C` and `z i → zStar`.

## Main declarations

- `Papers.arxiv_2206_11341.global_weakWolfe_convergence_trajObjective`,
  `Papers.arxiv_2206_11341.cluster_point_isStationaryPoint_of_tendsto_norm_gradient`,
  `Papers.arxiv_2206_11341.local_quadratic_convergence_stagewiseNewton_of_nondegenerate`,
  `Papers.arxiv_2206_11341.local_quadratic_convergence_stagewiseNewton_of_contDiffAt_three`.

## Source correspondence

- `method.tex:194-203` (Proposition 4):
  `global_weakWolfe_convergence_trajObjective`,
  `cluster_point_isStationaryPoint_of_tendsto_norm_gradient`,
  `local_quadratic_convergence_stagewiseNewton_of_nondegenerate`,
  `local_quadratic_convergence_stagewiseNewton_of_contDiffAt_three`.

## Formalization Notes

None in this module (see `Papers/arxiv_2206_11341/Derivatives.lean` and
`README.md#formalization-notes` for the
sign convention in Equation `(6)`).
-/

public section

open Filter Finset Matrix Set
open scoped Gradient InnerProductSpace Matrix RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2206_11341

section Proposition4

private lemma eventually_contDiffAt_two_of_three {E F G : Type*}
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : F → G} {x₀ : F} (hφ : ContDiffAt ℝ 3 φ x₀)
    {s : E → F} {z : E} (hs : ContinuousAt s z) (hsz : s z = x₀) :
    ∀ᶠ z' in 𝓝 z, ContDiffAt ℝ 2 φ (s z') := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hφ.contDiffOn (m := 2) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have hev : ∀ᶠ z' in 𝓝 z, s z' ∈ V := hs.eventually (by rw [hsz]; exact hV_open.mem_nhds hxV)
  filter_upwards [hev] with z' hz'
  exact (hU_cd.mono hVU _ hz').contDiffAt (hV_open.mem_nhds hz')

private noncomputable def stateProjCLM (T t nx nu : ℕ) (k : ℕ) :
    TrajectoryVec T t nx nu →L[ℝ] (Fin nx → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ if hk : k < T + 1 then unpackState w ⟨k, hk⟩ else 0
      map_add' := fun a b ↦ by
        split_ifs
        · ext i; rfl
        · simp
      map_smul' := fun c a ↦ by
        split_ifs
        · ext i; rfl
        · simp }

private noncomputable def ctrlFutProjCLM (T t nx nu : ℕ) (j : ℕ) :
    TrajectoryVec T t nx nu →L[ℝ] (Fin nu → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        if hj : j - t < T - t then unpackControl w ⟨j - t, hj⟩ else 0
      map_add' := fun a b ↦ by
        split_ifs
        · ext i; rfl
        · simp
      map_smul' := fun c a ↦ by
        split_ifs
        · ext i; rfl
        · simp }

section GlobalWeakWolfe

private lemma global_weakWolfe_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J fM : E → ℝ} {z p : ℕ → E} {α : ℕ → ℝ} {δ σ L M : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L) (hM : 0 < M)
    (hstep : ∀ i, z (i + 1) = z i + α i • p i)
    (hJ_cd : ∀ i, ContDiffAt ℝ 2 J (z i))
    (hfM_eq : ∀ i, fM =ᶠ[𝓝 (z i)] fun y ↦ (1 / 2 : ℝ) * ‖gradient J y‖ ^ 2)
    (hnewt : ∀ i, fderiv ℝ (fderiv ℝ J) (z i) (p i) = -fderiv ℝ J (z i))
    (hinv_bound : ∀ i, ‖p i‖ ≤ M * ‖gradient J (z i)‖)
    (hnonstat : ∀ i, fderiv ℝ J (z i) ≠ 0)
    (hwolfe : ∀ i, Optimization.SatisfiesWeakWolfe (fun s : ℝ ↦ fM (z i + s • p i)) δ σ (α i))
    (hlip : ∀ u ∈ Optimization.sublevelSet fM (z 0),
      ∀ v ∈ Optimization.sublevelSet fM (z 0),
      ‖gradient fM u - gradient fM v‖ ≤ L * ‖u - v‖)
    (hbdd : BddBelow (fM '' Set.range z)) :
    Tendsto (fun i ↦ ‖gradient J (z i)‖) atTop (𝓝 0) := by
  have hfM_diff : ∀ i, DifferentiableAt ℝ fM (z i) := fun i ↦
    ((hasFDerivAt_half_norm_sq_gradient (hJ_cd i)).congr_of_eventuallyEq
      (hfM_eq i)).differentiableAt
  have hdesc_eq : ∀ i, ⟪gradient fM (z i), p i⟫_ℝ = -‖gradient J (z i)‖ ^ 2 := by
    intro i
    have h3 := (hasFDerivAt_half_norm_sq_gradient (hJ_cd i)).congr_of_eventuallyEq (hfM_eq i)
    rw [← InnerProductSpace.toDual_apply_apply,
      ← h3.differentiableAt.hasGradientAt.hasFDerivAt.fderiv,
      (hfM_eq i).fderiv_eq, fderiv_half_norm_sq_gradient_newtonStep (hJ_cd i) (hnewt i)]
  have hgrad_ne : ∀ i, gradient J (z i) ≠ 0 := by
    intro i hg0
    apply hnonstat i
    rw [((hJ_cd i).differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.fderiv, hg0, map_zero]
  have hdesc : ∀ i, ⟪gradient fM (z i), p i⟫_ℝ < 0 := fun i ↦ by
    rw [hdesc_eq i]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hgrad_ne i)))
  have hwolfe_ray : ∀ i,
      0 < α i ∧ fM (z (i + 1)) ≤ fM (z i) + δ * α i * ⟪gradient fM (z i), p i⟫_ℝ ∧
        σ * ⟪gradient fM (z i), p i⟫_ℝ ≤ ⟪gradient fM (z (i + 1)), p i⟫_ℝ := by
    intro i
    have hw := (Optimization.satisfiesWeakWolfe_line_iff
      (hfM_diff i) (by rw [← hstep i]; exact hfM_diff (i + 1))).mp (hwolfe i)
    rw [← hstep i] at hw
    exact hw
  have hmem : ∀ i, z i ∈ Optimization.sublevelSet fM (z 0) :=
    (Optimization.antitone_of_armijo_descent hstep (fun i ↦ (hwolfe_ray i).1) hδ.le
      (fun i ↦ (hdesc i).le) (fun i ↦ by rw [← hstep i]; exact (hwolfe_ray i).2.1)).2
  have hlip_step : ∀ i, ‖gradient fM (z (i + 1)) - gradient fM (z i)‖ ≤ L * ‖z (i + 1) - z i‖ :=
    fun i ↦ hlip (z (i + 1)) (hmem (i + 1)) (z i) (hmem i)
  have hzout := Optimization.tendsto_sq_div_norm_sq_zero_of_weakWolfe hδ hσ hL hstep
    (fun i ↦ (hwolfe_ray i).1) hdesc (fun i ↦ (hwolfe_ray i).2.1)
    (fun i ↦ (hwolfe_ray i).2.2) hlip_step hbdd
  have hratio_ge : ∀ i,
      (1 / M ^ 2) * ‖gradient J (z i)‖ ^ 2 ≤
        ⟪gradient fM (z i), p i⟫_ℝ ^ 2 / ‖p i‖ ^ 2 := by
    intro i
    have hp_ne : p i ≠ 0 := by
      intro hp0
      have := hdesc i
      rw [hp0, inner_zero_right] at this
      exact lt_irrefl 0 this
    have hp_pos : 0 < ‖p i‖ := norm_pos_iff.mpr hp_ne
    have hg_pos : 0 < ‖gradient J (z i)‖ := norm_pos_iff.mpr (hgrad_ne i)
    have hp_sq : ‖p i‖ ^ 2 ≤ (M * ‖gradient J (z i)‖) ^ 2 :=
      pow_le_pow_left₀ hp_pos.le (hinv_bound i) 2
    rw [hdesc_eq i, neg_sq]
    have hnum_pos : 0 < ‖gradient J (z i)‖ ^ 4 := pow_pos hg_pos 4
    calc (1 / M ^ 2) * ‖gradient J (z i)‖ ^ 2
        = ‖gradient J (z i)‖ ^ 4 / (M * ‖gradient J (z i)‖) ^ 2 := by
          field_simp [hM.ne', hg_pos.ne']
      _ ≤ ‖gradient J (z i)‖ ^ 4 / ‖p i‖ ^ 2 :=
          div_le_div_of_nonneg_left hnum_pos.le (sq_pos_of_pos hp_pos) hp_sq
      _ = (‖gradient J (z i)‖ ^ 2) ^ 2 / ‖p i‖ ^ 2 := by ring
  have hsq_zero : Tendsto (fun i ↦ ‖gradient J (z i)‖ ^ 2) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun i ↦ (1 / M ^ 2) * ‖gradient J (z i)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzout
        (fun i ↦ mul_nonneg (one_div_nonneg.mpr (sq_nonneg M)) (sq_nonneg _)) hratio_ge
    have hmul := hscaled.const_mul (M ^ 2)
    have hsimp : (fun i ↦ M ^ 2 * ((1 / M ^ 2) * ‖gradient J (z i)‖ ^ 2)) =
        fun i ↦ ‖gradient J (z i)‖ ^ 2 := by
      ext i
      field_simp [hM.ne']
    rw [hsimp, mul_zero] at hmul
    exact hmul
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_zero.sqrt

/-- **Proposition 4, Part 1 (`method.tex:194-196`)** directly for Algorithm 1 iterates
`z (i + 1) = z i + α i • stagewiseNewtonStep ... (z i)`: under `StagewiseNonsingular`, uniformly
bounded inverse Hessian `‖v‖ ≤ M * ‖D² J(z i) v‖`, `L`-Lipschitz gradient of `meritFunction`
on its initial sublevel set, and weak Wolfe step lengths `α i`, `‖gradient J (z i)‖ → 0` as
`i → ∞`. -/
theorem global_weakWolfe_convergence_trajObjective
    {T t nx ny nu : ℕ} (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    {z : ℕ → TrajectoryVec T t nx nu} {α : ℕ → ℝ} {δ σ L M : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L) (hM : 0 < M)
    (hstep : ∀ i,
      z (i + 1) = z i + α i • stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (z i))
    (hns : ∀ i, StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState (z i) ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun r ↦ if hr : r - t < T - t then unpackControl (z i) ⟨r - t, hr⟩ else 0)))
    (hf : ∀ i, ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState (z i) ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun r ↦ if hr : r - t < T - t then unpackControl (z i) ⟨r - t, hr⟩ else 0) j)))
    (hh : ∀ i, ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState (z i) ⟨j, hk⟩ else 0))
    (hℓ : ∀ i, ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState (z i) ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun r ↦ if hr : r - t < T - t then unpackControl (z i) ⟨r - t, hr⟩ else 0) j)))
    (hℓT : ∀ i, ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState (z i) ⟨T, hk⟩ else 0))
    (hinv_bound : ∀ i, ∀ v : TrajectoryVec T t nx nu,
      ‖v‖ ≤ M * ‖fderiv ℝ (fderiv ℝ
        (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) (z i) v‖)
    (hnonstat : ∀ i, fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) (z i) ≠ 0)
    (hwolfe : ∀ i, Optimization.SatisfiesWeakWolfe
      (fun s : ℝ ↦ meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
        (z i + s • stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (z i)))
      δ σ (α i))
    (hlip : ∀ u ∈ Optimization.sublevelSet
        (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) (z 0),
      ∀ v ∈ Optimization.sublevelSet
        (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) (z 0),
      ‖gradient (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) u -
        gradient (meritFunction T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) v‖ ≤ L * ‖u - v‖) :
    Tendsto
      (fun i ↦ ‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) (z i)‖)
      atTop (𝓝 0) := by
  let J := trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
  let p : ℕ → TrajectoryVec T t nx nu := fun i ↦
    stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (z i)
  have hμ : μ ≠ 0 := (hns 0).mu_ne_zero
  have hJ_cd : ∀ i, ContDiffAt ℝ 2 J (z i) := fun i ↦
    contDiffAt_trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (z i)
      (hf i) (hh i) (hℓ i) (hℓT i)
  have hnewt : ∀ i, fderiv ℝ (fderiv ℝ J) (z i) (p i) = -fderiv ℝ J (z i) := fun i ↦
    stagewiseNewtonStep_fderiv_hessian_eq ht μ f h ℓ ℓT xHat0 uPast yMeas P hP Q hQ R hR (z i)
      (hf i) (hh i) (hℓ i) (hℓT i) (hns i)
  have hp_bound : ∀ i, ‖p i‖ ≤ M * ‖gradient J (z i)‖ := by
    intro i
    have h1 := hinv_bound i (p i)
    rw [hnewt i, norm_neg] at h1
    have hfd : fderiv ℝ J (z i) =
        InnerProductSpace.toDual ℝ (TrajectoryVec T t nx nu) (gradient J (z i)) :=
      ((hJ_cd i).differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.fderiv
    rw [hfd, LinearIsometryEquiv.norm_map] at h1
    exact h1
  exact global_weakWolfe_convergence hδ hσ hL hM hstep hJ_cd
    (fun i ↦ meritFunction_eventuallyEq_half_norm_sq_gradient ht μ hμ f h ℓ ℓT xHat0 uPast yMeas
      P hP Q hQ R hR (z i) (hf i) (hh i) (hℓ i) (hℓT i))
    hnewt hp_bound hnonstat hwolfe hlip
    ⟨0, by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact meritFunction_nonneg T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R _⟩

/-- Any cluster point of a sequence with `‖∇ J(z i)‖ → 0` is a stationary point of `J`. -/
theorem cluster_point_isStationaryPoint_of_tendsto_norm_gradient
    {T t nx ny nu : ℕ} {μ : ℝ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    {ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ}
    {ℓT : (Fin nx → ℝ) → ℝ}
    {xHat0 : Fin nx → ℝ} {uPast : ℕ → (Fin nu → ℝ)} {yMeas : ℕ → (Fin ny → ℝ)}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {z : ℕ → TrajectoryVec T t nx nu} {zStar : TrajectoryVec T t nx nu}
    (htend : Tendsto
      (fun i ↦ ‖gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) (z i)‖)
      atTop (𝓝 0))
    (hclust : MapClusterPt zStar atTop z)
    (hdiff : DifferentiableAt ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) zStar)
    (hcont : ContinuousAt
      (gradient (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) zStar) :
    IsStationaryPoint T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar := by
  let J := trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
  have hnorm_clust : MapClusterPt ‖gradient J zStar‖ atTop (fun i ↦ ‖gradient J (z i)‖) :=
    (hcont.norm).mapClusterPt hclust
  have : (𝓝 ‖gradient J zStar‖ ⊓ Filter.map (fun i ↦ ‖gradient J (z i)‖) atTop).NeBot :=
    hnorm_clust
  have hnorm_zero : ‖gradient J zStar‖ = 0 :=
    tendsto_nhds_unique (Filter.tendsto_id.mono_left inf_le_left)
      (Filter.tendsto_id.mono_left (inf_le_right.trans htend))
  rw [isStationaryPoint_iff, hdiff.hasGradientAt.hasFDerivAt.fderiv,
    (InnerProductSpace.toDual ℝ (TrajectoryVec T t nx nu)).map_eq_zero_iff]
  exact norm_eq_zero.mp hnorm_zero

end GlobalWeakWolfe

section LocalQuadraticConvergence

private lemma local_quadratic_convergence_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J : E → ℝ} {zStar : E}
    (hnd : TauCeti.IsNondegenerateCriticalPoint J zStar)
    {r₀ L_H : ℝ} (hr₀ : 0 < r₀) (hL_H : 0 ≤ L_H)
    (hJ_cd : ∀ y ∈ Metric.ball zStar r₀, ContDiffAt ℝ 2 J y)
    (hlip_H : ∀ u ∈ Metric.ball zStar r₀, ∀ v ∈ Metric.ball zStar r₀,
      ‖TauCeti.hessianOperator J u - TauCeti.hessianOperator J v‖ ≤ L_H * ‖u - v‖) :
    ∃ r > 0, ∃ C > 0, r ≤ r₀ ∧ C * r ≤ 1 / 2 ∧
      ∀ z ∈ Metric.ball zStar r, ∀ p : E,
        fderiv ℝ (fderiv ℝ J) z p = -fderiv ℝ J z →
        ‖(z + p) - zStar‖ ≤ C * ‖z - zStar‖ ^ 2 ∧ z + p ∈ Metric.ball zStar r := by
  rcases hnd.isInvertible_hessianOperator with ⟨e₀, he₀⟩
  let M₀ : ℝ := ‖(e₀.symm : E →L[ℝ] E)‖
  have hM₀_nonneg : 0 ≤ M₀ := norm_nonneg _
  have hH₀_bound : ∀ v : E, ‖v‖ ≤ M₀ * ‖TauCeti.hessianOperator J zStar v‖ := by
    intro v
    have hv : e₀.symm (TauCeti.hessianOperator J zStar v) = v := by
      rw [← he₀]
      exact e₀.symm_apply_apply v
    calc ‖v‖ = ‖e₀.symm (TauCeti.hessianOperator J zStar v)‖ := by rw [hv]
      _ ≤ M₀ * ‖TauCeti.hessianOperator J zStar v‖ := (e₀.symm : E →L[ℝ] E).le_opNorm _
  let C : ℝ := 2 * M₀ * L_H + 1
  have hC_pos : 0 < C := by positivity
  let r : ℝ := min r₀ (1 / (2 * C))
  have hr_pos : 0 < r := lt_min hr₀ (by positivity)
  have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
  have hCr : C * r ≤ 1 / 2 := by
    calc C * r ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  refine ⟨r, hr_pos, C, hC_pos, hr_le_r₀, hCr, fun z hz p hnewt ↦ ?_⟩
  have hz_r₀ : z ∈ Metric.ball zStar r₀ := Metric.ball_subset_ball hr_le_r₀ hz
  have hz_dist : ‖z - zStar‖ < r := by simpa [dist_eq_norm] using hz
  have hML_r : M₀ * L_H * ‖z - zStar‖ ≤ 1 / 2 := by
    have hML_le_C : M₀ * L_H ≤ C := by dsimp [C]; linarith [mul_nonneg hM₀_nonneg hL_H]
    exact (mul_le_mul hML_le_C hz_dist.le (norm_nonneg _) hC_pos.le).trans hCr
  have hHz_lower : ∀ v : E, ‖v‖ ≤ 2 * M₀ * ‖TauCeti.hessianOperator J z v‖ := by
    intro v
    have hdiff_H : ‖TauCeti.hessianOperator J zStar v - TauCeti.hessianOperator J z v‖ ≤
        L_H * ‖z - zStar‖ * ‖v‖ := by
      calc ‖(TauCeti.hessianOperator J zStar - TauCeti.hessianOperator J z) v‖
          ≤ ‖TauCeti.hessianOperator J zStar - TauCeti.hessianOperator J z‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L_H * ‖zStar - z‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (hlip_H zStar (Metric.mem_ball_self hr₀) z hz_r₀) (norm_nonneg v)
        _ = L_H * ‖z - zStar‖ * ‖v‖ := by rw [norm_sub_rev]
    have htri : ‖TauCeti.hessianOperator J zStar v‖ ≤
        ‖TauCeti.hessianOperator J z v‖ + L_H * ‖z - zStar‖ * ‖v‖ := by
      calc ‖TauCeti.hessianOperator J zStar v‖
          = ‖TauCeti.hessianOperator J z v +
              (TauCeti.hessianOperator J zStar v - TauCeti.hessianOperator J z v)‖ := by
            congr 1; abel
        _ ≤ ‖TauCeti.hessianOperator J z v‖ +
              ‖TauCeti.hessianOperator J zStar v - TauCeti.hessianOperator J z v‖ := norm_add_le _ _
        _ ≤ ‖TauCeti.hessianOperator J z v‖ + L_H * ‖z - zStar‖ * ‖v‖ := by linarith
    have hstep1 : ‖v‖ ≤ M₀ * ‖TauCeti.hessianOperator J z v‖ + M₀ * L_H * ‖z - zStar‖ * ‖v‖ := by
      calc ‖v‖ ≤ M₀ * ‖TauCeti.hessianOperator J zStar v‖ := hH₀_bound v
        _ ≤ M₀ * (‖TauCeti.hessianOperator J z v‖ + L_H * ‖z - zStar‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left htri hM₀_nonneg
        _ = M₀ * ‖TauCeti.hessianOperator J z v‖ + M₀ * L_H * ‖z - zStar‖ * ‖v‖ := by ring
    linarith [mul_le_mul_of_nonneg_right hML_r (norm_nonneg v)]
  have hseg_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, zStar + s • (z - zStar) ∈ Metric.ball zStar r₀ := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖z - zStar‖ ≤ 1 * ‖z - zStar‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖z - zStar‖ := one_mul _
      _ < r := hz_dist
      _ ≤ r₀ := hr_le_r₀
  let φ : ℝ → E := fun s ↦
    gradient J (zStar + s • (z - zStar)) - TauCeti.hessianOperator J z (zStar + s • (z - zStar))
  let dφ : ℝ → E := fun s ↦
    (TauCeti.hessianOperator J (zStar + s • (z - zStar)) - TauCeti.hessianOperator J z) (z - zStar)
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (dφ s) s := by
    intro s hs
    have hγ : HasDerivAt (fun u : ℝ ↦ zStar + u • (z - zStar)) (z - zStar) s := by
      simpa using ((hasDerivAt_id s).smul_const (z - zStar)).const_add zStar
    have hg1 := (hJ_cd _ (hseg_ball s hs)).hasDerivAt_gradient_comp hγ
    have hg2 := (TauCeti.hessianOperator J z).hasFDerivAt.comp_hasDerivAt s hγ
    exact hg1.sub hg2
  have hdφ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 : ℝ →L[ℝ] ℝ).smulRight (dφ s)‖ ≤ L_H * ‖z - zStar‖ ^ 2 := by
    intro s hs
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_H (sq_nonneg _)) fun u ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs]
    have hsub_seg : (zStar + s • (z - zStar)) - z = (s - 1) • (z - zStar) := by
      rw [sub_smul, one_smul]; abel
    have hH_diff : ‖dφ s‖ ≤ L_H * ‖z - zStar‖ ^ 2 := by
      have habs : |s - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      calc ‖dφ s‖
          ≤ ‖TauCeti.hessianOperator J (zStar + s • (z - zStar)) - TauCeti.hessianOperator J z‖ *
              ‖z - zStar‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L_H * ‖(zStar + s • (z - zStar)) - z‖) * ‖z - zStar‖ :=
            mul_le_mul_of_nonneg_right
              (hlip_H _ (hseg_ball s hs) z hz_r₀) (norm_nonneg _)
        _ = L_H * (|s - 1| * ‖z - zStar‖) * ‖z - zStar‖ := by
            rw [hsub_seg, norm_smul, Real.norm_eq_abs]
        _ ≤ L_H * (1 * ‖z - zStar‖) * ‖z - zStar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right habs (norm_nonneg _)) hL_H) (norm_nonneg _)
        _ = L_H * ‖z - zStar‖ ^ 2 := by ring
    calc |u| * ‖dφ s‖ ≤ |u| * (L_H * ‖z - zStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hH_diff (abs_nonneg u)
      _ = (L_H * ‖z - zStar‖ ^ 2) * |u| := mul_comm _ _
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun s hs ↦ (hφ_deriv s hs).hasDerivWithinAt.hasFDerivWithinAt)
    hdφ_bound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have htaylor :
      ‖gradient J z - TauCeti.hessianOperator J z (z - zStar)‖ ≤ L_H * ‖z - zStar‖ ^ 2 := by
    have hdiff_φ : φ 1 - φ 0 = gradient J z - TauCeti.hessianOperator J z (z - zStar) := by
      simp only [φ, one_smul, zero_smul, add_zero, hnd.gradient_eq_zero,
        zero_sub, map_sub]
      abel_nf
    rw [← hdiff_φ]
    simpa using hmvt
  have hnewt_op : TauCeti.hessianOperator J z p = -gradient J z := by
    apply (InnerProductSpace.toDual ℝ E).injective
    have hdual_H := DFunLike.congr_fun (TauCeti.toDual_hessianOperator J z) p
    simp only [ContinuousLinearMap.comp_apply] at hdual_H
    rw [map_neg, ← ((hJ_cd z hz_r₀).differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.fderiv]
    exact hdual_H.trans hnewt
  have hH_err : TauCeti.hessianOperator J z ((z + p) - zStar) =
      TauCeti.hessianOperator J z (z - zStar) - gradient J z := by
    have hsplit : (z + p) - zStar = (z - zStar) + p := by abel
    rw [hsplit, map_add, hnewt_op]
    abel
  have hquad_bound : ‖(z + p) - zStar‖ ≤ C * ‖z - zStar‖ ^ 2 := by
    calc ‖(z + p) - zStar‖
        ≤ 2 * M₀ * ‖TauCeti.hessianOperator J z ((z + p) - zStar)‖ := hHz_lower _
      _ = 2 * M₀ * ‖gradient J z - TauCeti.hessianOperator J z (z - zStar)‖ := by
          rw [hH_err, norm_sub_rev]
      _ ≤ 2 * M₀ * (L_H * ‖z - zStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htaylor (by positivity)
      _ = (2 * M₀ * L_H) * ‖z - zStar‖ ^ 2 := by ring
      _ ≤ C * ‖z - zStar‖ ^ 2 := by
          have h2ML : 2 * M₀ * L_H ≤ C := by dsimp [C]; linarith
          exact mul_le_mul_of_nonneg_right h2ML (sq_nonneg _)
  refine ⟨hquad_bound, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖(z + p) - zStar‖
      ≤ C * ‖z - zStar‖ ^ 2 := hquad_bound
    _ = (C * ‖z - zStar‖) * ‖z - zStar‖ := by ring
    _ ≤ (C * r) * ‖z - zStar‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz_dist.le hC_pos.le) (norm_nonneg _)
    _ ≤ (1 / 2) * ‖z - zStar‖ := mul_le_mul_of_nonneg_right hCr (norm_nonneg _)
    _ ≤ ‖z - zStar‖ := by linarith [norm_nonneg (z - zStar)]
    _ < r := hz_dist

private lemma local_quadratic_convergence_of_nondegenerate_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J : E → ℝ} {zStar : E}
    (hnd : TauCeti.IsNondegenerateCriticalPoint J zStar)
    {r₀ L_H : ℝ} (hr₀ : 0 < r₀) (hL_H : 0 ≤ L_H)
    (hJ_cd : ∀ y ∈ Metric.ball zStar r₀, ContDiffAt ℝ 2 J y)
    (hlip_H : ∀ u ∈ Metric.ball zStar r₀, ∀ v ∈ Metric.ball zStar r₀,
      ‖TauCeti.hessianOperator J u - TauCeti.hessianOperator J v‖ ≤ L_H * ‖u - v‖) :
    ∃ r > 0, ∃ C > 0, r ≤ r₀ ∧ ∀ (z p : ℕ → E),
      z 0 ∈ Metric.ball zStar r →
      (∀ i, z (i + 1) = z i + p i) →
      (∀ i, z i ∈ Metric.ball zStar r →
        fderiv ℝ (fderiv ℝ J) (z i) (p i) = -fderiv ℝ J (z i)) →
      (∀ i, z i ∈ Metric.ball zStar r) ∧
      (∀ i, ‖z i - zStar‖ ≤ (C * ‖z 0 - zStar‖) ^ (2 ^ i) / C) ∧
      Tendsto z atTop (𝓝 zStar) := by
  obtain ⟨r, hr, C, hC, hr_le_r₀, hCr, hstep_quad⟩ :=
    local_quadratic_convergence_step hnd hr₀ hL_H hJ_cd hlip_H
  refine ⟨r, hr, C, hC, hr_le_r₀, fun z p hz0 hstep hnewt ↦ ?_⟩
  have hball_all : ∀ i, z i ∈ Metric.ball zStar r := by
    intro i
    induction i with
    | zero => exact hz0
    | succ i ih =>
      rw [hstep i]
      exact (hstep_quad (z i) ih (p i) (hnewt i ih)).2
  have hrate : ∀ i, C * ‖z i - zStar‖ ≤ (C * ‖z 0 - zStar‖) ^ (2 ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : ‖z (i + 1) - zStar‖ ≤ C * ‖z i - zStar‖ ^ 2 := by
        rw [hstep i]
        exact (hstep_quad (z i) (hball_all i) (p i) (hnewt i (hball_all i))).1
      calc C * ‖z (i + 1) - zStar‖
          ≤ C * (C * ‖z i - zStar‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hC.le
        _ = (C * ‖z i - zStar‖) ^ 2 := by ring
        _ ≤ ((C * ‖z 0 - zStar‖) ^ (2 ^ i)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hC.le (norm_nonneg _)) ih 2
        _ = (C * ‖z 0 - zStar‖) ^ (2 ^ (i + 1)) := by
            rw [← pow_mul, pow_succ]
  have hdiv_rate : ∀ i, ‖z i - zStar‖ ≤ (C * ‖z 0 - zStar‖) ^ (2 ^ i) / C := fun i ↦ by
    rw [le_div_iff₀ hC, mul_comm]
    exact hrate i
  have hq_nonneg : 0 ≤ C * ‖z 0 - zStar‖ := mul_nonneg hC.le (norm_nonneg _)
  have hq_lt_one : C * ‖z 0 - zStar‖ < 1 := by
    have hz0_dist : ‖z 0 - zStar‖ < r := by simpa [dist_eq_norm] using hz0
    calc C * ‖z 0 - zStar‖ < C * r := mul_lt_mul_of_pos_left hz0_dist hC
      _ ≤ 1 / 2 := hCr
      _ < 1 := by norm_num
  have hpow_zero : Tendsto (fun i : ℕ ↦ (C * ‖z 0 - zStar‖) ^ (2 ^ i) / C) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using h1.div_const C
  have hnorm_zero : Tendsto (fun i ↦ ‖z i - zStar‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero
      (fun _ ↦ norm_nonneg _) hdiv_rate
  exact ⟨hball_all, hdiv_rate, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero⟩

/-- **Proposition 4, Part 2 (`method.tex:195-196`)** directly for undamped Algorithm 1 updates
`z (i + 1) = z i + stagewiseNewtonStep ... (z i)` near a nondegenerate critical point `zStar`
(`TauCeti.IsNondegenerateCriticalPoint J zStar`): whenever `StagewiseNonsingular` holds on
`Metric.ball zStar r₀`, iterates starting in `Metric.ball zStar r` remain in the ball, converge
to `zStar`, and satisfy `‖z i - zStar‖ ≤ (C * ‖z 0 - zStar‖) ^ (2 ^ i) / C`. -/
theorem local_quadratic_convergence_stagewiseNewton_of_nondegenerate
    {T t nx ny nu : ℕ} (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    {zStar : TrajectoryVec T t nx nu}
    (hnd : TauCeti.IsNondegenerateCriticalPoint
      (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) zStar)
    {r₀ L_H : ℝ} (hr₀ : 0 < r₀) (hL_H : 0 ≤ L_H)
    (hf : ∀ y ∈ Metric.ball zStar r₀, ∀ j < T,
      ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
        ((if hk : j < T + 1 then unpackState y ⟨j, hk⟩ else 0),
         (combineControl t uPast
           (fun r ↦ if hr : r - t < T - t then unpackControl y ⟨r - t, hr⟩ else 0) j)))
    (hh : ∀ y ∈ Metric.ball zStar r₀, ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState y ⟨j, hk⟩ else 0))
    (hℓ : ∀ y ∈ Metric.ball zStar r₀, ∀ j < T,
      ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
        ((if hk : j < T + 1 then unpackState y ⟨j, hk⟩ else 0),
         (combineControl t uPast
           (fun r ↦ if hr : r - t < T - t then unpackControl y ⟨r - t, hr⟩ else 0) j)))
    (hℓT : ∀ y ∈ Metric.ball zStar r₀, ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState y ⟨T, hk⟩ else 0))
    (hlip_H : ∀ u ∈ Metric.ball zStar r₀, ∀ v ∈ Metric.ball zStar r₀,
      ‖TauCeti.hessianOperator (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) u -
        TauCeti.hessianOperator (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) v‖ ≤
          L_H * ‖u - v‖)
    (hns : ∀ y ∈ Metric.ball zStar r₀, StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState y ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun r ↦ if hr : r - t < T - t then unpackControl y ⟨r - t, hr⟩ else 0))) :
    ∃ r > 0, ∃ C > 0, ∀ z : ℕ → TrajectoryVec T t nx nu,
      z 0 ∈ Metric.ball zStar r →
      (∀ i, z (i + 1) =
        z i + stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (z i)) →
      (∀ i, z i ∈ Metric.ball zStar r) ∧
      (∀ i, ‖z i - zStar‖ ≤ (C * ‖z 0 - zStar‖) ^ (2 ^ i) / C) ∧
      Tendsto z atTop (𝓝 zStar) := by
  let J := trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
  have hJ_cd : ∀ y ∈ Metric.ball zStar r₀, ContDiffAt ℝ 2 J y := fun y hy ↦
    contDiffAt_trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R y
      (hf y hy) (hh y hy) (hℓ y hy) (hℓT y hy)
  obtain ⟨r, hr, C, hC, hr_le_r₀, hconv⟩ :=
    local_quadratic_convergence_of_nondegenerate_aux hnd hr₀ hL_H hJ_cd hlip_H
  refine ⟨r, hr, C, hC, fun z hz0 hstep ↦ ?_⟩
  let p : ℕ → TrajectoryVec T t nx nu := fun i ↦
    stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (z i)
  refine hconv z p hz0 hstep fun i hi ↦ ?_
  have hi₀ : z i ∈ Metric.ball zStar r₀ := Metric.ball_subset_ball hr_le_r₀ hi
  exact stagewiseNewtonStep_fderiv_hessian_eq ht μ f h ℓ ℓT xHat0 uPast yMeas P hP Q hQ R hR
    (z i) (hf (z i) hi₀) (hh (z i) hi₀) (hℓ (z i) hi₀) (hℓT (z i) hi₀) (hns (z i) hi₀)

/-- Corollary of `local_quadratic_convergence_stagewiseNewton_of_nondegenerate` when
`f_j, h_j, ℓ_j, ℓ_T` are `C^3` at a stationary point `zStar` with invertible Hessian and
`StagewiseNonsingular` on a neighborhood of `zStar` (`method.tex:195-196`). -/
theorem local_quadratic_convergence_stagewiseNewton_of_contDiffAt_three
    {T t nx ny nu : ℕ} (ht : t ≤ T) (μ : ℝ)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ) (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    {zStar : TrajectoryVec T t nx nu}
    (hf3 : ∀ j < T, ContDiffAt ℝ 3 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState zStar ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun r ↦ if hr : r - t < T - t then unpackControl zStar ⟨r - t, hr⟩ else 0) j)))
    (hh3 : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 3 (h j)
      (if hk : j < T + 1 then unpackState zStar ⟨j, hk⟩ else 0))
    (hℓ3 : ∀ j < T, ContDiffAt ℝ 3 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState zStar ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun r ↦ if hr : r - t < T - t then unpackControl zStar ⟨r - t, hr⟩ else 0) j)))
    (hℓT3 : ContDiffAt ℝ 3 ℓT
      (if hk : T < T + 1 then unpackState zStar ⟨T, hk⟩ else 0))
    (hf' : fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) zStar = 0)
    (hinv : (fderiv ℝ (fderiv ℝ
      (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) zStar).IsInvertible)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hns : ∀ y ∈ Metric.ball zStar r₁, StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState y ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun r ↦ if hr : r - t < T - t then unpackControl y ⟨r - t, hr⟩ else 0))) :
    ∃ r > 0, ∃ C > 0, ∀ z : ℕ → TrajectoryVec T t nx nu,
      z 0 ∈ Metric.ball zStar r →
      (∀ i, z (i + 1) =
        z i + stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (z i)) →
      (∀ i, z i ∈ Metric.ball zStar r) ∧
      (∀ i, ‖z i - zStar‖ ≤ (C * ‖z 0 - zStar‖) ^ (2 ^ i) / C) ∧
      Tendsto z atTop (𝓝 zStar) := by
  let J := trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
  have hJ3 : ContDiffAt ℝ 3 J zStar :=
    contDiffAt_trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar hf3 hh3 hℓ3 hℓT3
  have hnd : TauCeti.IsNondegenerateCriticalPoint J zStar :=
    { contDiffAt := hJ3.of_le (by norm_num)
      fderiv_eq_zero := hf'
      isInvertible := hinv }
  have hH1 : ContDiffAt ℝ 1 (TauCeti.hessianOperator J) zStar :=
    hJ3.contDiffAt_hessianOperator (m := 1) (by norm_num)
  obtain ⟨U1, hU1_nhds, hU1_cd⟩ := hH1.contDiffOn (m := 1) le_rfl (by simp)
  have hcont_dH : ContinuousAt (fderiv ℝ (TauCeti.hessianOperator J)) zStar :=
    (hH1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hU3_nhds :
      {y | fderiv ℝ (TauCeti.hessianOperator J) y ∈
        Metric.ball (fderiv ℝ (TauCeti.hessianOperator J) zStar) 1} ∈ 𝓝 zStar :=
    hcont_dH.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  let sx : ℕ → TrajectoryVec T t nx nu → (Fin nx → ℝ) := fun k w ↦
    if hk : k < T + 1 then unpackState w ⟨k, hk⟩ else 0
  let su : ℕ → TrajectoryVec T t nx nu → (Fin nu → ℝ) := fun j w ↦
    combineControl t uPast
      (fun i ↦ if hi : i - t < T - t then unpackControl w ⟨i - t, hi⟩ else 0) j
  have hsx_cont : ∀ k, Continuous (sx k) := fun k ↦ by
    change Continuous (stateProjCLM T t nx nu k)
    exact (stateProjCLM T t nx nu k).continuous
  have hsu_cont : ∀ j, Continuous (su j) := fun j ↦ by
    by_cases hjt : j < t
    · rw [show su j = fun _ ↦ uPast j from funext fun _ ↦ combineControl_of_lt hjt uPast _]
      exact continuous_const
    · rw [show su j = ctrlFutProjCLM T t nx nu j from
        funext fun _ ↦ combineControl_of_le (Nat.le_of_not_lt hjt) uPast _]
      exact (ctrlFutProjCLM T t nx nu j).continuous
  have hev_f : ∀ᶠ y in 𝓝 zStar, ∀ j < T,
      ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2) (sx j y, su j y) := by
    have h0 := (Filter.eventually_all_finset (Finset.range T)).mpr fun j hj ↦
      eventually_contDiffAt_two_of_three (hf3 j (Finset.mem_range.mp hj))
        ((hsx_cont j).continuousAt.prodMk (hsu_cont j).continuousAt) rfl
    filter_upwards [h0] with y hy j hjT
    exact hy j (Finset.mem_range.mpr hjT)
  have hev_h : ∀ᶠ y in 𝓝 zStar, ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j) (sx j y) :=
    (Filter.eventually_all_finset (Finset.Icc 1 t)).mpr fun j hj ↦
      eventually_contDiffAt_two_of_three (hh3 j hj) (hsx_cont j).continuousAt rfl
  have hev_ℓ : ∀ᶠ y in 𝓝 zStar, ∀ j < T,
      ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2) (sx j y, su j y) := by
    have h0 := (Filter.eventually_all_finset (Finset.range T)).mpr fun j hj ↦
      eventually_contDiffAt_two_of_three (hℓ3 j (Finset.mem_range.mp hj))
        ((hsx_cont j).continuousAt.prodMk (hsu_cont j).continuousAt) rfl
    filter_upwards [h0] with y hy j hjT
    exact hy j (Finset.mem_range.mpr hjT)
  have hev_ℓT : ∀ᶠ y in 𝓝 zStar, ContDiffAt ℝ 2 ℓT (sx T y) :=
    eventually_contDiffAt_two_of_three hℓT3 (hsx_cont T).continuousAt rfl
  have hball_nhds : Metric.ball zStar r₁ ∈ 𝓝 zStar := Metric.ball_mem_nhds zStar hr₁
  have hall_nhds := Filter.inter_mem hU1_nhds (Filter.inter_mem hU3_nhds
    (Filter.inter_mem hball_nhds
      (Filter.inter_mem hev_f (Filter.inter_mem hev_h (Filter.inter_mem hev_ℓ hev_ℓT)))))
  rcases Metric.nhds_basis_ball.mem_iff.mp hall_nhds with ⟨r₀, hr₀, hball_sub⟩
  let L_H : ℝ := ‖fderiv ℝ (TauCeti.hessianOperator J) zStar‖ + 1
  have hL_H : 0 ≤ L_H := by positivity
  refine local_quadratic_convergence_stagewiseNewton_of_nondegenerate ht μ f h ℓ ℓT xHat0 uPast
    yMeas P hP Q hQ R hR hnd hr₀ hL_H
    (fun y hy ↦ (hball_sub hy).2.2.2.1)
    (fun y hy ↦ (hball_sub hy).2.2.2.2.1)
    (fun y hy ↦ (hball_sub hy).2.2.2.2.2.1)
    (fun y hy ↦ (hball_sub hy).2.2.2.2.2.2)
    (fun u hu v hv ↦ ?_)
    (fun y hy ↦ hns y (hball_sub hy).2.2.1)
  refine (convex_ball zStar r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy ↦ (((hU1_cd.mono fun _ hx ↦ (hball_sub hx).1) y hy).contDiffAt
      (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
        one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt)
    (fun y hy ↦ ?_) hv hu
  have hd : dist (fderiv ℝ (TauCeti.hessianOperator J) y)
      (fderiv ℝ (TauCeti.hessianOperator J) zStar) < 1 := (hball_sub hy).2.1
  rw [dist_eq_norm] at hd
  calc ‖fderiv ℝ (TauCeti.hessianOperator J) y‖
      ≤ ‖fderiv ℝ (TauCeti.hessianOperator J) zStar‖ +
          ‖fderiv ℝ (TauCeti.hessianOperator J) y -
            fderiv ℝ (TauCeti.hessianOperator J) zStar‖ := by
        calc ‖fderiv ℝ (TauCeti.hessianOperator J) y‖
            = ‖fderiv ℝ (TauCeti.hessianOperator J) zStar +
                (fderiv ℝ (TauCeti.hessianOperator J) y -
                  fderiv ℝ (TauCeti.hessianOperator J) zStar)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
    _ ≤ L_H := by dsimp [L_H]; linarith

end LocalQuadraticConvergence

end Proposition4

end Papers.arxiv_2206_11341
