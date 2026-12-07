module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v4), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12277.Assumptions
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Analysis.Variational.MoreauDecomposition

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Proximal Distance Majorization, Implicit Updates, and One-Step Descent (`arXiv:2210.12277v4`)

Distance majorization, scaled proximal operator characterizations, connections to Bertsekas's
incremental proximal algorithm and Moreau-envelope gradient descent, implicit gradient contraction
and progress bounds, and deterministic single-step projected-iterate recursions for
*The Stochastic Proximal Distance Algorithm* (`arXiv:2210.12277v4`).

## Main declarations

* `Papers.«arxiv-2210.12277».unconstrainedPenaltyObj`,
  `Papers.«arxiv-2210.12277».unconstrainedPenaltyObj_eq_infDist`,
  `Papers.«arxiv-2210.12277».surrogateObj`,
  `Papers.«arxiv-2210.12277».surrogateObj_self_eq`,
  `Papers.«arxiv-2210.12277».unconstrainedPenaltyObj_le_surrogateObj`: squared-distance penalty
  objective and Majorization–Minimization (MM) distance-majorization surrogate (`\eqref{eq:unc}`,
  `\eqref{obj_unconstrained}`, `\eqref{surrogate_func}`).
* `Papers.«arxiv-2210.12277».proxStep`,
  `Papers.«arxiv-2210.12277».eq_proxStep_iff_isMinOn`,
  `Papers.«arxiv-2210.12277».eq_proxStep_iff_implicit_grad`: scaled proximal map `prox_{ρ⁻¹ φ}(y)`,
  quadratic minimization characterization, and implicit gradient equivalence (`\eqref{algo_fixrho}`,
  `\eqref{imp_update_form}`, `\eqref{imp_update_1st}`).
* `Papers.«arxiv-2210.12277».bertsekas_incremental_eq_spd`,
  `Papers.«arxiv-2210.12277».moreauEnvelope_indicator_eq`,
  `Papers.«arxiv-2210.12277».gradient_moreauEnvelope_indicator_eq`,
  `Papers.«arxiv-2210.12277».convexProj_eq_sub_inv_smul_gradient_moreauEnvelope`: equivalence with
  Bertsekas's incremental proximal method (`\eqref{incre_prox_alg}`) and Moreau-envelope gradient
  representation of the squared-distance penalty (`main.tex:200–207`).
* `Papers.«arxiv-2210.12277».grad_norm_le_of_implicit_prox`,
  `Papers.«arxiv-2210.12277».norm_sub_sq_le_of_implicit_prox`,
  `Papers.«arxiv-2210.12277».proj_norm_sub_sq_step_le`,
  `Papers.«arxiv-2210.12277».norm_grad_proj_sq_le`,
  `Papers.«arxiv-2210.12277».proj_norm_sub_sq_step_smooth_le`: implicit proximal progress bounds
  (Lemma `\ref{make_prog}` (a)–(b)) and deterministic single-step projected-iterate inequalities
  (`\eqref{recursion}`, `\eqref{triangle}`, `main.tex:653`).

## Source correspondence

Read against `main.tex` (`arXiv:2210.12277v4`):

* `\eqref{eq:unc}`, `\eqref{obj_unconstrained}`, `\eqref{surrogate_func}` (lines 68, 90–101):
  `unconstrainedPenaltyObj`, `norm_sub_convexProj_eq_infDist`, `unconstrainedPenaltyObj_eq_infDist`,
  `surrogateObj`, `surrogateObj_self_eq`, `unconstrainedPenaltyObj_le_surrogateObj`.
* `\eqref{algo_fixrho}`, `\eqref{imp_update_form}`, `\eqref{imp_update_1st}` (lines 103–106,
  133–145): `proxStep`, `eq_proxStep_iff_isMinOn`, `eq_proxStep_iff_implicit_grad`,
  `proxStep_eq_sub_inv_smul_grad`.
* `\eqref{incre_prox_alg}` & lines 200–207: `bertsekas_incremental_eq_spd`,
  `bertsekas_incremental_implicit_eq_spd`, `moreauEnvelope_indicator_eq`,
  `gradient_moreauEnvelope_indicator_eq`, `convexProj_eq_sub_inv_smul_gradient_moreauEnvelope`.
* Lemma `\ref{make_prog}` (a) & (b) (lines 571–592): `grad_norm_le_of_implicit_prox`,
  `norm_sub_sq_le_of_implicit_prox`.
* `\eqref{recursion}`, `\eqref{triangle}`, & line 653 (lines 631–655):
  `proj_norm_sub_sq_step_le`, `norm_grad_proj_sq_le`, `proj_norm_sub_sq_step_smooth_le`.

Standing domain hypotheses: `0 < ρ` and nonempty closed convex `C` for the proximal update and
Euclidean projection.
-/

public section

open Filter PaperLib Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_12277

/-! ### Distance majorization (`\eqref{eq:unc}`, `\eqref{surrogate_func}`) -/

section DistanceMajorization

variable {E : Type*}

/-- Unconstrained squared-distance penalty objective
`F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θ‖ ^ 2`
(`main.tex` `\eqref{eq:unc}`, `\eqref{obj_unconstrained}`). -/
noncomputable def unconstrainedPenaltyObj [NormedAddCommGroup E]
    (ρ : ℝ) (C : Set E) (F : E → ℝ) (θ : E) : ℝ :=
  F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θ‖ ^ 2

/-- Definitional formula for `unconstrainedPenaltyObj`. -/
theorem unconstrainedPenaltyObj_def [NormedAddCommGroup E]
    (ρ : ℝ) (C : Set E) (F : E → ℝ) (θ : E) :
    unconstrainedPenaltyObj ρ C F θ =
      F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θ‖ ^ 2 := (rfl)

/-- Evaluation formula for `unconstrainedPenaltyObj`. -/
@[simp, grind =]
theorem unconstrainedPenaltyObj_apply [NormedAddCommGroup E]
    (ρ : ℝ) (C : Set E) (F : E → ℝ) (θ : E) :
    unconstrainedPenaltyObj ρ C F θ =
      F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θ‖ ^ 2 := (rfl)

/-- On a nonempty closed convex subset `C` of a Hilbert space, the distance from `θ` to its
convex projection `Optimization.convexProj C θ` equals `Metric.infDist θ C` (`main.tex:68, 88`). -/
theorem norm_sub_convexProj_eq_infDist [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (θ : E) :
    ‖θ - Optimization.convexProj C θ‖ = Metric.infDist θ C := by
  have hCh : NormedSpace.IsChebyshev C :=
    Optimization.isChebyshev_of_convex_isClosed_nonempty hCne hCcl hCconv
  rw [Optimization.convexProj_eq_chebyshevProj hCh θ]
  exact NormedSpace.norm_sub_chebyshevProj_eq_infDist hCh θ

/-- Equivalence of the projection-based unconstrained penalty objective
(`\eqref{obj_unconstrained}`) and the infimal-distance penalty objective (`\eqref{eq:unc}`) on a
nonempty closed convex subset of a Hilbert space. -/
theorem unconstrainedPenaltyObj_eq_infDist [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ : ℝ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (F : E → ℝ) (θ : E) :
    unconstrainedPenaltyObj ρ C F θ = F θ + (ρ / 2) * Metric.infDist θ C ^ 2 := by
  rw [unconstrainedPenaltyObj_apply, norm_sub_convexProj_eq_infDist hCne hCcl hCconv θ]

/-- MM distance-majorization surrogate objective
`F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θPrev‖ ^ 2`
(`main.tex` `\eqref{surrogate_func}`). -/
noncomputable def surrogateObj [NormedAddCommGroup E]
    (ρ : ℝ) (C : Set E) (F : E → ℝ) (θPrev θ : E) : ℝ :=
  F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θPrev‖ ^ 2

/-- Definitional formula for `surrogateObj`. -/
theorem surrogateObj_def [NormedAddCommGroup E]
    (ρ : ℝ) (C : Set E) (F : E → ℝ) (θPrev θ : E) :
    surrogateObj ρ C F θPrev θ =
      F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θPrev‖ ^ 2 := (rfl)

/-- Evaluation formula for `surrogateObj`. -/
@[simp, grind =]
theorem surrogateObj_apply [NormedAddCommGroup E]
    (ρ : ℝ) (C : Set E) (F : E → ℝ) (θPrev θ : E) :
    surrogateObj ρ C F θPrev θ =
      F θ + (ρ / 2) * ‖θ - Optimization.convexProj C θPrev‖ ^ 2 := (rfl)

/-- Tangency condition at `θ = θPrev`: the MM surrogate `surrogateObj ρ C F θ θ` equals
`unconstrainedPenaltyObj ρ C F θ` (`main.tex` lines 96–101). -/
theorem surrogateObj_self_eq [NormedAddCommGroup E] (ρ : ℝ) (C : Set E) (F : E → ℝ) (θ : E) :
    surrogateObj ρ C F θ θ = unconstrainedPenaltyObj ρ C F θ := (rfl)

/-- **Distance majorization (`main.tex` lines 96–101)**: for `0 ≤ ρ` and a nonempty closed convex
set `C` in a Hilbert space, `surrogateObj ρ C F θPrev` majorizes `unconstrainedPenaltyObj ρ C F`
everywhere. -/
theorem unconstrainedPenaltyObj_le_surrogateObj [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 ≤ ρ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (F : E → ℝ) (θPrev θ : E) :
    unconstrainedPenaltyObj ρ C F θ ≤ surrogateObj ρ C F θPrev θ := by
  have hpPrev : Optimization.convexProj C θPrev ∈ C :=
    Optimization.convexProj_mem hCne hCcl hCconv θPrev
  have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hCconv θ hpPrev
  rw [norm_sub_rev (Optimization.convexProj C θ) θ] at hpyth
  have hdist_sq : ‖θ - Optimization.convexProj C θ‖ ^ 2 ≤
      ‖θ - Optimization.convexProj C θPrev‖ ^ 2 := by
    nlinarith [sq_nonneg ‖Optimization.convexProj C θ - Optimization.convexProj C θPrev‖]
  rw [unconstrainedPenaltyObj_apply, surrogateObj_apply]
  have hpen : (ρ / 2) * ‖θ - Optimization.convexProj C θ‖ ^ 2 ≤
      (ρ / 2) * ‖θ - Optimization.convexProj C θPrev‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdist_sq (by positivity)
  linarith

end DistanceMajorization

/-! ### Proximal operator and implicit gradient equivalence (`\eqref{imp_update_1st}`) -/

section ProximalStep

variable {E : Type*}

/-- Scaled proximal operator `prox_{ρ⁻¹ φ}(y)` (`main.tex` `\eqref{algo_fixrho}`,
`\eqref{imp_update_1st}`), defined via `TauCeti.proximalMap` with step size `Real.toNNReal ρ⁻¹`. -/
noncomputable def proxStep [NormedAddCommGroup E] (ρ : ℝ) (φ : E → ℝ) (y : E) : E :=
  TauCeti.proximalMap (fun x ↦ (φ x : EReal)) (Real.toNNReal ρ⁻¹) y

/-- Definitional formula for `proxStep`. -/
theorem proxStep_def [NormedAddCommGroup E] (ρ : ℝ) (φ : E → ℝ) (y : E) :
    proxStep ρ φ y = TauCeti.proximalMap (fun x ↦ (φ x : EReal)) (Real.toNNReal ρ⁻¹) y := (rfl)

private lemma convex_epigraph_coe_of_convexOn [AddCommMonoid E] [Module ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ univ φ) :
    Convex ℝ {p : E × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hconv := hφ.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- **Quadratic minimization characterization of `proxStep` (`main.tex` `\eqref{algo_fixrho}`,
`\eqref{imp_update_1st}`)**: on a Hilbert space `E`, for `0 < ρ` and a continuous convex function
`φ : E → ℝ`, `x = proxStep ρ φ y` holds if and only if `x` globally minimizes
`z ↦ φ z + (ρ / 2) * ‖z - y‖ ^ 2`. -/
theorem eq_proxStep_iff_isMinOn [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ} (hρ : 0 < ρ) {φ : E → ℝ} (hφ_conv : ConvexOn ℝ univ φ) (hφ_cont : Continuous φ)
    {x y : E} :
    x = proxStep ρ φ y ↔ IsMinOn (fun z ↦ φ z + (ρ / 2) * ‖z - y‖ ^ 2) univ x := by
  have : Nonempty E := ⟨y⟩
  set τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hρ)
  have hτ_coe : (τ : ℝ) = ρ⁻¹ := Real.coe_toNNReal ρ⁻¹ (inv_nonneg.mpr hρ.le)
  have hprop : TauCeti.IsProper (fun z : E ↦ (φ z : EReal)) := TauCeti.isProper_coe φ
  have hepi : Convex ℝ {p : E × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} :=
    convex_epigraph_coe_of_convexOn hφ_conv
  have hlsc : LowerSemicontinuous (fun z : E ↦ (φ z : EReal)) :=
    (continuous_coe_real_ereal.comp hφ_cont).lowerSemicontinuous
  rw [proxStep_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    norm_sub_rev y x, norm_sub_rev y z, hτ_coe]
  have h1 : ‖x - y‖ ^ 2 / (2 * ρ⁻¹) = (ρ / 2) * ‖x - y‖ ^ 2 := by field_simp [hρ.ne']
  have h2 : ‖z - y‖ ^ 2 / (2 * ρ⁻¹) = (ρ / 2) * ‖z - y‖ ^ 2 := by field_simp [hρ.ne']
  rw [h1, h2]

private lemma mem_subdifferential_coe_iff_eq_grad [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {g : E → E} (hφ_conv : ConvexOn ℝ univ φ)
    (hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z) (x v : E) :
    v ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ z : EReal)) x ↔ v = g x := by
  constructor
  · intro hv
    rw [TauCeti.mem_subdifferential_coe_iff_isMinOn_sub] at hv
    set d : E := g x - v
    let ψ : ℝ → ℝ := fun t ↦ φ (x + t • d) - innerₗ E (x + t • d) v
    have hloc : IsLocalMin ψ 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have hvt : φ x - innerₗ E x v ≤ φ (x + t • d) - innerₗ E (x + t • d) v :=
        hv (mem_univ (x + t • d))
      simpa only [ψ, zero_smul, add_zero] using hvt
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hd_φ : HasDerivAt (fun t : ℝ ↦ φ (x + t • d)) ⟪g x, d⟫ 0 := by
      have hf0 : HasFDerivAt φ (innerSL ℝ (g x)) (x + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using hd x
      simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hd_lin : HasDerivAt (fun t : ℝ ↦ innerₗ E (x + t • d) v) ⟪d, v⟫ 0 := by
      have heq : (fun t : ℝ ↦ innerₗ E (x + t • d) v) =
          fun t : ℝ ↦ ⟪x, v⟫ + t * ⟪d, v⟫ := by
        ext t
        simp only [innerₗ_apply_apply, inner_add_left, real_inner_smul_left]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪d, v⟫).const_add ⟪x, v⟫
    have hd_ψ : HasDerivAt ψ (‖d‖ ^ 2) 0 := by
      have hsub := hd_φ.sub hd_lin
      have hval : ⟪g x, d⟫ - ⟪d, v⟫ = ‖d‖ ^ 2 := by
        rw [real_inner_comm (x := v) (y := d), ← inner_sub_left, real_inner_self_eq_norm_sq]
      rwa [hval] at hsub
    have hsq : ‖d‖ ^ 2 = 0 := IsLocalMin.hasDerivAt_eq_zero hloc hd_ψ
    have hd0 : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (sub_eq_zero.mp hd0).symm
  · rintro rfl
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    simpa only [innerₗ_apply_apply, real_inner_comm] using
      hφ_conv.add_inner_le_of_hasFDerivAt (hd x) z

/-- **Implicit first-order optimality characterization of `proxStep`
(`main.tex` `\eqref{imp_update_form}`, `\eqref{imp_update_1st}`)**: on a Hilbert space `E`, for
`0 < ρ` and a convex differentiable function `φ : E → ℝ` with Fréchet gradient `g`,
`x = proxStep ρ φ y` if and only if `x = y - ρ⁻¹ • g x`. -/
theorem eq_proxStep_iff_implicit_grad [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {φ : E → ℝ} {g : E → E}
    (hφ_conv : ConvexOn ℝ univ φ) (hφ_cont : Continuous φ)
    (hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z) {x y : E} :
    x = proxStep ρ φ y ↔ x = y - ρ⁻¹ • g x := by
  have : Nonempty E := ⟨y⟩
  set τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hρ)
  have hτ_coe : (τ : ℝ) = ρ⁻¹ := Real.coe_toNNReal ρ⁻¹ (inv_nonneg.mpr hρ.le)
  have hprop : TauCeti.IsProper (fun z : E ↦ (φ z : EReal)) := TauCeti.isProper_coe φ
  have hepi : Convex ℝ {p : E × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} :=
    convex_epigraph_coe_of_convexOn hφ_conv
  have hlsc : LowerSemicontinuous (fun z : E ↦ (φ z : EReal)) :=
    (continuous_coe_real_ereal.comp hφ_cont).lowerSemicontinuous
  rw [proxStep_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hτ,
    mem_subdifferential_coe_iff_eq_grad hφ_conv hd, hτ_coe, inv_inv]
  constructor
  · intro h
    have hsmul : ρ⁻¹ • (ρ • (y - x)) = ρ⁻¹ • g x := congrArg (ρ⁻¹ • ·) h
    rw [inv_smul_smul₀ hρ.ne'] at hsmul
    calc x = y - (y - x) := (sub_sub_cancel y x).symm
      _ = y - ρ⁻¹ • g x := by rw [hsmul]
  · intro h
    have hdiff : y - x = ρ⁻¹ • g x := eq_sub_iff_add_eq.mp h ▸ by abel
    rw [hdiff, smul_inv_smul₀ hρ.ne']

/-- Fixed-point implicit gradient equation satisfied by `proxStep ρ φ y` (`main.tex`
`\eqref{imp_update_1st}`). -/
theorem proxStep_eq_sub_inv_smul_grad [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {φ : E → ℝ} {g : E → E}
    (hφ_conv : ConvexOn ℝ univ φ) (hφ_cont : Continuous φ)
    (hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z) (y : E) :
    proxStep ρ φ y = y - ρ⁻¹ • g (proxStep ρ φ y) :=
  (eq_proxStep_iff_implicit_grad hρ hφ_conv hφ_cont hd).mp rfl

end ProximalStep

/-! ### Connections to incremental proximal methods and Moreau-envelope gradients -/

section IncrementalAndMoreauConnections

variable {E : Type*}

/-- **Connection to Bertsekas's incremental proximal method (`main.tex` `\eqref{incre_prox_alg}`)**:
setting the smooth gradient term `g = 0` and omitting the optional inner projection reduces the
two-step incremental proximal update `η = proxStep ρ φ θ`, `θNext = P_C(η - ρ⁻¹ • 0)` to the
projected stochastic proximal distance step `P_C(proxStep ρ φ θ)`. -/
theorem bertsekas_incremental_eq_spd [NormedAddCommGroup E] [Module ℝ E]
    {ρ : ℝ} {C : Set E} {φ : E → ℝ} {θ η θNext : E}
    (hη : η = proxStep ρ φ θ) (hNext : θNext = Optimization.convexProj C (η - ρ⁻¹ • (0 : E))) :
    θNext = Optimization.convexProj C (proxStep ρ φ θ) := by
  rw [hNext, smul_zero, sub_zero, hη]

/-- Implicit first-order form of the Bertsekas incremental proximal equivalence
(`\eqref{incre_prox_alg}` with `g = 0` and no inner projection). -/
theorem bertsekas_incremental_implicit_eq_spd [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {C : Set E} {φ : E → ℝ} {g : E → E}
    (hφ_conv : ConvexOn ℝ univ φ) (hφ_cont : Continuous φ)
    (hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z) {θ η θNext : E}
    (hη : η = θ - ρ⁻¹ • g η) (hNext : θNext = Optimization.convexProj C (η - ρ⁻¹ • (0 : E))) :
    θNext = Optimization.convexProj C (proxStep ρ φ θ) :=
  bertsekas_incremental_eq_spd ((eq_proxStep_iff_implicit_grad hρ hφ_conv hφ_cont hd).mpr hη) hNext

/-- Extended-real convex indicator functional `ι_C : E → EReal`, equal to `0` on `C` and `⊤`
outside `C` (`main.tex` line 407). -/
noncomputable def convexIndicatorEReal (C : Set E) (x : E) : EReal := by
  classical exact if x ∈ C then (0 : EReal) else ⊤

/-- Definitional formula for `convexIndicatorEReal`. -/
theorem convexIndicatorEReal_def (C : Set E) (x : E) :
    convexIndicatorEReal C x =
      @ite EReal (x ∈ C) (Classical.propDecidable _) (0 : EReal) ⊤ := (rfl)

/-- On `C`, `convexIndicatorEReal C` evaluates to `0`. -/
@[simp]
theorem convexIndicatorEReal_of_mem {C : Set E} {x : E} (hx : x ∈ C) :
    convexIndicatorEReal C x = 0 := by
  rw [convexIndicatorEReal_def]
  simp [hx]

/-- Outside `C`, `convexIndicatorEReal C` evaluates to `⊤`. -/
@[simp]
theorem convexIndicatorEReal_of_notMem {C : Set E} {x : E} (hx : x ∉ C) :
    convexIndicatorEReal C x = ⊤ := by
  rw [convexIndicatorEReal_def]
  simp [hx]

private lemma isProper_convexIndicatorEReal {C : Set E} (hCne : C.Nonempty) :
    TauCeti.IsProper (convexIndicatorEReal C) := by
  classical
  have heq : convexIndicatorEReal C = fun x ↦ if x ∈ C then ((0 : ℝ) : EReal) else ⊤ := by
    ext x
    by_cases hx : x ∈ C <;> simp [hx]
  rw [heq]
  exact TauCeti.isProper_ite hCne (fun _ : E ↦ (0 : ℝ))

private lemma convex_epigraph_convexIndicatorEReal [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hCconv : Convex ℝ C) :
    Convex ℝ {p : E × ℝ | convexIndicatorEReal C p.1 ≤ p.2} := by
  classical
  have heq : convexIndicatorEReal C = fun x ↦ if x ∈ C then ((0 : ℝ) : EReal) else ⊤ := by
    ext x
    by_cases hx : x ∈ C <;> simp [hx]
  rw [heq]
  exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const 0 hCconv)

private lemma lowerSemicontinuous_convexIndicatorEReal [TopologicalSpace E] {C : Set E}
    (hCcl : IsClosed C) :
    LowerSemicontinuous (convexIndicatorEReal C) := by
  intro x a ha
  by_cases ha0 : a < 0
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    change a < convexIndicatorEReal C y
    by_cases hy : y ∈ C
    · rw [convexIndicatorEReal_of_mem hy]
      exact ha0
    · rw [convexIndicatorEReal_of_notMem hy]
      exact lt_of_lt_of_le ha0 le_top
  · push Not at ha0
    have hx_not : x ∉ C := by
      intro hx
      have ha' : a < convexIndicatorEReal C x := ha
      rw [convexIndicatorEReal_of_mem hx] at ha'
      exact not_lt_of_ge ha0 ha'
    filter_upwards [hCcl.isOpen_compl.mem_nhds hx_not] with y hy
    change a < convexIndicatorEReal C y
    rw [convexIndicatorEReal_of_notMem hy]
    have ha_ne_top : a ≠ ⊤ := by
      intro hat
      have ha' : a < convexIndicatorEReal C x := ha
      rw [hat] at ha'
      exact not_top_lt ha'
    exact lt_top_iff_ne_top.mpr ha_ne_top

private lemma proximalMap_convexIndicatorEReal_eq_convexProj [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {τ : ℝ≥0} (hτ : 0 < τ) (θ : E) :
    TauCeti.proximalMap (convexIndicatorEReal C) τ θ = Optimization.convexProj C θ := by
  have hprop := isProper_convexIndicatorEReal hCne
  have hepi := convex_epigraph_convexIndicatorEReal hCconv
  have hlsc := lowerSemicontinuous_convexIndicatorEReal hCcl
  have hCh : NormedSpace.IsChebyshev C :=
    Optimization.isChebyshev_of_convex_isClosed_nonempty hCne hCcl hCconv
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  have hp_mem : Optimization.convexProj C θ ∈ C :=
    Optimization.convexProj_mem hCne hCcl hCconv θ
  rw [convexIndicatorEReal_of_mem hp_mem, zero_add]
  by_cases hz : z ∈ C
  · rw [convexIndicatorEReal_of_mem hz, zero_add,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm]
    have hle : ‖θ - Optimization.convexProj C θ‖ ≤ ‖θ - z‖ := by
      rw [Optimization.convexProj_eq_chebyshevProj hCh θ]
      exact NormedSpace.norm_sub_chebyshevProj_le hCh θ hz
    have hτ_pos : (0 : ℝ) < 2 * (τ : ℝ) := mul_pos two_pos (NNReal.coe_pos.mpr hτ)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hle 2) hτ_pos.le
  · rw [convexIndicatorEReal_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top

/-- **Moreau envelope of the convex set indicator (`main.tex:200–207`)**: on a Hilbert space `E`,
for `0 < ρ` and a nonempty closed convex set `C`, the Moreau–Yosida envelope of
`convexIndicatorEReal C` with parameter `Real.toNNReal ρ⁻¹` equals the squared-distance penalty
`q_ρ(θ) = (ρ / 2) * ‖θ - Optimization.convexProj C θ‖ ^ 2`. -/
theorem moreauEnvelope_indicator_eq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (θ : E) :
    TauCeti.moreauEnvelope (convexIndicatorEReal C) (Real.toNNReal ρ⁻¹) θ =
      (ρ / 2) * ‖θ - Optimization.convexProj C θ‖ ^ 2 := by
  set τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hρ)
  have hτ_coe : (τ : ℝ) = ρ⁻¹ := Real.coe_toNNReal ρ⁻¹ (inv_nonneg.mpr hρ.le)
  have hprop := isProper_convexIndicatorEReal hCne
  have hepi := convex_epigraph_convexIndicatorEReal hCconv
  have hlsc := lowerSemicontinuous_convexIndicatorEReal hCcl
  have hprox := proximalMap_convexIndicatorEReal_eq_convexProj hCne hCcl hCconv hτ θ
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hepi hlsc hτ θ, hprox,
    convexIndicatorEReal_of_mem (Optimization.convexProj_mem hCne hCcl hCconv θ),
    EReal.toReal_zero, zero_add, hτ_coe]
  field_simp [hρ.ne']

/-- **Gradient of the Moreau envelope of the convex set indicator (`main.tex:202`)**:
`∇ q_ρ(θ) = ρ • (θ - Optimization.convexProj C θ)`. -/
theorem gradient_moreauEnvelope_indicator_eq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (θ : E) :
    gradient (TauCeti.moreauEnvelope (convexIndicatorEReal C) (Real.toNNReal ρ⁻¹)) θ =
      ρ • (θ - Optimization.convexProj C θ) := by
  set τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hρ)
  have hτ_coe : (τ : ℝ) = ρ⁻¹ := Real.coe_toNNReal ρ⁻¹ (inv_nonneg.mpr hρ.le)
  have hprop := isProper_convexIndicatorEReal hCne
  have hepi := convex_epigraph_convexIndicatorEReal hCconv
  have hlsc := lowerSemicontinuous_convexIndicatorEReal hCcl
  have hprox := proximalMap_convexIndicatorEReal_eq_convexProj hCne hCcl hCconv hτ θ
  rw [TauCeti.gradient_moreauEnvelope hprop hepi hlsc hτ θ, hprox, hτ_coe, inv_inv]

/-- **Gradient-step representation of convex projection (`main.tex:204–207`)**:
`Optimization.convexProj C θ = θ - ρ⁻¹ • ∇ q_ρ(θ)`. -/
theorem convexProj_eq_sub_inv_smul_gradient_moreauEnvelope [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ) {C : Set E}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C) (θ : E) :
    Optimization.convexProj C θ =
      θ - ρ⁻¹ •
        gradient (TauCeti.moreauEnvelope (convexIndicatorEReal C) (Real.toNNReal ρ⁻¹)) θ := by
  rw [gradient_moreauEnvelope_indicator_eq hρ hCne hCcl hCconv θ, inv_smul_smul₀ hρ.ne',
    sub_sub_cancel]

end IncrementalAndMoreauConnections

/-! ### Implicit proximal progress bounds (`Lemma \ref{make_prog}`) and one-step descent -/

section ProgressAndOneStepRecursion

variable {E : Type*}

/-- **Lemma (`main.tex` `\ref{make_prog}` (a))**: for a convex differentiable function `φ` with
Fréchet gradient `g` and `0 < ρ`, an implicit proximal step `x = xPrev - ρ⁻¹ • g x` satisfies
`‖g x‖ ≤ ‖g xPrev‖`. -/
theorem grad_norm_le_of_implicit_prox [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) {φ : E → ℝ} {g : E → E} (hφ_conv : ConvexOn ℝ univ φ)
    (hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z) {xPrev x : E}
    (hx : x = xPrev - ρ⁻¹ • g x) :
    ‖g x‖ ≤ ‖g xPrev‖ := by
  have hdiff : xPrev - x = ρ⁻¹ • g x := by
    have hadd : x + ρ⁻¹ • g x = xPrev := (sub_eq_iff_eq_add.mp hx.symm).symm
    exact eq_sub_iff_add_eq'.mpr hadd ▸ rfl
  have h1 := hφ_conv.add_inner_le_of_hasFDerivAt (hd x) xPrev
  have h2 := hφ_conv.add_inner_le_of_hasFDerivAt (hd xPrev) x
  have hsum : ⟪g x, xPrev - x⟫ + ⟪g xPrev, x - xPrev⟫ ≤ 0 := by linarith
  have hopp : x - xPrev = -(xPrev - x) := by abel
  rw [hopp, inner_neg_right, hdiff, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hsum
  have hρ_inv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hsq_le : ‖g x‖ ^ 2 ≤ ⟪g xPrev, g x⟫ := by
    nlinarith
  have hcs : ⟪g xPrev, g x⟫ ≤ ‖g xPrev‖ * ‖g x‖ := real_inner_le_norm (g xPrev) (g x)
  have hquad : ‖g x‖ ^ 2 ≤ ‖g xPrev‖ * ‖g x‖ := hsq_le.trans hcs
  rcases eq_or_lt_of_le (norm_nonneg (g x)) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith

/-- **Lemma (`main.tex` `\ref{make_prog}` (b))**: under the hypotheses of
`grad_norm_le_of_implicit_prox`, for every reference point `y : E`,
`‖x - y‖ ^ 2 ≤ ‖xPrev - y‖ ^ 2 - (2 / ρ) * (φ x - φ y) - ‖x - xPrev‖ ^ 2`. -/
theorem norm_sub_sq_le_of_implicit_prox [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) {φ : E → ℝ} {g : E → E} (hφ_conv : ConvexOn ℝ univ φ)
    (hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z) {xPrev x : E}
    (hx : x = xPrev - ρ⁻¹ • g x) (y : E) :
    ‖x - y‖ ^ 2 ≤ ‖xPrev - y‖ ^ 2 - (2 / ρ) * (φ x - φ y) - ‖x - xPrev‖ ^ 2 := by
  have hdiff : xPrev - x = ρ⁻¹ • g x := by
    calc xPrev - x = (x + ρ⁻¹ • g x) - x := by rw [← sub_eq_iff_eq_add.mp hx.symm]
      _ = ρ⁻¹ • g x := add_sub_cancel_left _ _
  have hexp : ‖xPrev - y‖ ^ 2 =
      ‖xPrev - x‖ ^ 2 + 2 * ⟪xPrev - x, x - y⟫ + ‖x - y‖ ^ 2 := by
    rw [show xPrev - y = (xPrev - x) + (x - y) by abel, norm_add_sq_real]
  rw [norm_sub_rev xPrev x, hdiff, real_inner_smul_left] at hexp
  have hconv := hφ_conv.add_inner_le_of_hasFDerivAt (hd x) y
  have hinner_opp : ⟪g x, x - y⟫ = -⟪g x, y - x⟫ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right]
  have h2ρ_nonneg : 0 ≤ 2 / ρ := by positivity
  have hsub_le : φ x - φ y ≤ ⟪g x, x - y⟫ := by linarith
  have hmul_le : (2 / ρ) * (φ x - φ y) ≤ 2 * (ρ⁻¹ * ⟪g x, x - y⟫) := by
    have heq : 2 * (ρ⁻¹ * ⟪g x, x - y⟫) = (2 / ρ) * ⟪g x, x - y⟫ := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsub_le h2ρ_nonneg
  linarith

/-- **Deterministic single-step projected recursion (`main.tex` `\eqref{recursion}`,
lines 631–641)**: for `0 < ρ`, a nonempty closed convex set `C` in a Hilbert space `E`,
`θstar ∈ C`, convex differentiable `φ`, and implicit projected step
`θ = P_C(θPrev) - ρ⁻¹ • g θ`,
`‖P_C(θ) - θstar‖ ^ 2 ≤ ‖P_C(θPrev) - θstar‖ ^ 2 - (2 / ρ) * (φ (P_C(θPrev)) - φ θstar) +
(2 / ρ ^ 2) * ‖g (P_C(θPrev))‖ ^ 2`. -/
theorem proj_norm_sub_sq_step_le [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ} (hρ : 0 < ρ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {θstar : E} (hθstar : θstar ∈ C) {φ : E → ℝ} {g : E → E}
    (hφ_conv : ConvexOn ℝ univ φ) (hd : ∀ z : E, HasFDerivAt φ (innerSL ℝ (g z)) z)
    {θPrev θ : E} (hθ : θ = Optimization.convexProj C θPrev - ρ⁻¹ • g θ) :
    ‖Optimization.convexProj C θ - θstar‖ ^ 2 ≤
      ‖Optimization.convexProj C θPrev - θstar‖ ^ 2 -
        (2 / ρ) * (φ (Optimization.convexProj C θPrev) - φ θstar) +
        (2 / ρ ^ 2) * ‖g (Optimization.convexProj C θPrev)‖ ^ 2 := by
  set pPrev := Optimization.convexProj C θPrev
  set p := Optimization.convexProj C θ
  have hproj_ne : ‖p - θstar‖ ^ 2 ≤ ‖θ - θstar‖ ^ 2 := by
    have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hCconv θ hθstar
    linarith [sq_nonneg ‖p - θ‖]
  have hprog_b := norm_sub_sq_le_of_implicit_prox hρ hφ_conv hd hθ θstar
  have hprog_a : ‖g θ‖ ≤ ‖g pPrev‖ := grad_norm_le_of_implicit_prox hρ hφ_conv hd hθ
  have hpPrev_sub : pPrev - θ = ρ⁻¹ • g θ := by
    calc pPrev - θ = (θ + ρ⁻¹ • g θ) - θ := by rw [← sub_eq_iff_eq_add.mp hθ.symm]
      _ = ρ⁻¹ • g θ := add_sub_cancel_left _ _
  have hconv_step : φ pPrev - φ θ ≤ ρ⁻¹ * ⟪g pPrev, g θ⟫ := by
    have hc := hφ_conv.add_inner_le_of_hasFDerivAt (hd pPrev) θ
    have hopp : ⟪g pPrev, pPrev - θ⟫ = -⟪g pPrev, θ - pPrev⟫ := by
      rw [show pPrev - θ = -(θ - pPrev) by abel, inner_neg_right]
    rw [hpPrev_sub, real_inner_smul_right] at hopp
    linarith
  have hcs : ⟪g pPrev, g θ⟫ ≤ ‖g pPrev‖ ^ 2 := by
    calc ⟪g pPrev, g θ⟫ ≤ ‖g pPrev‖ * ‖g θ‖ := real_inner_le_norm (g pPrev) (g θ)
      _ ≤ ‖g pPrev‖ * ‖g pPrev‖ :=
        mul_le_mul_of_nonneg_left hprog_a (norm_nonneg (g pPrev))
      _ = ‖g pPrev‖ ^ 2 := (sq ‖g pPrev‖).symm
  have hρ_inv_nonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have h2ρ_nonneg : 0 ≤ 2 / ρ := by positivity
  have hgap : (2 / ρ) * (φ pPrev - φ θ) ≤ (2 / ρ ^ 2) * ‖g pPrev‖ ^ 2 := by
    have h1 : φ pPrev - φ θ ≤ ρ⁻¹ * ‖g pPrev‖ ^ 2 :=
      hconv_step.trans (mul_le_mul_of_nonneg_left hcs hρ_inv_nonneg)
    have h2 : (2 / ρ) * (φ pPrev - φ θ) ≤ (2 / ρ) * (ρ⁻¹ * ‖g pPrev‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 h2ρ_nonneg
    have hcoeff : (2 / ρ) * (ρ⁻¹ * ‖g pPrev‖ ^ 2) = (2 / ρ ^ 2) * ‖g pPrev‖ ^ 2 := by
      field_simp [hρ.ne']
    rwa [hcoeff] at h2
  have hsplit : (2 / ρ) * (φ θ - φ θstar) =
      (2 / ρ) * (φ pPrev - φ θstar) - (2 / ρ) * (φ pPrev - φ θ) := by ring
  linarith [sq_nonneg ‖θ - pPrev‖]

/-- **Triangle + `L`-smoothness gradient norm bound (`main.tex` `\eqref{triangle}`,
lines 643–648)**: if `g` is `L`-Lipschitz (`TauCeti.HasLipschitzGrad L φ g`), then
`‖g (P_C(θPrev))‖ ^ 2 ≤ 2 * (‖g θstar‖ ^ 2 + L ^ 2 * ‖P_C(θPrev) - θstar‖ ^ 2)`. -/
theorem norm_grad_proj_sq_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {φ : E → ℝ} {g : E → E} (hLip : TauCeti.HasLipschitzGrad L φ g)
    (C : Set E) (θPrev θstar : E) :
    ‖g (Optimization.convexProj C θPrev)‖ ^ 2 ≤
      2 * (‖g θstar‖ ^ 2 + L ^ 2 * ‖Optimization.convexProj C θPrev - θstar‖ ^ 2) := by
  set pPrev := Optimization.convexProj C θPrev
  have htri : ‖g pPrev‖ ≤ ‖g θstar‖ + L * ‖pPrev - θstar‖ := by
    calc ‖g pPrev‖ = ‖g θstar + (g pPrev - g θstar)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g θstar‖ + ‖g pPrev - g θstar‖ := norm_add_le _ _
      _ ≤ ‖g θstar‖ + L * ‖pPrev - θstar‖ := by
        linarith [hLip.lipschitz pPrev θstar]
  have hsq : ‖g pPrev‖ ^ 2 ≤ (‖g θstar‖ + L * ‖pPrev - θstar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hyoung : (‖g θstar‖ + L * ‖pPrev - θstar‖) ^ 2 ≤
      2 * (‖g θstar‖ ^ 2 + L ^ 2 * ‖pPrev - θstar‖ ^ 2) := by
    have hmul : (L * ‖pPrev - θstar‖) ^ 2 = L ^ 2 * ‖pPrev - θstar‖ ^ 2 := mul_pow _ _ 2
    nlinarith [sq_nonneg (‖g θstar‖ - L * ‖pPrev - θstar‖)]
  exact hsq.trans hyoung

/-- **Deterministic smooth single-step projected recursion (`main.tex` line 653)**:
combining `proj_norm_sub_sq_step_le` (`\eqref{recursion}`) and `norm_grad_proj_sq_le`
(`\eqref{triangle}`) under `TauCeti.HasLipschitzGrad L φ g` yields
`‖P_C(θ) - θstar‖ ^ 2 ≤ (1 + 4 * L ^ 2 / ρ ^ 2) * ‖P_C(θPrev) - θstar‖ ^ 2 -
(2 / ρ) * (φ (P_C(θPrev)) - φ θstar) + (4 / ρ ^ 2) * ‖g θstar‖ ^ 2`. -/
theorem proj_norm_sub_sq_step_smooth_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ L : ℝ} (hρ : 0 < ρ) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {θstar : E} (hθstar : θstar ∈ C) {φ : E → ℝ} {g : E → E}
    (hφ_conv : ConvexOn ℝ univ φ) (hLip : TauCeti.HasLipschitzGrad L φ g)
    {θPrev θ : E} (hθ : θ = Optimization.convexProj C θPrev - ρ⁻¹ • g θ) :
    ‖Optimization.convexProj C θ - θstar‖ ^ 2 ≤
      (1 + 4 * L ^ 2 / ρ ^ 2) * ‖Optimization.convexProj C θPrev - θstar‖ ^ 2 -
        (2 / ρ) * (φ (Optimization.convexProj C θPrev) - φ θstar) +
        (4 / ρ ^ 2) * ‖g θstar‖ ^ 2 := by
  have hrec := proj_norm_sub_sq_step_le hρ hCne hCcl hCconv hθstar hφ_conv hLip.hasFDerivAt hθ
  have htri := norm_grad_proj_sq_le hLip C θPrev θstar
  have hcoeff_nonneg : 0 ≤ 2 / ρ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left htri hcoeff_nonneg
  have hident : (2 / ρ ^ 2) *
      (2 * (‖g θstar‖ ^ 2 + L ^ 2 * ‖Optimization.convexProj C θPrev - θstar‖ ^ 2)) =
      (4 * L ^ 2 / ρ ^ 2) * ‖Optimization.convexProj C θPrev - θstar‖ ^ 2 +
        (4 / ρ ^ 2) * ‖g θstar‖ ^ 2 := by
    field_simp [hρ.ne']
    ring
  rw [hident] at hmul
  linarith

end ProgressAndOneStepRecursion

end Papers.arxiv_2210_12277
