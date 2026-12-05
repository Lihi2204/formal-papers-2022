module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Censi, Emilio Frazzoli, Jonathan Lorand, and Gioele Zardini,
"Categorification of Negative Information using Enrichment",
arXiv:2207.13589 (EPTCS 380, 2023, pp. 22-40, doi:10.4204/EPTCS.380.2),
https://arxiv.org/abs/2207.13589.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_13589.Nategory

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mountain Hiking Category (`Berg`)

This module formalizes the embedded `C¹` mountain surface $\mathbb{M}_h \subset \mathbb{R}^3$,
its tangent bundle $T\mathbb{M}_h$, the category $\mathbf{Berg}_{h,\sigma}$ of `C¹` hiking paths
satisfying steepness constraints `[σL, σU]`, Euclidean arc length and its additivity under path
concatenation, and explicit linear-slope path witnesses.

## Main declarations

- `Papers.arxiv_2207_13589.Berg.mountainEmbed`, `Papers.arxiv_2207_13589.Berg.Mountain`,
  `Papers.arxiv_2207_13589.Berg.BergObj`, `Papers.arxiv_2207_13589.Berg`: the embedded `C¹`
  mountain surface $\mathbb{M}_h \subset \mathbb{R}^3$, its tangent bundle $T\mathbb{M}_h$, and
  the category object type `Berg h σL σU`.
- `Papers.arxiv_2207_13589.Berg.steepness`,
  `Papers.arxiv_2207_13589.Berg.steepness_mem_Icc_iff`:
  steepness $v_z / \sqrt{v_x^2 + v_y^2}$ of a velocity vector.
- `Papers.arxiv_2207_13589.Berg.BergPath`, `Papers.arxiv_2207_13589.Berg.BergHom`,
  `Papers.arxiv_2207_13589.Berg.instCategory`: `C¹` paths on $\mathbb{M}_h$ with prescribed
  endpoint positions and velocities, nonvanishing horizontal speed, and steepness in
  `[σL, σU]`, forming a category with trivial zero-duration paths as identities and path
  concatenation as composition.
- `Papers.arxiv_2207_13589.Berg.BergHom.length`,
  `Papers.arxiv_2207_13589.Berg.BergHom.length_nonneg`,
  `Papers.arxiv_2207_13589.Berg.length_id`, `Papers.arxiv_2207_13589.Berg.length_comp`:
  Euclidean arc length and its additivity under composition.
- `Papers.arxiv_2207_13589.Berg.linearObj`, `Papers.arxiv_2207_13589.Berg.flatObj`,
  `Papers.arxiv_2207_13589.Berg.linearXPath`, `Papers.arxiv_2207_13589.Berg.flatXHom`:
  explicit `C¹` straight-line paths on linear and flat mountain surfaces.

## Source correspondence

All references are to `arXiv:2207.13589`:

- `50-berg-ex.tex`: , , .

## Formalization Notes

None in this module; see `README.md#formalization-notes` for errata in `50-berg-ex.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13589

open CategoryTheory MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Berg

section Manifold

/-- The graph embedding `(x, y) ↦ (x, y, h(x, y))` of an elevation function `h : ℝ × ℝ → ℝ`
into three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
def mountainEmbed (h : (ℝ × ℝ) → ℝ) (xy : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[xy.1, xy.2, h xy]

theorem mountainEmbed_def (h : (ℝ × ℝ) → ℝ) (xy : ℝ × ℝ) :
    mountainEmbed h xy = !₂[xy.1, xy.2, h xy] := rfl

@[simp]
theorem mountainEmbed_apply_zero (h : (ℝ × ℝ) → ℝ) (xy : ℝ × ℝ) :
    mountainEmbed h xy 0 = xy.1 := rfl

@[simp]
theorem mountainEmbed_apply_one (h : (ℝ × ℝ) → ℝ) (xy : ℝ × ℝ) :
    mountainEmbed h xy 1 = xy.2 := rfl

@[simp]
theorem mountainEmbed_apply_two (h : (ℝ × ℝ) → ℝ) (xy : ℝ × ℝ) :
    mountainEmbed h xy 2 = h xy := rfl

/-- The embedded mountain surface $\mathbb{M}_h \subset \mathbb{R}^3$. -/
def Mountain (h : (ℝ × ℝ) → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range (mountainEmbed h)

theorem mountain_def (h : (ℝ × ℝ) → ℝ) :
    Mountain h = Set.range (mountainEmbed h) := rfl

@[simp]
theorem mem_mountain_iff (h : (ℝ × ℝ) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ Mountain h ↔ p 2 = h (p 0, p 1) := by
  constructor
  · rintro ⟨xy, rfl⟩
    rfl
  · intro hp
    refine ⟨(p 0, p 1), ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hp.symm

/-- A point `(pos, vel)` of the tangent bundle $T\mathbb{M}_h$ of the embedded `C¹` mountain
surface `z = h(x, y)`. -/
@[ext]
structure BergObj (h : (ℝ × ℝ) → ℝ) where
  /-- Position vector in `ℝ³` lying on the mountain surface `z = h(x, y)`. -/
  pos : EuclideanSpace ℝ (Fin 3)
  /-- Tangent velocity vector in `ℝ³` satisfying `v_z = dh(p_x, p_y)(v_x, v_y)`. -/
  vel : EuclideanSpace ℝ (Fin 3)
  /-- The position lies on the graph `z = h(x, y)`. -/
  onMountain : pos 2 = h (pos 0, pos 1)
  /-- The velocity lies in the tangent plane of the graph `z = h(x, y)`. -/
  isTangent : vel 2 = fderiv ℝ h (pos 0, pos 1) (vel 0, vel 1)

theorem BergObj.pos_mem_mountain {h : (ℝ × ℝ) → ℝ} (a : BergObj h) :
    a.pos ∈ Mountain h :=
  (mem_mountain_iff h a.pos).mpr a.onMountain

/-- For a `C¹` elevation function `h`, the velocity of any `C¹` curve lying on the mountain
surface automatically satisfies the tangent-plane condition of `BergObj`. -/
theorem derivWithin_isTangent_of_contDiff {h : (ℝ × ℝ) → ℝ} (hh : ContDiff ℝ 1 h)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {τ : ℝ} (hτ : 0 < τ)
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 τ))
    (hon : ∀ t ∈ Icc 0 τ, γ t 2 = h (γ t 0, γ t 1)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    derivWithin γ (Icc 0 τ) t 2 =
      fderiv ℝ h (γ t 0, γ t 1) (derivWithin γ (Icc 0 τ) t 0, derivWithin γ (Icc 0 τ) t 1) := by
  let π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 0
  let π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 1
  let π₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 2
  have hdγ : HasDerivWithinAt γ (derivWithin γ (Icc 0 τ) t) (Icc 0 τ) t :=
    (hγ.differentiableOn_one t ht).hasDerivWithinAt
  have hd₀ : HasDerivWithinAt (fun s ↦ γ s 0) (derivWithin γ (Icc 0 τ) t 0) (Icc 0 τ) t := by
    simpa [Function.comp_def, π₀] using π₀.hasFDerivAt.comp_hasDerivWithinAt t hdγ
  have hd₁ : HasDerivWithinAt (fun s ↦ γ s 1) (derivWithin γ (Icc 0 τ) t 1) (Icc 0 τ) t := by
    simpa [Function.comp_def, π₁] using π₁.hasFDerivAt.comp_hasDerivWithinAt t hdγ
  have hd₂ : HasDerivWithinAt (fun s ↦ γ s 2) (derivWithin γ (Icc 0 τ) t 2) (Icc 0 τ) t := by
    simpa [Function.comp_def, π₂] using π₂.hasFDerivAt.comp_hasDerivWithinAt t hdγ
  have hdh : HasFDerivAt h (fderiv ℝ h (γ t 0, γ t 1)) (γ t 0, γ t 1) :=
    (hh.differentiable one_ne_zero (γ t 0, γ t 1)).hasFDerivAt
  have hdcomp : HasDerivWithinAt (fun s ↦ h (γ s 0, γ s 1))
      (fderiv ℝ h (γ t 0, γ t 1) (derivWithin γ (Icc 0 τ) t 0, derivWithin γ (Icc 0 τ) t 1))
      (Icc 0 τ) t := by
    simpa [Function.comp_def] using hdh.comp_hasDerivWithinAt t (hd₀.prodMk hd₁)
  have hd₂' : HasDerivWithinAt (fun s ↦ γ s 2)
      (fderiv ℝ h (γ t 0, γ t 1) (derivWithin γ (Icc 0 τ) t 0, derivWithin γ (Icc 0 τ) t 1))
      (Icc 0 τ) t :=
    hdcomp.congr hon (hon t ht)
  exact (hd₂.derivWithin (uniqueDiffOn_Icc hτ t ht)).symm.trans
    (hd₂'.derivWithin (uniqueDiffOn_Icc hτ t ht))

/-- Steepness $s(v) := v_z / \sqrt{v_x^2 + v_y^2}$ of a velocity vector in `ℝ³`. -/
noncomputable def steepness (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v 2 / Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)

theorem steepness_def (v : EuclideanSpace ℝ (Fin 3)) :
    steepness v = v 2 / Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := rfl

theorem steepness_mem_Icc_iff {v : EuclideanSpace ℝ (Fin 3)}
    (hv : (v 0) ^ 2 + (v 1) ^ 2 ≠ 0) {σL σU : ℝ} :
    steepness v ∈ Icc σL σU ↔
      σL * Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) ≤ v 2 ∧
        v 2 ≤ σU * Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := by
  have hpos : 0 < Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hv.symm)
  rw [mem_Icc, steepness_def, le_div_iff₀ hpos, div_le_iff₀ hpos]

end Manifold

end Berg

/-- Objects of the category $\mathbf{Berg}_{h,\sigma}$ with fixed elevation function `h` and
steepness bounds `[σL, σU]`. -/
@[ext]
structure Berg (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) where
  /-- Underlying tangent-bundle point in $T\mathbb{M}_h$. -/
  obj : Berg.BergObj h

namespace Berg

section Paths

private lemma contDiffOn_concat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₂ : ℝ → E} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (h1 : ContDiffOn ℝ 1 γ₁ (Icc 0 τ₁)) (h2 : ContDiffOn ℝ 1 γ₂ (Icc 0 τ₂))
    (h_pos : γ₁ τ₁ = γ₂ 0)
    (h_vel : derivWithin γ₁ (Icc 0 τ₁) τ₁ = derivWithin γ₂ (Icc 0 τ₂) 0) :
    let γ := fun t ↦ if t ≤ τ₁ then γ₁ t else γ₂ (t - τ₁)
    ContDiffOn ℝ 1 γ (Icc 0 (τ₁ + τ₂)) ∧
    (∀ t ∈ Icc 0 τ₁,
      derivWithin γ (Icc 0 (τ₁ + τ₂)) t = derivWithin γ₁ (Icc 0 τ₁) t) ∧
    (∀ t ∈ Icc τ₁ (τ₁ + τ₂),
      derivWithin γ (Icc 0 (τ₁ + τ₂)) t = derivWithin γ₂ (Icc 0 τ₂) (t - τ₁)) := by
  intro γ
  have hγ_left : EqOn γ γ₁ (Icc 0 τ₁) := fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ht.2 hnot
  have hγ_right : EqOn γ (fun t ↦ γ₂ (t - τ₁)) (Icc τ₁ (τ₁ + τ₂)) := fun t ht ↦ by
    dsimp only [γ]
    by_cases hle : t ≤ τ₁
    · have heq : t = τ₁ := le_antisymm hle ht.1
      subst heq
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), sub_self, h_pos]
    · exact ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hle
  have h_left_Icc : ∀ t ∈ Icc 0 τ₁,
      HasDerivWithinAt γ (derivWithin γ₁ (Icc 0 τ₁) t) (Icc 0 τ₁) t := fun t ht ↦
    ((h1.differentiableOn_one t ht).hasDerivWithinAt).congr hγ_left (hγ_left ht)
  have h_right_Icc : ∀ t ∈ Icc τ₁ (τ₁ + τ₂),
      HasDerivWithinAt γ (derivWithin γ₂ (Icc 0 τ₂) (t - τ₁)) (Icc τ₁ (τ₁ + τ₂)) t := by
    intro t ht
    have h_maps : MapsTo (fun s : ℝ ↦ s - τ₁) (Icc τ₁ (τ₁ + τ₂)) (Icc 0 τ₂) := fun s hs ↦
      ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add'.mpr hs.2⟩
    have hd2 := (h2.differentiableOn_one (t - τ₁) (h_maps ht)).hasDerivWithinAt
    have hd_shift : HasDerivWithinAt (fun s ↦ γ₂ (s - τ₁))
        (derivWithin γ₂ (Icc 0 τ₂) (t - τ₁)) (Icc τ₁ (τ₁ + τ₂)) t := by
      simpa [Function.comp_def, smul_eq_mul] using
        HasDerivWithinAt.scomp (𝕜 := ℝ) t hd2 ((hasDerivWithinAt_id t _).sub_const τ₁) h_maps
    exact hd_shift.congr hγ_right (hγ_right ht)
  have h_union : Icc 0 τ₁ ∪ Icc τ₁ (τ₁ + τ₂) = Icc 0 (τ₁ + τ₂) :=
    Icc_union_Icc_eq_Icc hτ₁.le (le_add_of_nonneg_right hτ₂.le)
  have h_left_full : ∀ t ∈ Icc 0 τ₁,
      HasDerivWithinAt γ (derivWithin γ₁ (Icc 0 τ₁) t) (Icc 0 (τ₁ + τ₂)) t := by
    intro t ht
    by_cases hlt : t < τ₁
    · refine (h_left_Icc t ht).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 (τ₁ + τ₂)) (Iio_mem_nhds hlt))
        fun s hs ↦ ⟨hs.1.1, hs.2.le⟩
    · have heq : t = τ₁ := le_antisymm ht.2 (le_of_not_gt hlt)
      subst heq
      have hr := h_right_Icc t ⟨le_rfl, le_add_of_nonneg_right hτ₂.le⟩
      rw [sub_self, ← h_vel] at hr
      rw [← h_union]
      exact (h_left_Icc t ht).union hr
  have h_right_full : ∀ t ∈ Icc τ₁ (τ₁ + τ₂),
      HasDerivWithinAt γ (derivWithin γ₂ (Icc 0 τ₂) (t - τ₁)) (Icc 0 (τ₁ + τ₂)) t := by
    intro t ht
    by_cases hgt : τ₁ < t
    · refine (h_right_Icc t ht).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 (τ₁ + τ₂)) (Ioi_mem_nhds hgt))
        fun s hs ↦ ⟨hs.2.le, hs.1.2⟩
    · have heq : t = τ₁ := le_antisymm (le_of_not_gt hgt) ht.1
      subst heq
      have hl := h_left_Icc t ⟨hτ₁.le, le_rfl⟩
      rw [sub_self, ← h_vel, ← h_union]
      exact hl.union (by simpa [sub_self, h_vel] using h_right_Icc t ht)
  have hud : UniqueDiffOn ℝ (Icc 0 (τ₁ + τ₂)) := uniqueDiffOn_Icc (add_pos hτ₁ hτ₂)
  have h_deriv_left : ∀ t ∈ Icc 0 τ₁,
      derivWithin γ (Icc 0 (τ₁ + τ₂)) t = derivWithin γ₁ (Icc 0 τ₁) t := fun t ht ↦
    (h_left_full t ht).derivWithin (hud t ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hτ₂.le)⟩)
  have h_deriv_right : ∀ t ∈ Icc τ₁ (τ₁ + τ₂),
      derivWithin γ (Icc 0 (τ₁ + τ₂)) t = derivWithin γ₂ (Icc 0 τ₂) (t - τ₁) := fun t ht ↦
    (h_right_full t ht).derivWithin (hud t ⟨hτ₁.le.trans ht.1, ht.2⟩)
  have h_diff_full : DifferentiableOn ℝ γ (Icc 0 (τ₁ + τ₂)) := fun t ht ↦
    (le_total t τ₁).elim (fun hle ↦ (h_left_full t ⟨ht.1, hle⟩).differentiableWithinAt)
      (fun hge ↦ (h_right_full t ⟨hge, ht.2⟩).differentiableWithinAt)
  have h_cont_left : ContinuousOn (derivWithin γ (Icc 0 (τ₁ + τ₂))) (Icc 0 τ₁) :=
    (h1.continuousOn_derivWithin (uniqueDiffOn_Icc hτ₁) le_rfl).congr h_deriv_left
  have h2_shift_cont :
      ContinuousOn (fun t ↦ derivWithin γ₂ (Icc 0 τ₂) (t - τ₁)) (Icc τ₁ (τ₁ + τ₂)) :=
    (h2.continuousOn_derivWithin (uniqueDiffOn_Icc hτ₂) le_rfl).comp
      (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  have h_cont_right : ContinuousOn (derivWithin γ (Icc 0 (τ₁ + τ₂))) (Icc τ₁ (τ₁ + τ₂)) :=
    h2_shift_cont.congr h_deriv_right
  have h_cont_full : ContinuousOn (derivWithin γ (Icc 0 (τ₁ + τ₂))) (Icc 0 (τ₁ + τ₂)) := by
    have h_u := h_cont_left.union_of_isClosed h_cont_right isClosed_Icc isClosed_Icc
    rwa [h_union] at h_u
  exact ⟨(contDiffOn_one_iff_derivWithin hud).mpr ⟨h_diff_full, h_cont_full⟩,
    h_deriv_left, h_deriv_right⟩

/-- A nontrivial `C¹` path on $\mathbb{M}_h$ parameterized on `[0, duration]` with `0 < duration`,
canonically extended by constants outside `[0, duration]`, with nonvanishing horizontal velocity
and steepness in `[σL, σU]`. -/
@[ext]
structure BergPath (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) (a b : BergObj h) where
  /-- Duration `τ > 0` of the path. -/
  duration : ℝ
  /-- Strict positivity of the duration. -/
  duration_pos : 0 < duration
  /-- Path curve `ℝ → ℝ³`, constant equal to `a.pos` on `(-∞, 0]` and `b.pos` on `[τ, +∞)`. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The curve is `C¹` on `[0, duration]`. -/
  contDiffOn : ContDiffOn ℝ 1 curve (Icc 0 duration)
  /-- Constant extension to the left of `0`. -/
  const_left : ∀ t ≤ 0, curve t = a.pos
  /-- Constant extension to the right of `duration`. -/
  const_right : ∀ t ≥ duration, curve t = b.pos
  /-- Every point along `[0, duration]` lies on the mountain surface. -/
  onMountain : ∀ t ∈ Icc 0 duration, (curve t) 2 = h ((curve t) 0, (curve t) 1)
  /-- Initial velocity matches `a.vel`. -/
  start_vel : derivWithin curve (Icc 0 duration) 0 = a.vel
  /-- Terminal velocity matches `b.vel`. -/
  end_vel : derivWithin curve (Icc 0 duration) duration = b.vel
  /-- Nonvanishing horizontal velocity at every time in `[0, duration]`. -/
  horiz_nonzero : ∀ t ∈ Icc 0 duration,
    (derivWithin curve (Icc 0 duration) t 0) ^ 2 +
      (derivWithin curve (Icc 0 duration) t 1) ^ 2 ≠ 0
  /-- Steepness stays within `[σL, σU]` at every time in `[0, duration]`. -/
  steepness_mem : ∀ t ∈ Icc 0 duration,
    steepness (derivWithin curve (Icc 0 duration) t) ∈ Icc σL σU

namespace BergPath

private lemma concat_spec {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : BergObj h}
    (p₁ : BergPath h σL σU a b) (p₂ : BergPath h σL σU b c) :
    let γ := fun t ↦ if t ≤ p₁.duration then p₁.curve t else p₂.curve (t - p₁.duration)
    ContDiffOn ℝ 1 γ (Icc 0 (p₁.duration + p₂.duration)) ∧
    (∀ t ∈ Icc 0 p₁.duration,
      derivWithin γ (Icc 0 (p₁.duration + p₂.duration)) t =
        derivWithin p₁.curve (Icc 0 p₁.duration) t) ∧
    (∀ t ∈ Icc p₁.duration (p₁.duration + p₂.duration),
      derivWithin γ (Icc 0 (p₁.duration + p₂.duration)) t =
        derivWithin p₂.curve (Icc 0 p₂.duration) (t - p₁.duration)) :=
  contDiffOn_concat p₁.duration_pos p₂.duration_pos p₁.contDiffOn p₂.contDiffOn
    (by rw [p₁.const_right p₁.duration le_rfl, p₂.const_left 0 le_rfl])
    (by rw [p₁.end_vel, p₂.start_vel])

/-- Concatenation of two nontrivial `BergPath`s `p₁ : a → b` and `p₂ : b → c`. -/
noncomputable def concat {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : BergObj h}
    (p₁ : BergPath h σL σU a b) (p₂ : BergPath h σL σU b c) :
    BergPath h σL σU a c where
  duration := p₁.duration + p₂.duration
  duration_pos := add_pos p₁.duration_pos p₂.duration_pos
  curve t := if t ≤ p₁.duration then p₁.curve t else p₂.curve (t - p₁.duration)
  contDiffOn := by exact (concat_spec p₁ p₂).1
  const_left t ht := by
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (ht.trans p₁.duration_pos.le) hnot]
    exact p₁.const_left t ht
  const_right t ht := by
    have hgt : ¬ t ≤ p₁.duration := by linarith [p₂.duration_pos]
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hgt]
    exact p₂.const_right (t - p₁.duration) (by linarith)
  onMountain t ht := by
    rcases le_total t p₁.duration with hle | hge
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
      exact p₁.onMountain t ⟨ht.1, hle⟩
    · by_cases heq : t = p₁.duration
      · rw [heq, ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]
        exact p₁.onMountain p₁.duration ⟨p₁.duration_pos.le, le_rfl⟩
      · have hgt : p₁.duration < t := lt_of_le_of_ne hge (Ne.symm heq)
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hgt.not_ge]
        exact p₂.onMountain (t - p₁.duration) ⟨sub_nonneg.mpr hge, sub_le_iff_le_add'.mpr ht.2⟩
  start_vel := by
    rw [(concat_spec p₁ p₂).2.1 0 ⟨le_rfl, p₁.duration_pos.le⟩, p₁.start_vel]
  end_vel := by
    rw [(concat_spec p₁ p₂).2.2 (p₁.duration + p₂.duration)
      ⟨le_add_of_nonneg_right p₂.duration_pos.le, le_rfl⟩, add_sub_cancel_left, p₂.end_vel]
  horiz_nonzero t ht := by
    rcases le_total t p₁.duration with hle | hge
    · rw [(concat_spec p₁ p₂).2.1 t ⟨ht.1, hle⟩]
      exact p₁.horiz_nonzero t ⟨ht.1, hle⟩
    · rw [(concat_spec p₁ p₂).2.2 t ⟨hge, ht.2⟩]
      exact p₂.horiz_nonzero (t - p₁.duration) ⟨sub_nonneg.mpr hge, sub_le_iff_le_add'.mpr ht.2⟩
  steepness_mem t ht := by
    rcases le_total t p₁.duration with hle | hge
    · rw [(concat_spec p₁ p₂).2.1 t ⟨ht.1, hle⟩]
      exact p₁.steepness_mem t ⟨ht.1, hle⟩
    · rw [(concat_spec p₁ p₂).2.2 t ⟨hge, ht.2⟩]
      exact p₂.steepness_mem (t - p₁.duration) ⟨sub_nonneg.mpr hge, sub_le_iff_le_add'.mpr ht.2⟩

theorem concat_duration {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : BergObj h}
    (p₁ : BergPath h σL σU a b) (p₂ : BergPath h σL σU b c) :
    (p₁.concat p₂).duration = p₁.duration + p₂.duration := rfl

theorem concat_curve_apply {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : BergObj h}
    (p₁ : BergPath h σL σU a b) (p₂ : BergPath h σL σU b c) (t : ℝ) :
    (p₁.concat p₂).curve t =
      if t ≤ p₁.duration then p₁.curve t else p₂.curve (t - p₁.duration) := rfl

theorem concat_assoc {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c d : BergObj h}
    (p₁ : BergPath h σL σU a b) (p₂ : BergPath h σL σU b c)
    (p₃ : BergPath h σL σU c d) :
    (p₁.concat p₂).concat p₃ = p₁.concat (p₂.concat p₃) := by
  ext t
  · simp [concat_duration, add_assoc]
  · simp only [concat_curve_apply, concat_duration]
    by_cases ht1 : t ≤ p₁.duration
    · have ht12 : t ≤ p₁.duration + p₂.duration :=
        ht1.trans (le_add_of_nonneg_right p₂.duration_pos.le)
      simp [ht1, ht12]
    · by_cases ht12 : t ≤ p₁.duration + p₂.duration
      · have ht2 : t - p₁.duration ≤ p₂.duration := sub_le_iff_le_add'.mpr ht12
        simp [ht1, ht12, ht2]
      · have ht2 : ¬ t - p₁.duration ≤ p₂.duration := fun hle ↦ ht12 (le_add_of_sub_left_le hle)
        simp [ht1, ht12, ht2, sub_sub]

/-- Euclidean arc length $\int_0^\tau \|\gamma'(t)\|\,dt$ of a nontrivial path. -/
noncomputable def length {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : BergObj h}
    (p : BergPath h σL σU a b) : ℝ :=
  ∫ t in (0 : ℝ)..p.duration, ‖derivWithin p.curve (Icc 0 p.duration) t‖

theorem length_def {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : BergObj h}
    (p : BergPath h σL σU a b) :
    p.length = ∫ t in (0 : ℝ)..p.duration, ‖derivWithin p.curve (Icc 0 p.duration) t‖ := rfl

theorem length_nonneg {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : BergObj h}
    (p : BergPath h σL σU a b) : 0 ≤ p.length :=
  intervalIntegral.integral_nonneg p.duration_pos.le fun _ _ ↦ norm_nonneg _

theorem length_concat {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : BergObj h}
    (p₁ : BergPath h σL σU a b) (p₂ : BergPath h σL σU b c) :
    (p₁.concat p₂).length = p₁.length + p₂.length := by
  have hconcat := concat_spec p₁ p₂
  have h_curve : (p₁.concat p₂).curve =
      fun t ↦ if t ≤ p₁.duration then p₁.curve t else p₂.curve (t - p₁.duration) := rfl
  let F : ℝ → ℝ := fun t ↦ ‖derivWithin (p₁.concat p₂).curve (Icc 0 (p₁.duration + p₂.duration)) t‖
  have hcont : ContinuousOn F (Icc 0 (p₁.duration + p₂.duration)) := by
    dsimp only [F]
    rw [h_curve]
    exact (hconcat.1.continuousOn_derivWithin
      (uniqueDiffOn_Icc (add_pos p₁.duration_pos p₂.duration_pos)) le_rfl).norm
  have hle12 : p₁.duration ≤ p₁.duration + p₂.duration := le_add_of_nonneg_right p₂.duration_pos.le
  have hi1 : IntervalIntegrable F volume 0 p₁.duration :=
    (hcont.mono (Icc_subset_Icc_right hle12)).intervalIntegrable_of_Icc p₁.duration_pos.le
  have hi2 : IntervalIntegrable F volume p₁.duration (p₁.duration + p₂.duration) :=
    (hcont.mono (Icc_subset_Icc_left p₁.duration_pos.le)).intervalIntegrable_of_Icc hle12
  have h_part1 : (∫ t in (0 : ℝ)..p₁.duration, F t) = p₁.length := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le p₁.duration_pos.le] at ht
    dsimp only [F]
    rw [h_curve]
    exact congrArg norm (hconcat.2.1 t ht)
  have h_part2 : (∫ t in p₁.duration..(p₁.duration + p₂.duration), F t) = p₂.length := by
    have h_congr : (∫ t in p₁.duration..(p₁.duration + p₂.duration), F t) =
        ∫ t in p₁.duration..(p₁.duration + p₂.duration),
          ‖derivWithin p₂.curve (Icc 0 p₂.duration) (t - p₁.duration)‖ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hle12] at ht
      dsimp only [F]
      rw [h_curve]
      exact congrArg norm (hconcat.2.2 t ht)
    have h_shift :=
      (intervalIntegral.integral_comp_sub_right
        (fun s ↦ ‖derivWithin p₂.curve (Icc 0 p₂.duration) s‖) p₁.duration
        (a := p₁.duration) (b := p₁.duration + p₂.duration)).symm
    simp only [sub_self, add_sub_cancel_left] at h_shift
    rw [h_congr, ← h_shift, length_def]
  rw [length_def, concat_duration]
  change (∫ t in (0 : ℝ)..(p₁.duration + p₂.duration), F t) = p₁.length + p₂.length
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h_part1, h_part2]

end BergPath

/-- Morphisms in $\mathbf{Berg}_{h,\sigma}$: either a formal trivial path (representing `[0, 0] →
\mathbb{M}_h` when `a = b`) or a nontrivial `C¹` path `BergPath h σL σU a.obj b.obj`. -/
inductive BergHom {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} (a b : Berg h σL σU) : Type
  | trivial (h_eq : a = b) : BergHom a b
  | path (p : BergPath h σL σU a.obj b.obj) : BergHom a b

namespace BergHom

/-- Composition of morphisms in $\mathbf{Berg}_{h,\sigma}$ via path concatenation. -/
noncomputable def comp {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : Berg h σL σU} :
    BergHom a b → BergHom b c → BergHom a c
  | trivial h_eq, g => h_eq ▸ g
  | f, trivial h_eq => h_eq.symm ▸ f
  | path p₁, path p₂ => path (p₁.concat p₂)

@[simp]
theorem trivial_comp {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (g : BergHom a b) : comp (trivial rfl) g = g := rfl

@[simp]
theorem comp_trivial {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (f : BergHom a b) : comp f (trivial rfl) = f := by
  cases f with
  | trivial h_eq => cases h_eq; rfl
  | path _ => rfl

theorem comp_assoc {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c d : Berg h σL σU}
    (f : BergHom a b) (g : BergHom b c) (k : BergHom c d) :
    comp (comp f g) k = comp f (comp g k) := by
  cases f with
  | trivial h_eq => cases h_eq; rfl
  | path p₁ =>
      cases g with
      | trivial h_eq => cases h_eq; rfl
      | path p₂ =>
          cases k with
          | trivial h_eq => cases h_eq; rfl
          | path p₃ => exact congrArg path (BergPath.concat_assoc p₁ p₂ p₃)

/-- Euclidean arc length of a morphism in $\mathbf{Berg}_{h,\sigma}$ (`0` for the trivial path). -/
noncomputable def length {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU} :
    BergHom a b → ℝ
  | trivial _ => 0
  | path p => p.length

@[simp]
theorem length_trivial {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (h_eq : a = b) : (trivial h_eq : BergHom a b).length = 0 := rfl

@[simp]
theorem length_path {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (p : BergPath h σL σU a.obj b.obj) : (path p : BergHom a b).length = p.length := rfl

theorem length_nonneg {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b : Berg h σL σU}
    (f : BergHom a b) : 0 ≤ f.length := by
  cases f with
  | trivial _ => exact le_rfl
  | path p => exact p.length_nonneg

theorem length_comp {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : Berg h σL σU}
    (f : BergHom a b) (g : BergHom b c) : (comp f g).length = f.length + g.length := by
  cases f with
  | trivial h_eq => cases h_eq; simp
  | path p₁ =>
      cases g with
      | trivial h_eq => cases h_eq; simp
      | path p₂ => exact BergPath.length_concat p₁ p₂

end BergHom

/-- Category instance on $\mathbf{Berg}_{h,\sigma}$ with trivial paths as identities and path
concatenation as composition. -/
noncomputable instance instCategory (h : (ℝ × ℝ) → ℝ) (σL σU : ℝ) :
    Category.{0, 0} (Berg h σL σU) where
  Hom a b := BergHom a b
  id _ := BergHom.trivial rfl
  comp f g := BergHom.comp f g
  id_comp g := BergHom.trivial_comp g
  comp_id f := BergHom.comp_trivial f
  assoc f g k := BergHom.comp_assoc f g k

@[simp]
theorem length_id {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} (a : Berg h σL σU) :
    (𝟙 a : a ⟶ a).length = 0 := rfl

@[simp]
theorem length_comp {h : (ℝ × ℝ) → ℝ} {σL σU : ℝ} {a b c : Berg h σL σU}
    (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).length = f.length + g.length :=
  BergHom.length_comp f g

end Paths

section LinearPaths

/-- A tangent-bundle point on the linear slope mountain `h(x, y) = c * x` at `(x, 0, c * x)`
moving with velocity `(1, 0, c)`. -/
noncomputable def linearObj (c x : ℝ) : BergObj (fun xy : ℝ × ℝ ↦ c * xy.1) where
  pos := !₂[x, 0, c * x]
  vel := !₂[1, 0, c]
  onMountain := rfl
  isTangent := by
    have hf : HasFDerivAt (fun xy : ℝ × ℝ ↦ c * xy.1)
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, (0 : ℝ)) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul c
    have h0 : (!₂[x, 0, c * x] : EuclideanSpace ℝ (Fin 3)) 0 = x := rfl
    have h1 : (!₂[x, 0, c * x] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
    rw [h0, h1, hf.fderiv]
    simp

/-- A tangent-bundle point on the flat plane `h(x, y) = 0` at `(x, 0, 0)` moving with velocity
`(1, 0, 0)`. -/
noncomputable def flatObj (x : ℝ) : BergObj (fun _ : ℝ × ℝ ↦ (0 : ℝ)) where
  pos := !₂[x, 0, 0]
  vel := !₂[1, 0, 0]
  onMountain := rfl
  isTangent := by
    have hf : HasFDerivAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) (x, (0 : ℝ)) :=
      hasFDerivAt_const _ _
    have h0 : (!₂[x, 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 0 = x := rfl
    have h1 : (!₂[x, 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
    rw [h0, h1, hf.fderiv]
    simp

/-- The linear elevation function `(x, y) ↦ c * x` is `C¹`. -/
theorem contDiff_linearElevation (c : ℝ) : ContDiff ℝ 1 (fun xy : ℝ × ℝ ↦ c * xy.1) :=
  (c • ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff

/-- Derivative of the straight-line curve `s ↦ (x₀ + s, 0, c * (x₀ + s))` in `ℝ³`. -/
theorem linearCurve_hasDerivAt (c x₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (!₂[x₀ + s, 0, c * (x₀ + s)] : EuclideanSpace ℝ (Fin 3)))
      !₂[1, 0, c] t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ x₀ + s) 1 t := by simpa using (hasDerivAt_id t).const_add x₀
  have h1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h2 : HasDerivAt (fun s : ℝ ↦ c * (x₀ + s)) c t := by simpa using h0.const_mul c
  have hpi : HasDerivAt (fun s : ℝ ↦ ![x₀ + s, 0, c * (x₀ + s)]) ![1, 0, c] t :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  simpa [Function.comp_def, EuclideanSpace.equiv] using
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

/-- Straight-line `C¹` path along the `x`-axis on the linear mountain `h(x, y) = c * x` from
`x₀` to `x₀ + τ`. -/
noncomputable def linearXPath {c σL σU : ℝ}
    (hcL : σL ≤ c) (hcU : c ≤ σU) {x₀ τ : ℝ} (hτ : 0 < τ) :
    BergPath (fun xy : ℝ × ℝ ↦ c * xy.1) σL σU (linearObj c x₀) (linearObj c (x₀ + τ)) := by
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[x₀ + t, 0, c * (x₀ + t)]
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ γ₀ (Set.projIcc 0 τ hτ.le t)
  have hγ₀_c1 : ContDiff ℝ 1 γ₀ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (linearCurve_hasDerivAt c x₀ t).differentiableAt, ?_⟩
    have hconst : deriv γ₀ = fun _ ↦ !₂[1, 0, c] :=
      funext fun t ↦ (linearCurve_hasDerivAt c x₀ t).deriv
    rw [hconst]
    exact continuous_const
  have h_eqOn : EqOn γ γ₀ (Icc 0 τ) := fun t ht ↦ by simp [γ, Set.projIcc_of_mem hτ.le ht]
  have h_deriv_eq : ∀ t ∈ Icc 0 τ, derivWithin γ (Icc 0 τ) t = !₂[1, 0, c] := fun t ht ↦
    ((linearCurve_hasDerivAt c x₀ t).hasDerivWithinAt.congr h_eqOn (h_eqOn ht)).derivWithin
      (uniqueDiffOn_Icc hτ t ht)
  exact
    { duration := τ, duration_pos := hτ, curve := γ
      contDiffOn := hγ₀_c1.contDiffOn.congr h_eqOn
      const_left := fun t ht ↦ by simp [γ, γ₀, Set.projIcc_of_le_left hτ.le ht]; rfl
      const_right := fun t ht ↦ by simp [γ, γ₀, Set.projIcc_of_right_le hτ.le ht]; rfl
      onMountain := fun t ht ↦ by rw [h_eqOn ht]; rfl
      start_vel := h_deriv_eq 0 ⟨le_rfl, hτ.le⟩
      end_vel := h_deriv_eq τ ⟨hτ.le, le_rfl⟩
      horiz_nonzero := fun t ht ↦ by rw [h_deriv_eq t ht]; norm_num
      steepness_mem := fun t ht ↦ by
        rw [h_deriv_eq t ht, show steepness !₂[1, 0, c] = c by simp [steepness_def]]
        exact ⟨hcL, hcU⟩ }

/-- The Euclidean arc length of `linearXPath` equals `τ * √(1 + c²)`. -/
theorem linearXPath_length {c σL σU : ℝ} (hcL : σL ≤ c) (hcU : c ≤ σU)
    {x₀ τ : ℝ} (hτ : 0 < τ) :
    (linearXPath hcL hcU (x₀ := x₀) hτ).length = τ * Real.sqrt (1 + c ^ 2) := by
  have h_on : EqOn (linearXPath hcL hcU (x₀ := x₀) hτ).curve
      (fun s ↦ !₂[x₀ + s, 0, c * (x₀ + s)]) (Icc 0 τ) := fun s hs ↦ by
    simp [linearXPath, Set.projIcc_of_mem hτ.le hs]
  have h_eq : ∀ t ∈ Icc 0 τ,
      derivWithin (linearXPath hcL hcU (x₀ := x₀) hτ).curve (Icc 0 τ) t = !₂[1, 0, c] :=
    fun t ht ↦
      ((linearCurve_hasDerivAt c x₀ t).hasDerivWithinAt.congr h_on (h_on ht)).derivWithin
        (uniqueDiffOn_Icc hτ t ht)
  have hdur : (linearXPath hcL hcU (x₀ := x₀) hτ).duration = τ := rfl
  have hcongr : (linearXPath hcL hcU (x₀ := x₀) hτ).length =
      ∫ _ in (0 : ℝ)..τ, Real.sqrt (1 + c ^ 2) := by
    rw [BergPath.length_def, hdur]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hτ.le] at ht
    rw [h_eq t ht, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Straight-line horizontal morphism of length `τ` on the flat plane `h = 0` with `σ = [-1, 1]`. -/
noncomputable def flatXHom {x₀ τ : ℝ} (hτ : 0 < τ) :
    (⟨flatObj x₀⟩ : Berg (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (-1) 1) ⟶ ⟨flatObj (x₀ + τ)⟩ :=
  let p := linearXPath (c := 0) (σL := -1) (σU := 1) (by norm_num) (by norm_num) (x₀ := x₀) hτ
  BergHom.path
    { duration := p.duration, duration_pos := p.duration_pos, curve := p.curve
      contDiffOn := p.contDiffOn
      const_left := fun t ht ↦ by simpa [linearObj, flatObj] using p.const_left t ht
      const_right := fun t ht ↦ by simpa [linearObj, flatObj] using p.const_right t ht
      onMountain := fun t ht ↦ by simpa using p.onMountain t ht
      start_vel := by simpa [linearObj, flatObj] using p.start_vel
      end_vel := by simpa [linearObj, flatObj] using p.end_vel
      horiz_nonzero := p.horiz_nonzero, steepness_mem := p.steepness_mem }

/-- The Euclidean arc length of `flatXHom` equals its duration `τ`. -/
theorem flatXHom_length {x₀ τ : ℝ} (hτ : 0 < τ) :
    (flatXHom (x₀ := x₀) hτ).length = τ := by
  have h1 : (flatXHom (x₀ := x₀) hτ).length =
      (linearXPath (c := 0) (σL := -1) (σU := 1) (by norm_num) (by norm_num)
        (x₀ := x₀) hτ).length := rfl
  rw [h1, linearXPath_length]
  norm_num

end LinearPaths

end Berg

end Papers.arxiv_2207_13589
