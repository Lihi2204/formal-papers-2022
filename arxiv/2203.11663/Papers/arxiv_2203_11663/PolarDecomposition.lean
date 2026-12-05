module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2203_11663.PolarLaplacian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.Real

/-!
# Topological Polar Decomposition of Positivity Sets

This module formalizes the topological polar/sector decomposition of positivity sets `{x | 0 < u x}`
for continuous positively homogeneous functions `u : EuclideanSpace ℝ (Fin 2) → ℝ` of degree
`a > 0` from Section 8 of Dipierro–Karakhanyan–Valdinoci, *Classification of
global solutions of a free boundary problem in the plane* (`arXiv:2203.11663`), together with
annulus-component characterizations for `\eqref{LA23ureg}` and disjoint open half-plane lemmas,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (in `namespace Papers.arxiv_2203_11663`)

* Homogeneity & positivity components: `eq_zero_of_smul_homogeneous`, `isOpen_pos_set`,
  `isOpen_connectedComponentIn_pos_set`, `smul_mem_connectedComponentIn_pos_set`,
  `eq_zero_on_frontier_connectedComponentIn`.
* Sectors & frontiers: `rot2D_image_polarSector`, `polarSector_eq_rot2D_image`,
  `polarPoint_mem_frontier_polarSector_left`, `polarPoint_mem_frontier_polarSector_right`,
  `rot2D_polarPoint_mem_frontier_left`, `rot2D_polarPoint_mem_frontier_right`.
* Dichotomy & consequences: `connectedComponentIn_pos_set_dichotomy`,
  `pos_set_eq_compl_zero_of_connectedComponentIn_eq`.
* Annulus components (`\eqref{LA23ureg}`): `annulusComponent`,
  `annulusComponent_eq_of_pos_set_compl_zero`, `annulusComponent_eq_of_sector_component`.
* Half-plane & rotation lemmas: `rot2D_image_polarSector_zero_pi`,
  `halfPlane_eq_neg_of_subset_compl`, `rot2D_mem_polarSector_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11663

open Filter Set
open scoped ContDiff Real Topology

/-! ### Homogeneity, Positivity Components, and Boundary Vanishing -/

/-- Any function `u : E → ℝ` satisfying `u (r • 0) = r ^ a * u 0` for all `r > 0` with `a > 0`
vanishes at `0`. -/
theorem eq_zero_of_smul_homogeneous {E : Type*} [Zero E] [SMulZeroClass ℝ E] {a : ℝ}
    (ha : 0 < a) {u : E → ℝ} (hu : ∀ r > 0, u (r • (0 : E)) = r ^ a * u 0) : u 0 = 0 := by
  have h2 := hu 2 zero_lt_two
  rw [smul_zero] at h2
  have hlt : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow one_lt_two ha
  have hmul : ((2 : ℝ) ^ a - 1) * u 0 = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlt.ne')

/-- For a continuous function `u : X → ℝ`, the positivity set `{x | 0 < u x}` is open. -/
theorem isOpen_pos_set {X : Type*} [TopologicalSpace X] {u : X → ℝ} (hu : Continuous u) :
    IsOpen {x | 0 < u x} :=
  isOpen_lt continuous_const hu

/-- Every connected component of `{x | 0 < u x}` in a locally connected space is open. -/
theorem isOpen_connectedComponentIn_pos_set {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {u : X → ℝ} (hu : Continuous u) (x₀ : X) :
    IsOpen (connectedComponentIn {x | 0 < u x} x₀) :=
  (isOpen_pos_set hu).connectedComponentIn

/-- Positive scalar multiplication preserves each connected component of `{x | 0 < u x}` when `u`
is positively homogeneous of degree `a`. -/
theorem smul_mem_connectedComponentIn_pos_set {E : Type*} [TopologicalSpace E] [MulAction ℝ E]
    [ContinuousSMul ℝ E] {a : ℝ} {u : E → ℝ}
    (hu_hom : ∀ r > 0, ∀ x : E, u (r • x) = r ^ a * u x) {x₀ x : E}
    (hx : x ∈ connectedComponentIn {y | 0 < u y} x₀) {r : ℝ} (hr : 0 < r) :
    r • x ∈ connectedComponentIn {y | 0 < u y} x₀ := by
  have hx_pos : 0 < u x := connectedComponentIn_subset _ _ hx
  have hpre : IsPreconnected ((fun t : ℝ ↦ t • x) '' Ioi 0) :=
    (convex_Ioi (0 : ℝ)).isPreconnected.image _ (continuous_id.smul continuous_const).continuousOn
  have hsub : (fun t : ℝ ↦ t • x) '' Ioi 0 ⊆ {y | 0 < u y} := by
    rintro y ⟨t, ht, rfl⟩
    change 0 < u (t • x)
    rw [hu_hom t ht x]
    exact mul_pos (Real.rpow_pos_of_pos ht a) hx_pos
  have hmem1 : x ∈ (fun t : ℝ ↦ t • x) '' Ioi 0 := ⟨1, zero_lt_one, one_smul ℝ x⟩
  have hmemr : r • x ∈ (fun t : ℝ ↦ t • x) '' Ioi 0 := ⟨r, hr, rfl⟩
  rw [connectedComponentIn_eq hx]
  exact hpre.subset_connectedComponentIn hmem1 hsub hmemr

private lemma not_pos_on_frontier_connectedComponentIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : Continuous u) {x₀ x : E}
    (hx : x ∈ frontier (connectedComponentIn {y | 0 < u y} x₀)) : ¬ (0 < u x) := by
  intro hpos
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_pos_set hu) x hpos
  obtain ⟨y, hy_C, hy_dist⟩ := Metric.mem_closure_iff.mp hx.1 r hr0
  have hy_ball : y ∈ Metric.ball x r := by rw [Metric.mem_ball, dist_comm]; exact hy_dist
  have hball_sub : Metric.ball x r ⊆ connectedComponentIn {y | 0 < u y} x₀ := by
    rw [connectedComponentIn_eq hy_C]
    exact Metric.isPreconnected_ball.subset_connectedComponentIn hy_ball hr_sub
  exact hx.2 (interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self hr0))

/-- For a continuous function `u : E → ℝ` on a normed space, `u` vanishes on the frontier of any
connected component of `{y | 0 < u y}`. -/
theorem eq_zero_on_frontier_connectedComponentIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} (hu : Continuous u) {x₀ x : E}
    (hx : x ∈ frontier (connectedComponentIn {y | 0 < u y} x₀)) : u x = 0 := by
  have hC_sub : connectedComponentIn {y | 0 < u y} x₀ ⊆ {y | 0 ≤ u y} :=
    (connectedComponentIn_subset _ _).trans fun _ hy ↦ le_of_lt (mem_ofPred_eq.mp hy)
  have hnonneg : 0 ≤ u x :=
    (closure_minimal hC_sub (isClosed_le continuous_const hu)) hx.1
  exact le_antisymm (not_lt.mp (not_pos_on_frontier_connectedComponentIn hu hx)) hnonneg

/-! ### Rotations, Polar Sectors, and Boundary Rays -/

/-- Rotating `polarSector θ₀ θ₁` by `α` shifts its angular interval by `α`. -/
theorem rot2D_image_polarSector (α θ₀ θ₁ : ℝ) :
    rot2D α '' polarSector θ₀ θ₁ = polarSector (θ₀ + α) (θ₁ + α) := by
  ext x; constructor
  · rintro ⟨_, hmem, rfl⟩
    obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_polarSector.mp hmem
    rw [rot2D_polarPoint]
    exact mem_polarSector.mpr ⟨r, hr, θ + α, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩
  · intro hx
    obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_polarSector.mp hx
    refine ⟨polarPoint r (θ - α),
      mem_polarSector.mpr ⟨r, hr, θ - α, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩, ?_⟩
    rw [rot2D_polarPoint, sub_add_cancel]

/-- Every `polarSector θ₀ θ₁` is the rotation by `θ₀` of `polarSector 0 (θ₁ - θ₀)`. -/
theorem polarSector_eq_rot2D_image (θ₀ θ₁ : ℝ) :
    polarSector θ₀ θ₁ = rot2D θ₀ '' polarSector 0 (θ₁ - θ₀) := by
  rw [rot2D_image_polarSector, zero_add, sub_add_cancel]

private lemma polarPoint_mem_closure_polarSector {α β r θ : ℝ} (hαβ : α < β) (hr : 0 < r)
    (hθ : θ ∈ Icc α β) : polarPoint r θ ∈ closure (polarSector α β) := by
  have hcont : Continuous (fun t : ℝ ↦ polarPoint r t) :=
    continuous_polarPoint.comp (continuous_const.prodMk continuous_id)
  have hsub : (fun t : ℝ ↦ polarPoint r t) '' Ioo α β ⊆ polarSector α β := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_polarSector.mpr ⟨r, hr, t, ht, rfl⟩
  have hmem : polarPoint r θ ∈ (fun t : ℝ ↦ polarPoint r t) '' closure (Ioo α β) := by
    rw [closure_Ioo hαβ.ne]
    exact ⟨θ, hθ, rfl⟩
  exact (closure_mono hsub) (image_closure_subset_closure_image hcont hmem)

private lemma polarPoint_not_mem_polarSector_of_eq {α β r φ : ℝ} (hβ : β - α ≤ 2 * Real.pi)
    (hr : 0 < r) (hφ : φ = α ∨ φ = β) : polarPoint r φ ∉ polarSector α β := by
  intro hmem
  obtain ⟨r', hr', θ', hθ', heq⟩ := mem_polarSector.mp hmem
  have hnorm : r = r' := by
    simpa [norm_polarPoint hr.le, norm_polarPoint hr'.le] using congrArg norm heq
  subst hnorm
  have hrot := congrArg (rot2D (-φ)) heq
  rw [rot2D_polarPoint, rot2D_polarPoint, add_neg_cancel] at hrot
  have hcos : Real.cos (θ' + -φ) = 1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hrot
    simp only [polarPoint_apply_zero, Real.cos_zero, mul_one] at h0
    exact (mul_left_cancel₀ hr.ne' ((mul_one r).trans h0)).symm
  have hlo : -(2 * Real.pi) < θ' + -φ := by
    rcases hφ with rfl | rfl <;> linarith [hθ'.1, hθ'.2, Real.pi_pos]
  have hhi : θ' + -φ < 2 * Real.pi := by
    rcases hφ with rfl | rfl <;> linarith [hθ'.1, hθ'.2, Real.pi_pos]
  have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hcos
  rcases hφ with rfl | rfl <;> linarith [hθ'.1, hθ'.2]

/-- Left boundary rays `polarPoint r 0` (`r > 0`) lie in `frontier (polarSector 0 T)` when
`0 < T ≤ 2π`. -/
theorem polarPoint_mem_frontier_polarSector_left {T r : ℝ} (hT0 : 0 < T) (hT2 : T ≤ 2 * Real.pi)
    (hr : 0 < r) : polarPoint r 0 ∈ frontier (polarSector 0 T) := by
  refine ⟨polarPoint_mem_closure_polarSector hT0 hr ⟨le_rfl, hT0.le⟩, ?_⟩
  rw [(isOpen_polarSector 0 T).interior_eq]
  exact polarPoint_not_mem_polarSector_of_eq (by linarith) hr (Or.inl rfl)

/-- Right boundary rays `polarPoint r T` (`r > 0`) lie in `frontier (polarSector 0 T)` when
`0 < T ≤ 2π`. -/
theorem polarPoint_mem_frontier_polarSector_right {T r : ℝ} (hT0 : 0 < T) (hT2 : T ≤ 2 * Real.pi)
    (hr : 0 < r) : polarPoint r T ∈ frontier (polarSector 0 T) := by
  refine ⟨polarPoint_mem_closure_polarSector hT0 hr ⟨hT0.le, le_rfl⟩, ?_⟩
  rw [(isOpen_polarSector 0 T).interior_eq]
  exact polarPoint_not_mem_polarSector_of_eq (by linarith) hr (Or.inr rfl)

/-- Left boundary rays `rot2D θ₀ (polarPoint r 0)` (`r > 0`) lie in
`frontier (rot2D θ₀ '' polarSector 0 T)` when `0 < T ≤ 2π`. -/
theorem rot2D_polarPoint_mem_frontier_left {θ₀ T r : ℝ} (hT0 : 0 < T) (hT2 : T ≤ 2 * Real.pi)
    (hr : 0 < r) : rot2D θ₀ (polarPoint r 0) ∈ frontier (rot2D θ₀ '' polarSector 0 T) := by
  rw [rot2D_image_polarSector, rot2D_polarPoint, zero_add]
  refine ⟨polarPoint_mem_closure_polarSector (by linarith) hr ⟨le_rfl, by linarith⟩, ?_⟩
  rw [(isOpen_polarSector θ₀ (T + θ₀)).interior_eq]
  exact polarPoint_not_mem_polarSector_of_eq (by linarith) hr (Or.inl rfl)

/-- Right boundary rays `rot2D θ₀ (polarPoint r T)` (`r > 0`) lie in
`frontier (rot2D θ₀ '' polarSector 0 T)` when `0 < T ≤ 2π`. -/
theorem rot2D_polarPoint_mem_frontier_right {θ₀ T r : ℝ} (hT0 : 0 < T) (hT2 : T ≤ 2 * Real.pi)
    (hr : 0 < r) : rot2D θ₀ (polarPoint r T) ∈ frontier (rot2D θ₀ '' polarSector 0 T) := by
  rw [rot2D_image_polarSector, rot2D_polarPoint, zero_add]
  refine ⟨polarPoint_mem_closure_polarSector (by linarith) hr ⟨by linarith, le_rfl⟩, ?_⟩
  rw [(isOpen_polarSector θ₀ (T + θ₀)).interior_eq]
  exact polarPoint_not_mem_polarSector_of_eq (by linarith) hr (Or.inr rfl)

/-! ### Main Dichotomy for Connected Components of `{x | 0 < u x}` -/

private lemma smul_polarPoint_one (r θ : ℝ) : r • polarPoint 1 θ = polarPoint r θ := by
  refine vec2_ext ?_ ?_ <;> simp [polarPoint_apply_zero, polarPoint_apply_one]

private lemma mem_closure_polarSector_imp {α β : ℝ} (_hαβ : α < β)
    {z : EuclideanSpace ℝ (Fin 2)} (hz_ne : z ≠ 0) (hz : z ∈ closure (polarSector α β)) :
    ∃ θ ∈ Icc α β, z = polarPoint ‖z‖ θ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {y | ‖z‖ / 2 < ‖y‖ ∧ ‖y‖ < 2 * ‖z‖}
  have hB_open : IsOpen B :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hz_B : z ∈ B := ⟨by linarith, by linarith⟩
  have hz_cl : z ∈ closure (polarSector α β ∩ B) := by
    rw [inter_comm]
    exact hB_open.inter_closure ⟨hz_B, hz⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) '' (Icc (‖z‖ / 2) (2 * ‖z‖) ×ˢ Icc α β)
  have hK_closed : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image continuous_polarPoint).isClosed
  have hsub : polarSector α β ∩ B ⊆ K := by
    rintro y ⟨hyP, hyB⟩
    obtain ⟨r, hr', θ, hθ, rfl⟩ := mem_polarSector.mp hyP
    have hy_norm : r = ‖polarPoint r θ‖ := (norm_polarPoint hr'.le θ).symm
    exact ⟨(r, θ), ⟨⟨by linarith [hyB.1], by linarith [hyB.2]⟩, Ioo_subset_Icc_self hθ⟩, rfl⟩
  obtain ⟨⟨r, θ⟩, ⟨hr_mem, hθ_mem⟩, rfl⟩ := (closure_minimal hsub hK_closed) hz_cl
  have hr_nn : 0 ≤ r := by linarith [hr_mem.1]
  refine ⟨θ, hθ_mem, ?_⟩
  rw [norm_polarPoint hr_nn]

/-- **Main topological dichotomy** (Section 8, ): for a continuous, nonnegative,
positively homogeneous function `u : ℝ² → ℝ` of degree `a > 0`, any connected component `C` of
`{x | 0 < u x}` containing `x₀` is either the full punctured plane `({0} : Set _)ᶜ` or a rotated
open sector `rot2D θ₀ '' polarSector 0 T` with `T ∈ (0, 2π]` on whose boundary rays `u` vanishes. -/
theorem connectedComponentIn_pos_set_dichotomy {a : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x) (ha : 0 < a)
    (hu_hom : ∀ r > 0, ∀ x, u (r • x) = r ^ a * u x) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < u x₀) :
    let C := connectedComponentIn {x : EuclideanSpace ℝ (Fin 2) | 0 < u x} x₀
    C = ({0} : Set _)ᶜ ∨
      ∃ θ₀ : ℝ, ∃ T ∈ Ioc 0 (2 * Real.pi),
        C = rot2D θ₀ '' polarSector 0 T ∧
          u (rot2D θ₀ (polarPoint 1 0)) = 0 ∧ u (rot2D θ₀ (polarPoint 1 T)) = 0 := by
  intro C
  have hu0 : u 0 = 0 := eq_zero_of_smul_homogeneous ha fun r hr ↦ hu_hom r hr 0
  have hC_ne0 : ∀ z ∈ C, z ≠ 0 := by
    rintro z hz rfl
    have hpos : 0 < u 0 := connectedComponentIn_subset _ _ hz
    linarith
  have hx₀C : x₀ ∈ C := mem_connectedComponentIn hx₀
  have hC_open : IsOpen C := isOpen_connectedComponentIn_pos_set hu_cont x₀
  have hpolar_iff : ∀ r > 0, ∀ θ : ℝ, polarPoint r θ ∈ C ↔ polarPoint 1 θ ∈ C := by
    intro r hr θ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := smul_mem_connectedComponentIn_pos_set hu_hom h (inv_pos.mpr hr)
      rw [← smul_polarPoint_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h1
      exact h1
    · rw [← smul_polarPoint_one]
      exact smul_mem_connectedComponentIn_pos_set hu_hom h hr
  let A : Set ℝ := {θ : ℝ | polarPoint 1 θ ∈ C}
  have hA_open : IsOpen A :=
    hC_open.preimage (continuous_polarPoint.comp (continuous_const.prodMk continuous_id))
  have hA_add : ∀ θ : ℝ, θ + 2 * Real.pi ∈ A ↔ θ ∈ A := fun θ ↦ by
    change polarPoint 1 (θ + 2 * Real.pi) ∈ C ↔ polarPoint 1 θ ∈ C
    rw [polarPoint_add_two_pi]
  have hA_nat : ∀ (n : ℕ) (θ : ℝ), θ + (n : ℝ) * (2 * Real.pi) ∈ A ↔ θ ∈ A := by
    intro n
    induction n with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hA_add, ih]
  have hA_sub_nat : ∀ (n : ℕ) (θ : ℝ), θ - (n : ℝ) * (2 * Real.pi) ∈ A ↔ θ ∈ A := fun n θ ↦ by
    simpa [sub_add_cancel] using (hA_nat n (θ - (n : ℝ) * (2 * Real.pi))).symm
  by_cases hA_univ : A = Set.univ
  · left
    refine Subset.antisymm (fun z hz hmem0 ↦ hC_ne0 z hz (Set.mem_singleton_iff.mp hmem0))
      fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := hz
    obtain ⟨θ, hθ⟩ := exists_polarPoint z
    have h1 : polarPoint 1 θ ∈ C := by
      change θ ∈ A
      rw [hA_univ]
      trivial
    rw [← hθ]
    exact (hpolar_iff ‖z‖ (norm_pos_iff.mpr hz_ne) θ).mpr h1
  · right
    have hx₀_ne : x₀ ≠ 0 := hC_ne0 x₀ hx₀C
    obtain ⟨θ₁, hθ₁_eq⟩ := exists_polarPoint x₀
    have hθ₁ : θ₁ ∈ A := (hpolar_iff ‖x₀‖ (norm_pos_iff.mpr hx₀_ne) θ₁).mp (hθ₁_eq.symm ▸ hx₀C)
    have hnot_univ : ∃ φ : ℝ, φ ∉ A := by
      by_contra! hall
      exact hA_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨φ₀, hφ₀⟩ := hnot_univ
    let S_lo : Set ℝ := {t : ℝ | t < θ₁ ∧ t ∉ A}
    let S_hi : Set ℝ := {t : ℝ | θ₁ < t ∧ t ∉ A}
    have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have hSlo_ne : S_lo.Nonempty := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((φ₀ - θ₁) / (2 * Real.pi))
      have hlt : φ₀ - (n : ℝ) * (2 * Real.pi) < θ₁ := by
        linarith [(div_lt_iff₀ h2pi).mp hn]
      exact ⟨φ₀ - (n : ℝ) * (2 * Real.pi), hlt, fun h ↦ hφ₀ ((hA_sub_nat n φ₀).mp h)⟩
    have hShi_ne : S_hi.Nonempty := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((θ₁ - φ₀) / (2 * Real.pi))
      have hgt : θ₁ < φ₀ + (n : ℝ) * (2 * Real.pi) := by
        linarith [(div_lt_iff₀ h2pi).mp hn]
      exact ⟨φ₀ + (n : ℝ) * (2 * Real.pi), hgt, fun h ↦ hφ₀ ((hA_nat n φ₀).mp h)⟩
    have hSlo_bdd : BddAbove S_lo := ⟨θ₁, fun _ ht ↦ le_of_lt ht.1⟩
    have hShi_bdd : BddBelow S_hi := ⟨θ₁, fun _ ht ↦ le_of_lt ht.1⟩
    let α : ℝ := sSup S_lo
    let β : ℝ := sInf S_hi
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hA_open θ₁ hθ₁
    have hα_lt : α < θ₁ := by
      have hle : α ≤ θ₁ - δ := csSup_le hSlo_ne fun t ⟨ht_lt, ht_not⟩ ↦ by
        by_contra! hgt
        exact ht_not (hδ_sub (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)))
      linarith
    have hlt_β : θ₁ < β := by
      have hle : θ₁ + δ ≤ β := le_csInf hShi_ne fun t ⟨ht_gt, ht_not⟩ ↦ by
        by_contra! hlt
        exact ht_not (hδ_sub (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)))
      linarith
    have hα_not : α ∉ A := by
      intro hα_mem
      obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp hA_open α hα_mem
      have hle : α ≤ α - ε := csSup_le hSlo_ne fun t ht ↦ by
        have ht_le : t ≤ α := le_csSup hSlo_bdd ht
        by_contra! hgt
        exact ht.2 (hε_sub (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)))
      linarith
    have hβ_not : β ∉ A := by
      intro hβ_mem
      obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp hA_open β hβ_mem
      have hle : β + ε ≤ β := le_csInf hShi_ne fun t ht ↦ by
        have h_le : β ≤ t := csInf_le hShi_bdd ht
        by_contra! hlt
        exact ht.2 (hε_sub (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)))
      linarith
    have hIoo_sub : Ioo α β ⊆ A := by
      intro t ⟨htα, htβ⟩
      rcases lt_trichotomy t θ₁ with hlt | rfl | hgt
      · by_contra ht_not
        exact absurd (le_csSup hSlo_bdd ⟨hlt, ht_not⟩) (not_le_of_gt htα)
      · exact hθ₁
      · by_contra ht_not
        exact absurd (csInf_le hShi_bdd ⟨hgt, ht_not⟩) (not_le_of_gt htβ)
    have hα2pi_not : α + 2 * Real.pi ∉ A := fun h ↦ hα_not ((hA_add α).mp h)
    have hθ₁_lt_add : θ₁ < α + 2 * Real.pi := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hα2pi_not (heq ▸ hθ₁)
      · have : α + 2 * Real.pi ≤ α := le_csSup hSlo_bdd ⟨hlt, hα2pi_not⟩
        linarith
    have hβ_le : β ≤ α + 2 * Real.pi := csInf_le hShi_bdd ⟨hθ₁_lt_add, hα2pi_not⟩
    have hC_eq_sector : C = polarSector α β := by
      refine Subset.antisymm ?_ ?_
      · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          (isOpen_polarSector α β) ?_ ?_
        · exact ⟨polarPoint 1 θ₁, hθ₁,
            mem_polarSector.mpr ⟨1, zero_lt_one, θ₁, ⟨hα_lt, hlt_β⟩, rfl⟩⟩
        · rintro z ⟨hz_cl, hz_C⟩
          obtain ⟨θ, hθ_mem, hz_eq⟩ :=
            mem_closure_polarSector_imp (hα_lt.trans hlt_β) (hC_ne0 z hz_C) hz_cl
          have hz_1 : polarPoint 1 θ ∈ C :=
            (hpolar_iff ‖z‖ (norm_pos_iff.mpr (hC_ne0 z hz_C)) θ).mp (hz_eq ▸ hz_C)
          have hθ_ne_α : θ ≠ α := fun h ↦ hα_not (h ▸ hz_1)
          have hθ_ne_β : θ ≠ β := fun h ↦ hβ_not (h ▸ hz_1)
          exact mem_polarSector.mpr ⟨‖z‖, norm_pos_iff.mpr (hC_ne0 z hz_C), θ,
            ⟨lt_of_le_of_ne hθ_mem.1 hθ_ne_α.symm, lt_of_le_of_ne hθ_mem.2 hθ_ne_β⟩, hz_eq⟩
      · intro z hz
        obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_polarSector.mp hz
        exact (hpolar_iff r hr θ).mpr (hIoo_sub hθ)
    let T := β - α
    have hT0 : 0 < T := by linarith
    have hT2 : T ≤ 2 * Real.pi := by linarith
    have hC_rot : C = rot2D α '' polarSector 0 T := by
      rw [hC_eq_sector, polarSector_eq_rot2D_image]
    refine ⟨α, T, ⟨hT0, hT2⟩, hC_rot, ?_, ?_⟩
    · have hmem : rot2D α (polarPoint 1 0) ∈ frontier C := by
        rw [hC_rot]
        exact rot2D_polarPoint_mem_frontier_left hT0 hT2 zero_lt_one
      exact le_antisymm (not_lt.mp (not_pos_on_frontier_connectedComponentIn hu_cont hmem))
        (hu_nn _)
    · have hmem : rot2D α (polarPoint 1 T) ∈ frontier C := by
        rw [hC_rot]
        exact rot2D_polarPoint_mem_frontier_right hT0 hT2 zero_lt_one
      exact le_antisymm (not_lt.mp (not_pos_on_frontier_connectedComponentIn hu_cont hmem))
        (hu_nn _)

/-- If a connected component of `{x | 0 < u x}` equals `({0} : Set E)ᶜ` and `u 0 = 0`, then
`{x | 0 < u x} = ({0} : Set E)ᶜ`. -/
theorem pos_set_eq_compl_zero_of_connectedComponentIn_eq {E : Type*} [TopologicalSpace E] [Zero E]
    {u : E → ℝ} {x₀ : E} (hC : connectedComponentIn {x | 0 < u x} x₀ = ({0} : Set E)ᶜ)
    (hu0 : u 0 = 0) : {x | 0 < u x} = ({0} : Set E)ᶜ := by
  refine Subset.antisymm (fun x hx h0 ↦ ?_) (hC ▸ connectedComponentIn_subset _ _)
  rw [Set.mem_singleton_iff] at h0
  change 0 < u x at hx
  rw [h0, hu0] at hx
  exact lt_irrefl 0 hx

/-! ### Annulus Components for `\eqref{LA23ureg}` -/

/-- Connected component of `(B₂ \ B_{1/2}) ∩ {x | 0 < u x}` containing `y`. -/
noncomputable def annulusComponent (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  connectedComponentIn
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < u x}) y

/-- Definitional unfolding of `annulusComponent`. -/
theorem annulusComponent_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    annulusComponent u =
      connectedComponentIn
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
          {x | 0 < u x}) := by
  rfl

/-- Application form of `annulusComponent`. -/
@[simp] theorem annulusComponent_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    annulusComponent u y =
      connectedComponentIn
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < u x})
        y := by
  rfl

private lemma annulus_eq_polarPoint_image :
    (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) '' (Ico (1 / 2 : ℝ) 2 ×ˢ Set.univ) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2) := by
  ext x; constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
    have hr0 : 0 ≤ r := by linarith
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint hr0] using hr2,
      by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint hr0] using hr1⟩
  · rintro ⟨hx2, hx1⟩
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
    obtain ⟨θ, hθ⟩ := exists_polarPoint x
    exact ⟨(‖x‖, θ), ⟨⟨hx1, hx2⟩, trivial⟩, hθ⟩

private lemma isPreconnected_annulus :
    IsPreconnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) := by
  rw [← annulus_eq_polarPoint_image]
  exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod convex_univ.isPreconnected).image _
    continuous_polarPoint.continuousOn

private lemma unit_mem_openAnnulus {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ = 1) :
    z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 (1 / 2) :=
  ⟨by rw [Metric.mem_ball, dist_zero_right, hz]; norm_num,
   by rw [Metric.mem_closedBall, dist_zero_right, hz, not_le]; norm_num⟩

private lemma openAnnulus_subset_annulus :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 (1 / 2) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2) :=
  fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (Metric.ball_subset_closedBall h)⟩

private lemma isOpen_openAnnulus :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 (1 / 2)) :=
  Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

/-- Smoothness of `t ↦ rot2D θ₀ (polarPoint 1 t)` on any closed interval `[a, b]`. -/
theorem contDiffOn_rot2D_polarPoint (θ₀ a b : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ rot2D θ₀ (polarPoint 1 t)) (Icc a b) :=
  ((rot2D θ₀).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (contDiff_polarPoint.comp (contDiff_const.prodMk contDiff_id))).contDiffOn

/-- Annulus-component characterization in the punctured-plane case `{x | 0 < u x} = {0}ᶜ`. -/
theorem annulusComponent_eq_of_pos_set_compl_zero {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpos : {x | 0 < u x} = ({0} : Set _)ᶜ) :
    vec2 1 0 ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
        {x | 0 < u x} ∧
      annulusComponent u (vec2 1 0) = Metric.ball 0 2 \ Metric.ball 0 (1 / 2) ∧
      MapsTo (fun t ↦ polarPoint 1 t) (Icc 0 (2 * Real.pi))
        (closure (annulusComponent u (vec2 1 0))) ∧
      MapsTo (fun t ↦ polarPoint 1 t) (Ioo 0 (2 * Real.pi))
        (interior (closure (annulusComponent u (vec2 1 0)))) := by
  have hinter : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 < u x} = Metric.ball 0 2 \ Metric.ball 0 (1 / 2) := by
    rw [hpos]
    refine inter_eq_left.mpr fun x ⟨_, hx1⟩ h0 ↦ ?_
    rw [Set.mem_singleton_iff] at h0
    subst h0
    exact hx1 (Metric.mem_ball_self (by norm_num))
  have hv_norm : ‖vec2 1 0‖ = 1 := by
    have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by simp [norm_vec2_sq]
    nlinarith [norm_nonneg (vec2 1 0)]
  have hv_mem : vec2 1 0 ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 < u x} := by
    rw [hinter]
    exact openAnnulus_subset_annulus (unit_mem_openAnnulus hv_norm)
  have hS : annulusComponent u (vec2 1 0) = Metric.ball 0 2 \ Metric.ball 0 (1 / 2) := by
    rw [annulusComponent_apply, hinter]
    exact isPreconnected_annulus.connectedComponentIn (by rwa [← hinter])
  have hint : ∀ t : ℝ, polarPoint 1 t ∈ interior (closure (annulusComponent u (vec2 1 0))) := by
    intro t
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 (1 / 2) ⊆
        closure (annulusComponent u (vec2 1 0)) := by
      rw [hS]
      exact openAnnulus_subset_annulus.trans subset_closure
    exact interior_maximal hsub isOpen_openAnnulus
      (unit_mem_openAnnulus (norm_polarPoint zero_le_one t))
  exact ⟨hv_mem, hS, fun t _ ↦ interior_subset (hint t), fun t _ ↦ hint t⟩

/-- Annulus-component characterization in the sector case `C = rot2D θ₀ '' polarSector 0 T`. -/
theorem annulusComponent_eq_of_sector_component {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {θ₀ T : ℝ} (hT : 0 < T)
    (hC : connectedComponentIn {x | 0 < u x} x₀ = rot2D θ₀ '' polarSector 0 T) :
    let y₀ := rot2D θ₀ (polarPoint 1 (T / 2))
    y₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
        {x | 0 < u x} ∧
      annulusComponent u y₀ =
        (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ connectedComponentIn {x | 0 < u x} x₀ ∧
      MapsTo (fun t ↦ rot2D θ₀ (polarPoint 1 t)) (Icc 0 T)
        (closure (annulusComponent u y₀)) ∧
      MapsTo (fun t ↦ rot2D θ₀ (polarPoint 1 t)) (Ioo 0 T)
        (interior (closure (annulusComponent u y₀))) ∧
      ContDiffOn ℝ ∞ (fun t ↦ rot2D θ₀ (polarPoint 1 t)) (Icc 0 T) := by
  intro y₀
  let ann := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)
  let C := connectedComponentIn {x | 0 < u x} x₀
  have hy₀_norm : ‖y₀‖ = 1 := by
    change ‖rot2D θ₀ (polarPoint 1 (T / 2))‖ = 1
    rw [(rot2D θ₀).norm_map, norm_polarPoint zero_le_one]
  have hy₀_ann : y₀ ∈ ann := openAnnulus_subset_annulus (unit_mem_openAnnulus hy₀_norm)
  have hy₀_C : y₀ ∈ C := by
    dsimp only [C]; rw [hC]
    exact ⟨polarPoint 1 (T / 2),
      mem_polarSector.mpr ⟨1, zero_lt_one, T / 2, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  have hy₀_mem : y₀ ∈ ann ∩ {x | 0 < u x} :=
    ⟨hy₀_ann, connectedComponentIn_subset _ _ hy₀_C⟩
  have himg : (fun p : ℝ × ℝ ↦ rot2D θ₀ (polarPoint p.1 p.2)) ''
      (Ico (1 / 2 : ℝ) 2 ×ˢ Ioo 0 T) = ann ∩ C := by
    ext x; constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
      have hr0 : 0 ≤ r := by linarith
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp only; rw [rot2D_polarPoint]
        simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint hr0] using hr2
      · dsimp only; rw [rot2D_polarPoint]
        simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint hr0] using hr1
      · dsimp only [C]; rw [hC]
        exact ⟨polarPoint r θ, mem_polarSector.mpr ⟨r, by linarith, θ, hθ, rfl⟩, rfl⟩
    · rintro ⟨hx_ann, hx_C⟩
      have hx_rot : x ∈ rot2D θ₀ '' polarSector 0 T := by rwa [← hC]
      rcases hx_rot with ⟨_, hmem, rfl⟩
      obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_polarSector.mp hmem
      have hnorm : ‖rot2D θ₀ (polarPoint r θ)‖ = r := by
        rw [(rot2D θ₀).norm_map, norm_polarPoint hr.le]
      obtain ⟨hx2, hx1⟩ := hx_ann
      simp only [Metric.mem_ball, dist_zero_right, not_lt, hnorm] at hx1 hx2
      exact ⟨(r, θ), ⟨⟨hx1, hx2⟩, hθ⟩, rfl⟩
  have hpre : IsPreconnected (ann ∩ C) := by
    rw [← himg]
    exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod
      (convex_Ioo 0 T).isPreconnected).image _
      ((rot2D θ₀).continuous.comp continuous_polarPoint).continuousOn
  have hS : annulusComponent u y₀ = ann ∩ C := by
    rw [annulusComponent_apply]
    refine Subset.antisymm ?_ ?_
    · refine subset_inter ((connectedComponentIn_subset _ _).trans inter_subset_left) ?_
      have hsub := connectedComponentIn_mono y₀ (inter_subset_right (s := ann) (t := {x | 0 < u x}))
      dsimp only [C] at hy₀_C ⊢
      rwa [← connectedComponentIn_eq hy₀_C] at hsub
    · exact hpre.subset_connectedComponentIn ⟨hy₀_ann, hy₀_C⟩
        (inter_subset_inter_right ann (connectedComponentIn_subset _ _))
  have hC_open : IsOpen C := by
    dsimp only [C]
    rw [hC, rot2D_image_polarSector]
    exact isOpen_polarSector _ _
  have hint : MapsTo (fun t ↦ rot2D θ₀ (polarPoint 1 t)) (Ioo 0 T)
      (interior (closure (annulusComponent u y₀))) := by
    intro t ht
    let W := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.closedBall 0 (1 / 2)) ∩ C
    have hW_open : IsOpen W := isOpen_openAnnulus.inter hC_open
    have hW_sub : W ⊆ closure (annulusComponent u y₀) := by
      rw [hS]
      exact (inter_subset_inter_left C openAnnulus_subset_annulus).trans subset_closure
    refine interior_maximal hW_sub hW_open ⟨unit_mem_openAnnulus ?_, ?_⟩
    · rw [(rot2D θ₀).norm_map, norm_polarPoint zero_le_one]
    · dsimp only [C]; rw [hC]
      exact ⟨polarPoint 1 t, mem_polarSector.mpr ⟨1, zero_lt_one, t, ht, rfl⟩, rfl⟩
  have hcl : MapsTo (fun t ↦ rot2D θ₀ (polarPoint 1 t)) (Icc 0 T)
      (closure (annulusComponent u y₀)) := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ rot2D θ₀ (polarPoint 1 t)
    have hγ_cont : Continuous γ :=
      (rot2D θ₀).continuous.comp
        (continuous_polarPoint.comp (continuous_const.prodMk continuous_id))
    have hsub_Ioo : γ '' Ioo 0 T ⊆ closure (annulusComponent u y₀) := by
      rintro _ ⟨t, ht, rfl⟩
      exact interior_subset (hint ht)
    intro t ht
    have ht_cl : γ t ∈ γ '' closure (Ioo 0 T) := by
      rw [closure_Ioo hT.ne]
      exact ⟨t, ht, rfl⟩
    exact (closure_minimal hsub_Ioo isClosed_closure)
      (image_closure_subset_closure_image hγ_cont ht_cl)
  exact ⟨hy₀_mem, hS, hcl, hint, contDiffOn_rot2D_polarPoint θ₀ 0 T⟩

/-! ### Disjoint Open Half-Planes and Rotated Sector Membership -/

/-- The sector `polarSector 0 π` equals the upper open half-plane `{x | 0 < x 1}`. -/
theorem rot2D_image_polarSector_zero_pi :
    polarSector 0 Real.pi = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
  ext x; constructor
  · intro hx
    obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_polarSector.mp hx
    change 0 < polarPoint r θ 1
    rw [polarPoint_apply_one]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  · intro hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨θ₀, hθ₀⟩ := exists_polarPoint x
    let k : ℤ := Int.floor (θ₀ / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    let θ : ℝ := θ₀ - k * (2 * Real.pi)
    have hθ_lo : 0 ≤ θ := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * Real.pi)))]
    have hθ_hi : θ < 2 * Real.pi := by
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))]
    have hθ_eq : polarPoint ‖x‖ θ = x := by
      rw [← hθ₀]
      refine vec2_ext ?_ ?_ <;>
        simp [θ, polarPoint_apply_zero, polarPoint_apply_one,
          Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hsin : 0 < Real.sin θ := by
      have hx1 : 0 < polarPoint ‖x‖ θ 1 := hθ_eq.symm ▸ hx
      rw [polarPoint_apply_one] at hx1
      exact pos_of_mul_pos_right hx1 hr_pos.le
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_lo (fun h ↦ by simp [← h] at hsin)
    have hθ_lt_pi : θ < Real.pi := by
      by_contra! hge
      have hle : 0 ≤ Real.sin (θ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hle
      linarith
    exact mem_polarSector.mpr ⟨‖x‖, hr_pos, θ, ⟨hθ_pos, hθ_lt_pi⟩, hθ_eq.symm⟩

/-- If a rotation of the upper open half-plane `{x | 0 < x 1}` is disjoint from `{x | 0 < x 1}`,
then it must equal the lower open half-plane `{x | x 1 < 0}` (with `cos α = -1` and `sin α = 0`). -/
theorem halfPlane_eq_neg_of_subset_compl {α : ℝ}
    (hsub : rot2D α '' {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ⊆
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < x 1})ᶜ) :
    rot2D α '' {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} =
        {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} ∧
      Real.cos α = -1 ∧ Real.sin α = 0 := by
  have hle_eval : ∀ t : ℝ, Real.sin α * t + Real.cos α ≤ 0 := by
    intro t
    have hmem : vec2 t 1 ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by simp
    have hnot := hsub ⟨vec2 t 1, hmem, rfl⟩
    simpa [rot2D_apply_one] using hnot
  have hsin : Real.sin α = 0 := by
    by_contra hne
    have h1 := hle_eval ((1 - Real.cos α) / Real.sin α)
    rw [mul_div_cancel₀ _ hne] at h1
    linarith
  have hcos_sq : Real.cos α ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq α, show Real.sin α ^ 2 = 0 by rw [hsin]; ring]
  have hcos_le : Real.cos α ≤ 0 := by simpa [hsin] using hle_eval 0
  have hcos : Real.cos α = -1 := by nlinarith
  refine ⟨?_, hcos, hsin⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    change rot2D α x 1 < 0
    rw [rot2D_apply_one, hsin, hcos]
    linarith [show 0 < x 1 from hx]
  · intro hy
    refine ⟨vec2 (-y 0) (-y 1), by simpa using hy, ?_⟩
    refine vec2_ext ?_ ?_
    · simp [rot2D_apply_zero, hcos, hsin]
    · simp [rot2D_apply_one, hcos, hsin]

/-- If `x ∈ rot2D θ₀ '' polarSector 0 T`, then `rot2D (-θ₀) x ∈ polarSector 0 T`. -/
theorem rot2D_mem_polarSector_eq {θ₀ T : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rot2D θ₀ '' polarSector 0 T) : rot2D (-θ₀) x ∈ polarSector 0 T := by
  rcases hx with ⟨y, hy, rfl⟩
  rw [rot2D_add, neg_add_cancel, rot2D_zero]
  exact hy

end Papers.arxiv_2203_11663
