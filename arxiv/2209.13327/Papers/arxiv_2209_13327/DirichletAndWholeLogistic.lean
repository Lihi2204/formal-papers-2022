/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13327.SingleSpecies
public import PaperLib.Combinatorics.WeightedGraph.DirichletSpectrum

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Whole-Graph and Dirichlet Single-Species Logistic Equations on Finite Graphs

This module proves global well-posedness, uniform bounds, steady-state existence and uniqueness,
and long-time asymptotic behavior for single-species logistic equations on finite connected
weighted graphs without boundary (`\eqref{22}`, `[HL]` Theorem 5.7) and with zero Dirichlet
boundary conditions (`\eqref{12}`, `\eqref{20220904-1}`, `\eqref{20220924-6}`, `[HL]` Theorems 3.8,
4.1, and 5.5), used in Sections 4.3 and 4.4 of Hu and Lei (`arXiv:2209.13327`).

## Main declarations

- **Whole-graph single-species logistic (`\eqref{22}`)**:
  `existsUnique_wholeLogisticSol`, `tendsto_wholeLogisticSol_atTop`.
- **Dirichlet single-species logistic (`\eqref{12}`, `\eqref{20220904-1}`)**:
  `IsDirichletLogisticParabolicSol`, `isDirichletLogisticParabolicSol_def`,
  `isDirichletLogisticParabolicSol_iff`, `existsUnique_dirichletLogisticParabolicSol`,
  `tendsto_dirichletLogistic_zero_of_le`, `existsUnique_pos_dirichletLogisticSol_of_gt`,
  `tendsto_dirichletLogistic_pos_of_gt`.

## Source correspondence

Corresponds to `sy1019.tex` (`arXiv:2209.13327`):
- Section 1 (`\eqref{451}`, `\eqref{20220904-1}`, lines 206–222).
- Section 4.3 (`\eqref{12}`, `Theorem \ref{Th}`, `\eqref{452}`, `\eqref{20220924-6}`,
  lines 1022–1082).
- Section 4.4 (`\eqref{22}`, `\eqref{20220924-7}`, lines 1246–1260).

## Formalization notes

In `existsUnique_dirichletLogisticParabolicSol` (`\eqref{12}`,
`sy1019.tex`, lines 206–212, `arXiv:2209.13327v1`), `t = 0`
Dirichlet boundary compatibility `u_0 = 0` on `\partial \Omega` is explicitly required.
-/

public section

namespace Papers.arxiv_2209_13327

open Set Filter
open scoped Topology BigOperators NNReal

/-! ### Shared Calculus, Clamping, and ODE Gluing Helpers -/

section Helpers

private def singleWholeGraph {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) : WholeGraphData V 1 where
  weight := fun _ ↦ D.weight k
  meas := fun _ ↦ D.meas k
  diff := fun _ ↦ D.diff k
  isWeight := fun _ ↦ D.isWeight k
  meas_pos := fun _ ↦ D.meas_pos k
  diff_pos := fun _ ↦ D.diff_pos k
  connected := fun _ ↦ D.connected k

private def singleBoundaryGraph {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) : BoundaryGraphData W 1 where
  interior := D.interior
  interior_nonempty := D.interior_nonempty
  boundary_nonempty := D.boundary_nonempty
  weight := fun _ ↦ D.weight k
  meas := fun _ ↦ D.meas k
  diff := fun _ ↦ D.diff k
  isWeight := fun _ ↦ D.isWeight k
  meas_pos := fun _ ↦ D.meas_pos k
  diff_pos := fun _ ↦ D.diff_pos k
  boundary_adj := fun _ ↦ D.boundary_adj k
  interior_connected := fun _ ↦ D.interior_connected k

private lemma isTimeC1On_const {α : Type*} (S : Set α) (T : ℝ) (c : α → ℝ) :
    IsTimeC1On S T (fun x _ ↦ c x) :=
  ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
    fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩

private lemma isTimeC1Ici_const {α : Type*} (S : Set α) (c : α → ℝ) :
    IsTimeC1Ici S (fun x _ ↦ c x) :=
  ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
    fun _ _ t _ ↦ hasDerivAt_const t _⟩⟩

private lemma isTimeC1On_of_isTimeC1Ici {α : Type*} {S : Set α} {T : ℝ}
    {u : α → ℝ → ℝ} (hreg : IsTimeC1Ici S u) :
    IsTimeC1On S T u := by
  refine ⟨fun x ↦ (hreg.1 x).mono Icc_subset_Ici_self, ?_⟩
  obtain ⟨u', hu'c, hu'd⟩ := hreg.2
  refine ⟨u', fun x hx ↦ (hu'c x hx).mono Ioc_subset_Ioi_self,
    fun x hx t ht ↦ (hu'd x hx t ht.1).hasDerivWithinAt⟩

private lemma isTimeC1Ici_shift {α : Type*} {S : Set α} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {u : α → ℝ → ℝ} (hreg : IsTimeC1Ici S u) :
    IsTimeC1Ici S (fun x τ ↦ u x (t₀ + τ)) := by
  have hmap : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ici 0) (Ici 0) :=
    fun τ hτ ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hτ])
  refine ⟨fun x ↦ (hreg.1 x).comp (continuous_const.add continuous_id).continuousOn hmap, ?_⟩
  obtain ⟨u', hu'c, hu'd⟩ := hreg.2
  have hmap' : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ioi 0) (Ioi 0) :=
    fun τ hτ ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hτ])
  refine ⟨fun x τ ↦ u' x (t₀ + τ),
    fun x hx ↦ (hu'c x hx).comp (continuous_const.add continuous_id).continuousOn hmap',
    fun x hx τ hτ ↦ ?_⟩
  simpa [Function.comp_def] using
    (hu'd x hx (t₀ + τ) (hmap' hτ)).comp τ ((hasDerivAt_id τ).const_add t₀)

private lemma isTimeC1Ici_const_logisticODESol {α : Type*} (S : Set α) {a β c : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hc : 0 < c) :
    IsTimeC1Ici S (fun (_ : α) (t : ℝ) ↦ logisticODESol a β c t) := by
  refine ⟨fun _ ↦ continuousOn_logisticODESol ha hβ hc, ?_⟩
  refine ⟨fun _ t ↦ logisticODESol a β c t * (a - β * logisticODESol a β c t),
    fun _ _ ↦ ?_,
    fun _ _ t ht ↦ hasDerivAt_logisticODESol ha hβ hc (mem_Ioi.mp ht).le⟩
  have hc0 := (continuousOn_logisticODESol ha hβ hc).mono Ioi_subset_Ici_self
  exact hc0.mul (continuousOn_const.sub (continuousOn_const.mul hc0))

private lemma tendsto_shift_atTop_iff {f : ℝ → ℝ} {L : ℝ} (c : ℝ) :
    Tendsto (fun τ ↦ f (c + τ)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_const_nhds.add_atTop tendsto_id)⟩
  have h1 := h.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -c)))
  simpa [Function.comp_def, add_neg_cancel_comm_assoc] using h1

private lemma logisticReaction_lipschitz_le {a β M u v : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hv0 : 0 ≤ v) (hvM : v ≤ M) :
    |u * (a - β * u) - v * (a - β * v)| ≤ (a + 2 * β * M) * |u - v| := by
  have hfact : u * (a - β * u) - v * (a - β * v) = (a - β * (u + v)) * (u - v) := by ring
  rw [hfact, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hsum_nn : 0 ≤ u + v := add_nonneg hu0 hv0
  have h1 : |a - β * (u + v)| ≤ a + β * (u + v) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hβ hsum_nn)]
  exact h1.trans (by nlinarith)

private def clamp0M (M s : ℝ) : ℝ := max 0 (min s M)

private lemma clamp0M_mem {M s : ℝ} (hM : 0 ≤ M) :
    0 ≤ clamp0M M s ∧ clamp0M M s ≤ M :=
  ⟨le_max_left 0 _, max_le hM (min_le_right s M)⟩

private lemma clamp0M_eq_self {M s : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    clamp0M M s = s := by
  simp only [clamp0M, min_eq_left hsM, max_eq_right hs0]

private lemma abs_clamp0M_sub_le (M s₁ s₂ : ℝ) :
    |clamp0M M s₁ - clamp0M M s₂| ≤ |s₁ - s₂| := by
  dsimp only [clamp0M]
  refine (abs_max_sub_max_le_max 0 (min s₁ M) 0 (min s₂ M)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max s₁ M s₂ M).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

private def clampedLogisticRHS (a β M s : ℝ) : ℝ :=
  let c := clamp0M M s
  c * (a - β * c)

private lemma clampedLogisticRHS_lipschitz {a β M : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (s₁ s₂ : ℝ) :
    |clampedLogisticRHS a β M s₁ - clampedLogisticRHS a β M s₂| ≤
      (a + 2 * β * M) * |s₁ - s₂| := by
  have hc₁ := clamp0M_mem (s := s₁) hM
  have hc₂ := clamp0M_mem (s := s₂) hM
  exact (logisticReaction_lipschitz_le ha hβ hc₁.1 hc₁.2 hc₂.1 hc₂.2).trans
    (mul_le_mul_of_nonneg_left (abs_clamp0M_sub_le M s₁ s₂) (by positivity))

private lemma clampedLogisticRHS_eq {a β M s : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    clampedLogisticRHS a β M s = s * (a - β * s) := by
  simp only [clampedLogisticRHS, clamp0M_eq_self hs0 hsM]

private lemma lipschitzWith_diffusion_clamped {ι : Type*} [Fintype ι]
    {L_op : (ι → ℝ) → (ι → ℝ)} {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hL_op : ∀ v₁ v₂ : ι → ℝ, ∀ x : ι, |L_op v₁ x - L_op v₂ x| ≤ c * ‖v₁ - v₂‖)
    {a β M : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hM : 0 ≤ M) :
    LipschitzWith (NNReal.mk (d * c + (a + 2 * β * M)) (by positivity))
      (fun (v : ι → ℝ) (x : ι) ↦ d * L_op v x + clampedLogisticRHS a β M (v x)) := by
  refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
  have hK : 0 ≤ d * c + (a + 2 * β * M) := by positivity
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk,
    pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))]
  intro x
  have h1 := hL_op v₁ v₂ x
  have h2 := (clampedLogisticRHS_lipschitz ha hβ hM (v₁ x) (v₂ x)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v₁ - v₂) x) (by positivity))
  have hsplit : (d * L_op v₁ x + clampedLogisticRHS a β M (v₁ x)) -
      (d * L_op v₂ x + clampedLogisticRHS a β M (v₂ x)) =
      d * (L_op v₁ x - L_op v₂ x) +
      (clampedLogisticRHS a β M (v₁ x) - clampedLogisticRHS a β M (v₂ x)) := by ring
  rw [Real.norm_eq_abs, Pi.sub_apply, hsplit]
  calc |d * (L_op v₁ x - L_op v₂ x) +
        (clampedLogisticRHS a β M (v₁ x) - clampedLogisticRHS a β M (v₂ x))|
    _ ≤ d * |L_op v₁ x - L_op v₂ x| +
        |clampedLogisticRHS a β M (v₁ x) - clampedLogisticRHS a β M (v₂ x)| := by
        refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg hd]
    _ ≤ d * (c * ‖v₁ - v₂‖) + (a + 2 * β * M) * ‖v₁ - v₂‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hd) h2
    _ = (d * c + (a + 2 * β * M)) * ‖v₁ - v₂‖ := by ring

private lemma exists_bound_on_Icc {α : Type*} [Finite α] [Nonempty α] {T : ℝ} (hT : 0 ≤ T)
    {u : α → ℝ → ℝ} (hcont : ∀ x : α, ContinuousOn (u x) (Icc 0 T)) :
    ∃ M > 0, ∀ x : α, ∀ t ∈ Icc 0 T, |u x t| ≤ M := by
  have := Fintype.ofFinite α
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  choose C hC using fun x : α ↦ isCompact_Icc.exists_bound_of_continuousOn (hcont x)
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty C),
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun x t ht ↦ ?_⟩
  exact (hC x t ht).trans ((Finset.le_sup' C (Finset.mem_univ x)).trans (le_max_right 1 _))

private lemma exists_global_ode_of_lipschitz {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → (ι → ℝ)} {L : ℝ≥0}
    (hF_lip : LipschitzWith L F) (x₀ : ι → ℝ) :
    ∃ x : ℝ → (ι → ℝ),
      ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
      (∀ t > 0, HasDerivAt x (F (x t)) t) ∧
      ∀ T > 0, ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t := by
  have hsol : ∀ n : ℕ, ∃ y : ℝ → (ι → ℝ),
      ContinuousOn y (Icc 0 (n + 1 : ℝ)) ∧ y 0 = x₀ ∧
      (∀ t ∈ Icc 0 (n + 1 : ℝ), HasDerivWithinAt y (F (y t)) (Icc 0 (n + 1 : ℝ)) t) ∧
      (∀ t ∈ Ioo 0 (n + 1 : ℝ), HasDerivAt y (F (y t)) t) ∧
      ∀ z : ℝ → (ι → ℝ), ContinuousOn z (Icc 0 (n + 1 : ℝ)) → z 0 = x₀ →
        (∀ t ∈ Ioo 0 (n + 1 : ℝ), HasDerivAt z (F (z t)) t) →
        EqOn z y (Icc 0 (n + 1 : ℝ)) := fun n ↦ by
    obtain ⟨y, hc, h0, hdIcc, hdIoo, -, huniq⟩ :=
      ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ F)
        (a := 0) (b := (n + 1 : ℝ)) (by positivity)
        (fun _ ↦ continuousOn_const) (fun _ _ ↦ hF_lip) x₀
    exact ⟨y, hc, h0, hdIcc, hdIoo, huniq⟩
  choose y hy_cont hy_0 hy_dIcc hy_dIoo hy_uniq using hsol
  have hy_agree : ∀ {m n : ℕ}, m ≤ n → EqOn (y n) (y m) (Icc 0 (m + 1 : ℝ)) := by
    intro m n hmn
    have hsub : Icc 0 (m + 1 : ℝ) ⊆ Icc 0 (n + 1 : ℝ) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact hy_uniq m (y n) ((hy_cont n).mono hsub) (hy_0 n)
      (fun t ht ↦ hy_dIoo n t ⟨ht.1, ht.2.trans_le (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩)
  let x : ℝ → (ι → ℝ) := fun t ↦ y ⌊max t 0⌋₊ t
  have hx_eq : ∀ (n : ℕ), ∀ t ∈ Icc 0 (n + 1 : ℝ), x t = y n t := by
    intro n t ht; dsimp only [x]; rw [max_eq_left ht.1]
    set k := ⌊t⌋₊
    rcases le_total k n with hkn | hnk
    · exact (hy_agree hkn ⟨ht.1, (Nat.lt_floor_add_one t).le⟩).symm
    · exact hy_agree hnk ht
  have hx_cont : ContinuousOn x (Ici 0) := by
    intro t (ht : 0 ≤ t)
    set n := ⌊t⌋₊ + 1
    have ht_lt : t < (n + 1 : ℝ) := by dsimp only [n]; push_cast; linarith [Nat.lt_floor_add_one t]
    have hmem : ∀ᶠ s in 𝓝[Ici 0] t, x s = y n s := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt)] with s hs0 hs1
      exact hx_eq n s ⟨hs0, hs1.le⟩
    have hc : ContinuousWithinAt (y n) (Ici 0) t :=
      (hy_cont n t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio (n + 1 : ℝ), isOpen_Iio.mem_nhds ht_lt, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)
    exact hc.congr_of_eventuallyEq hmem (hx_eq n t ⟨ht, ht_lt.le⟩)
  have hx_deriv : ∀ t > 0, HasDerivAt x (F (x t)) t := by
    intro t ht
    set n := ⌊t⌋₊ + 1
    have ht_lt : t < (n + 1 : ℝ) := by dsimp only [n]; push_cast; linarith [Nat.lt_floor_add_one t]
    have hmem : x =ᶠ[𝓝 t] y n := by
      filter_upwards [Ioo_mem_nhds ht ht_lt] with s hs; exact hx_eq n s ⟨hs.1.le, hs.2.le⟩
    rw [hx_eq n t ⟨ht.le, ht_lt.le⟩]
    exact (hy_dIoo n t ⟨ht, ht_lt⟩).congr_of_eventuallyEq hmem
  refine ⟨x, hx_cont, by rw [hx_eq 0 0 ⟨le_rfl, by norm_num⟩, hy_0 0], hx_deriv, fun T _ t ht ↦ ?_⟩
  set n := ⌊T⌋₊ + 1
  have hT_le : T ≤ (n + 1 : ℝ) := by dsimp only [n]; push_cast; linarith [Nat.lt_floor_add_one T]
  have hsub : Icc 0 T ⊆ Icc 0 (n + 1 : ℝ) := Icc_subset_Icc_right hT_le
  rw [hx_eq n t (hsub ht)]
  exact ((hy_dIcc n t (hsub ht)).mono hsub).congr
    (fun s hs ↦ hx_eq n s (hsub hs)) (hx_eq n t (hsub ht))

end Helpers

/-! ### Whole-Graph Single-Species Logistic Equation (`\eqref{22}`, `[HL]` Theorem 5.7) -/

section WholeLogistic

variable {V : Type*} [Fintype V] {m : ℕ}

private lemma wholeLogistic_comparison (D : WholeGraphData V m) (k : Fin m)
    {a β T : ℝ} (ha : 0 < a) (hβ : 0 < β) (hT : 0 < T)
    {u_sub u_sup : V → ℝ → ℝ}
    (hsub_nn : ∀ x : V, ∀ t ∈ Icc 0 T, 0 ≤ u_sub x t)
    (hsup_nn : ∀ x : V, ∀ t ∈ Icc 0 T, 0 ≤ u_sup x t)
    (hreg_sub : IsTimeC1Ici Set.univ u_sub)
    (hreg_sup : IsTimeC1Ici Set.univ u_sup)
    (hineq_sub : ∃ u_sub' : V → ℝ → ℝ, ∀ x : V, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u_sub x) (u_sub' x t) t ∧
      u_sub' x t - D.diff k * wholeLaplacian D k (fun y ↦ u_sub y t) x ≤
        u_sub x t * (a - β * u_sub x t))
    (hineq_sup : ∃ u_sup' : V → ℝ → ℝ, ∀ x : V, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u_sup x) (u_sup' x t) t ∧
      u_sup x t * (a - β * u_sup x t) ≤
        u_sup' x t - D.diff k * wholeLaplacian D k (fun y ↦ u_sup y t) x)
    (hinit : ∀ x : V, u_sub x 0 ≤ u_sup x 0) :
    ∀ x : V, ∀ t ∈ Icc 0 T, u_sub x t ≤ u_sup x t := by
  obtain ⟨x_any⟩ := (D.connected k).nonempty
  have : Nonempty V := ⟨x_any⟩
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_on_Icc hT.le (fun y ↦ (hreg_sub.1 y).mono Icc_subset_Ici_self)
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_on_Icc hT.le (fun y ↦ (hreg_sup.1 y).mono Icc_subset_Ici_self)
  obtain ⟨u₁', hu₁⟩ := hineq_sub
  obtain ⟨u₂', hu₂⟩ := hineq_sup
  exact scalar_comparison_whole D k hT
    (f := fun _ _ s ↦ s * (a - β * s)) (u_sub := u_sub) (u_sup := u_sup)
    ⟨a + 2 * β * max M₁ M₂, fun y t ht ↦ logisticReaction_lipschitz_le ha.le hβ.le
      (hsub_nn y t (Ioc_subset_Icc_self ht))
      (((le_abs_self _).trans (hM₁ y t (Ioc_subset_Icc_self ht))).trans (le_max_left _ _))
      (hsup_nn y t (Ioc_subset_Icc_self ht))
      (((le_abs_self _).trans (hM₂ y t (Ioc_subset_Icc_self ht))).trans (le_max_right _ _))⟩
    (isTimeC1On_of_isTimeC1Ici hreg_sub) (isTimeC1On_of_isTimeC1Ici hreg_sup)
    ⟨u₁', fun y t ht ↦ ⟨(hu₁ y t ht).1.hasDerivWithinAt,
      by rw [parabolicWholeVal_apply]; exact (hu₁ y t ht).2⟩⟩
    ⟨u₂', fun y t ht ↦ ⟨(hu₂ y t ht).1.hasDerivWithinAt,
      by rw [parabolicWholeVal_apply]; exact (hu₂ y t ht).2⟩⟩
    hinit

/-- Global existence, uniqueness, nonnegativity, and uniform upper bound on `V × [0, ∞)` for the
single-species whole-graph logistic problem `\eqref{22}` (`[HL]` Theorem 5.7, well-posedness). -/
theorem existsUnique_wholeLogisticSol (D : WholeGraphData V m) (k : Fin m)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {u₀ : V → ℝ} (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) :
    ∃ U : V → ℝ → ℝ,
      IsWholeLogisticSol D k a β u₀ U ∧
      (∀ x : V, ∀ t ≥ 0, 0 ≤ U x t) ∧
      (∃ M > 0, ∀ x : V, ∀ t ≥ 0, U x t ≤ M) ∧
      ∀ U₁ : V → ℝ → ℝ, IsWholeLogisticSol D k a β u₀ U₁ →
        (∀ x : V, ∀ t ≥ 0, 0 ≤ U₁ x t) →
        ∀ x : V, ∀ t ≥ 0, U₁ x t = U x t := by
  classical
  obtain ⟨x_any⟩ := (D.connected k).nonempty
  have : Nonempty V := ⟨x_any⟩
  let M : ℝ := max (a / β) (Finset.univ.sup' Finset.univ_nonempty u₀)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos ha hβ) (le_max_left _ _)
  have hu₀_le_M : ∀ x : V, u₀ x ≤ M := fun x ↦
    (Finset.le_sup' u₀ (Finset.mem_univ x)).trans (le_max_right _ _)
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun x : V ↦ ∑ y : V, D.weight k y x / D.meas k x)
  have hdmax_nn : 0 ≤ dmax :=
    (Finset.sum_nonneg fun y _ ↦
      div_nonneg ((D.isWeight k).nonneg y x_any) (D.meas_pos k x_any).le).trans
      (Finset.le_sup' (fun x : V ↦ ∑ y : V, D.weight k y x / D.meas k x)
        (Finset.mem_univ x_any))
  let L : ℝ≥0 :=
    ⟨D.diff k * (2 * dmax) + (a + 2 * β * M), by have := (D.diff_pos k).le; positivity⟩
  let F : (V → ℝ) → (V → ℝ) := fun v x ↦
    D.diff k * wholeLaplacian D k v x + clampedLogisticRHS a β M (v x)
  have hF_lip : LipschitzWith L F :=
    lipschitzWith_diffusion_clamped (D.diff_pos k).le (by positivity) (fun v₁ v₂ x ↦ by
      have hdiff_eq : wholeLaplacian D k v₁ x - wholeLaplacian D k v₂ x =
          ∑ y : V, ((v₁ - v₂) y - (v₁ - v₂) x) * (D.weight k y x / D.meas k x) := by
        simp only [wholeLaplacian_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hdeg : ∑ y : V, D.weight k y x / D.meas k x ≤ dmax :=
        Finset.le_sup' (fun z : V ↦ ∑ y : V, D.weight k y z / D.meas k z) (Finset.mem_univ x)
      calc |wholeLaplacian D k v₁ x - wholeLaplacian D k v₂ x|
        _ ≤ ∑ y : V, |((v₁ - v₂) y - (v₁ - v₂) x) * (D.weight k y x / D.meas k x)| := by
            rw [hdiff_eq]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : V, (2 * ‖v₁ - v₂‖) * (D.weight k y x / D.meas k x) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hw := div_nonneg ((D.isWeight k).nonneg y x) (D.meas_pos k x).le
            rw [abs_mul, abs_of_nonneg hw]
            refine mul_le_mul_of_nonneg_right ?_ hw
            calc |(v₁ - v₂) y - (v₁ - v₂) x|
              _ ≤ |(v₁ - v₂) y| + |(v₁ - v₂) x| := abs_sub _ _
              _ ≤ ‖v₁ - v₂‖ + ‖v₁ - v₂‖ :=
                  add_le_add (norm_le_pi_norm (v₁ - v₂) y) (norm_le_pi_norm (v₁ - v₂) x)
              _ = 2 * ‖v₁ - v₂‖ := by ring
        _ = (2 * ‖v₁ - v₂‖) * ∑ y : V, D.weight k y x / D.meas k x := by rw [← Finset.mul_sum]
        _ ≤ (2 * ‖v₁ - v₂‖) * dmax := mul_le_mul_of_nonneg_left hdeg (by positivity)
        _ = (2 * dmax) * ‖v₁ - v₂‖ := by ring) ha.le hβ.le hM_pos.le
  obtain ⟨v, hv_cont, hv_0, hv_deriv, hv_dIcc⟩ := exists_global_ode_of_lipschitz hF_lip u₀
  let U : V → ℝ → ℝ := fun x t ↦ v t x
  have hU_0 : ∀ x : V, U x 0 = u₀ x := fun x ↦ congrFun hv_0 x
  have hU_reg : IsTimeC1Ici Set.univ U := by
    refine ⟨fun x ↦ (continuous_apply x).comp_continuousOn hv_cont, ?_⟩
    refine ⟨fun x t ↦ F (v t) x,
      fun x _ ↦ ((continuous_apply x).comp hF_lip.continuous).comp_continuousOn
        (hv_cont.mono Ioi_subset_Ici_self),
      fun x _ t ht ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
        x).hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht)⟩
  have hU_nn : ∀ x : V, ∀ t ≥ 0, 0 ≤ U x t := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_0]; exact hu₀_nn x
    · exact scalar_comparison_whole D k hpos
        (f := fun _ _ s ↦ clampedLogisticRHS a β M s)
        (u_sub := fun _ _ ↦ 0) (u_sup := U)
        ⟨a + 2 * β * M, fun _ _ _ ↦ clampedLogisticRHS_lipschitz ha.le hβ.le hM_pos.le _ _⟩
        (isTimeC1On_const Set.univ t (fun _ ↦ 0)) (isTimeC1On_of_isTimeC1Ici hU_reg)
        ⟨fun _ _ ↦ 0, fun y τ _ ↦ ⟨hasDerivWithinAt_const _ _ _, by
          simp [parabolicWholeVal_apply, clampedLogisticRHS, clamp0M]⟩⟩
        ⟨fun y τ ↦ F (v τ) y, fun y τ hτ ↦ ⟨
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
            y).hasFDerivAt.comp_hasDerivWithinAt τ (hv_dIcc t hpos τ (Ioc_subset_Icc_self hτ)),
          by
            rw [parabolicWholeVal_apply]
            change clampedLogisticRHS a β M (v τ y) ≤
              F (v τ) y - D.diff k * wholeLaplacian D k (v τ) y
            dsimp only [F]; linarith⟩⟩
        (fun y ↦ by rw [hU_0]; exact hu₀_nn y) x t ⟨hpos.le, le_rfl⟩
  have hU_le_M : ∀ x : V, ∀ t ≥ 0, U x t ≤ M := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_0]; exact hu₀_le_M x
    · exact scalar_comparison_whole D k hpos
        (f := fun _ _ s ↦ clampedLogisticRHS a β M s)
        (u_sub := U) (u_sup := fun _ _ ↦ M)
        ⟨a + 2 * β * M, fun _ _ _ ↦ clampedLogisticRHS_lipschitz ha.le hβ.le hM_pos.le _ _⟩
        (isTimeC1On_of_isTimeC1Ici hU_reg) (isTimeC1On_const Set.univ t (fun _ ↦ M))
        ⟨fun y τ ↦ F (v τ) y, fun y τ hτ ↦ ⟨
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
            y).hasFDerivAt.comp_hasDerivWithinAt τ (hv_dIcc t hpos τ (Ioc_subset_Icc_self hτ)),
          by
            rw [parabolicWholeVal_apply]
            change F (v τ) y - D.diff k * wholeLaplacian D k (v τ) y ≤
              clampedLogisticRHS a β M (v τ y)
            dsimp only [F]; linarith⟩⟩
        ⟨fun _ _ ↦ 0, fun y _ _ ↦ ⟨hasDerivWithinAt_const _ _ _, by
          rw [parabolicWholeVal_apply, clampedLogisticRHS_eq hM_pos.le le_rfl]
          have hlap : wholeLaplacian D k (fun _ ↦ M) y = 0 := by simp
          rw [hlap, mul_zero, sub_zero]
          have hab : a - β * M ≤ 0 := by
            have := (div_le_iff₀ hβ).mp (le_max_left (a / β)
              (Finset.univ.sup' Finset.univ_nonempty u₀))
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hM_pos.le hab⟩⟩
        (fun y ↦ by rw [hU_0]; exact hu₀_le_M y) x t ⟨hpos.le, le_rfl⟩
  have hU_pde : ∀ x : V, ∀ t > 0,
      HasDerivAt (U x) (D.diff k * wholeLaplacian D k (fun y ↦ U y t) x +
        U x t * (a - β * U x t)) t := by
    intro x t ht
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
      x).hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht)
    refine hd.congr_deriv ?_
    dsimp only [F, ContinuousLinearMap.proj_apply]
    rw [clampedLogisticRHS_eq (hU_nn x t ht.le) (hU_le_M x t ht.le)]
  have hU_sol : IsWholeLogisticSol D k a β u₀ U :=
    isWholeLogisticSol_iff.mpr ⟨hU_reg, hU_pde, hU_0⟩
  refine ⟨U, hU_sol, hU_nn, ⟨M, hM_pos, hU_le_M⟩, fun U₁ hU₁ hU₁_nn x t ht ↦ ?_⟩
  obtain ⟨hU₁_reg, hU₁_pde, hU₁_0⟩ := isWholeLogisticSol_iff.mp hU₁
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hU₁_0 x, hU_0 x]
  · let u₁' : V → ℝ → ℝ := fun y τ ↦
      D.diff k * wholeLaplacian D k (fun z ↦ U₁ z τ) y + U₁ y τ * (a - β * U₁ y τ)
    let u' : V → ℝ → ℝ := fun y τ ↦
      D.diff k * wholeLaplacian D k (fun z ↦ U z τ) y + U y τ * (a - β * U y τ)
    have h12 := wholeLogistic_comparison D k ha hβ hpos
      (fun y τ hτ ↦ hU₁_nn y τ hτ.1) (fun y τ hτ ↦ hU_nn y τ hτ.1) hU₁_reg hU_reg
      ⟨u₁', fun y τ hτ ↦ ⟨hU₁_pde y τ hτ.1, by dsimp only [u₁']; linarith⟩⟩
      ⟨u', fun y τ hτ ↦ ⟨hU_pde y τ hτ.1, by dsimp only [u']; linarith⟩⟩
      (fun y ↦ by rw [hU₁_0 y, hU_0 y]) x t ⟨hpos.le, le_rfl⟩
    have h21 := wholeLogistic_comparison D k ha hβ hpos
      (fun y τ hτ ↦ hU_nn y τ hτ.1) (fun y τ hτ ↦ hU₁_nn y τ hτ.1) hU_reg hU₁_reg
      ⟨u', fun y τ hτ ↦ ⟨hU_pde y τ hτ.1, by dsimp only [u']; linarith⟩⟩
      ⟨u₁', fun y τ hτ ↦ ⟨hU₁_pde y τ hτ.1, by dsimp only [u₁']; linarith⟩⟩
      (fun y ↦ by rw [hU_0 y, hU₁_0 y]) x t ⟨hpos.le, le_rfl⟩
    exact le_antisymm h12 h21

/-- Global asymptotic convergence `U(x, t) → a / β` as `t → ∞` for nontrivial nonnegative
solutions of the single-species whole-graph logistic problem `\eqref{22}` (`[HL]` Theorem 5.7,
`\eqref{20220924-7}`). -/
theorem tendsto_wholeLogisticSol_atTop (D : WholeGraphData V m) (k : Fin m)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {u₀ : V → ℝ} (hu₀_nn : ∀ x : V, 0 ≤ u₀ x) (hu₀_nt : ∃ x : V, u₀ x ≠ 0)
    {U : V → ℝ → ℝ} (hU : IsWholeLogisticSol D k a β u₀ U)
    (hU_nn : ∀ x : V, ∀ t ≥ 0, 0 ≤ U x t) :
    ∀ x : V, Tendsto (U x) atTop (𝓝 (a / β)) := by
  classical
  obtain ⟨x_any⟩ := (D.connected k).nonempty
  have : Nonempty V := ⟨x_any⟩
  obtain ⟨hU_reg, hU_pde, hU_0⟩ := isWholeLogisticSol_iff.mp hU
  obtain ⟨M₁_bnd, _, hM₁_bnd⟩ :=
    exists_bound_on_Icc zero_le_one (fun y ↦ (hU_reg.1 y).mono Icc_subset_Ici_self)
  let uU' : V → ℝ → ℝ := fun y τ ↦
    D.diff k * wholeLaplacian D k (fun z ↦ U z τ) y + U y τ * (a - β * U y τ)
  have hpos1 : ∀ x : V, 0 < U x 1 := by
    have hstr := strong_max_principle_whole_gt (singleWholeGraph D k) zero_lt_one
      (u := fun _ y τ ↦ U y τ) (h := fun _ _ y τ ↦ -(a - β * U y τ))
      ⟨a + β * M₁_bnd, fun _ _ y τ hτ ↦ by
        have hle := hM₁_bnd y τ (Ioc_subset_Icc_self hτ)
        have h1 : |-(a - β * U y τ)| ≤ a + β * |U y τ| := by
          rw [abs_neg]; exact (abs_sub _ _).trans (by rw [abs_of_pos ha, abs_mul, abs_of_pos hβ])
        exact h1.trans (by nlinarith)⟩
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (fun _ ↦ isTimeC1On_of_isTimeC1Ici hU_reg)
      (fun i ↦ by
        have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        refine ⟨uU', fun y τ hτ ↦ ⟨(hU_pde y τ hτ.1).hasDerivWithinAt, ?_⟩⟩
        rw [Fin.sum_univ_one]
        change uU' y τ - D.diff k * wholeLaplacian D k (fun z ↦ U z τ) y +
          -(a - β * U y τ) * U y τ ≥ 0
        dsimp only [uU']; linarith)
      (fun _ y ↦ by rw [hU_0 y]; exact hu₀_nn y)
      0 ⟨hu₀_nt.choose, by rw [hU_0]; exact hu₀_nt.choose_spec⟩
    exact fun x ↦ hstr x 1 ⟨zero_lt_one, le_rfl⟩
  let m₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : V ↦ U x 1)
  let M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : V ↦ U x 1)
  have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hpos1 x
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (hpos1 x_any)
    (Finset.le_sup' (fun x : V ↦ U x 1) (Finset.mem_univ x_any))
  let uU_shift' : V → ℝ → ℝ := fun y s ↦
    D.diff k * wholeLaplacian D k (fun z ↦ U z (1 + s)) y + U y (1 + s) * (a - β * U y (1 + s))
  have hshift_cmp : ∀ (c : ℝ) (hc : 0 < c),
      (∀ x : V, c ≤ U x 1) → ∀ x : V, ∀ τ ≥ 0, logisticODESol a β c τ ≤ U x (1 + τ) := by
    intro c hc hc_le x τ hτ
    rcases eq_or_lt_of_le hτ with rfl | hpos
    · simpa [logisticODESol_zero ha.ne'] using hc_le x
    · exact wholeLogistic_comparison D k ha hβ hpos
        (fun _ s hs ↦ (logisticODESol_pos ha hβ hc hs.1).le)
        (fun y s hs ↦ hU_nn y (1 + s) (by linarith [hs.1]))
        (isTimeC1Ici_const_logisticODESol Set.univ ha hβ hc)
        (isTimeC1Ici_shift zero_le_one hU_reg)
        ⟨fun _ s ↦ logisticODESol a β c s * (a - β * logisticODESol a β c s),
          fun y s hs ↦ ⟨hasDerivAt_logisticODESol ha hβ hc hs.1.le, by
            have hlap : wholeLaplacian D k (fun _ ↦ logisticODESol a β c s) y = 0 := by simp
            rw [hlap, mul_zero, sub_zero]⟩⟩
        ⟨uU_shift', fun y s hs ↦ ⟨by
          simpa [Function.comp_def, uU_shift'] using
            (hU_pde y (1 + s) (by linarith [hs.1])).comp s ((hasDerivAt_id s).const_add 1),
          by dsimp only [uU_shift']; linarith⟩⟩
        (fun y ↦ by simpa [logisticODESol_zero ha.ne'] using hc_le y) x τ ⟨hpos.le, le_rfl⟩
  have hshift_cmp_hi : ∀ (c : ℝ) (hc : 0 < c),
      (∀ x : V, U x 1 ≤ c) → ∀ x : V, ∀ τ ≥ 0, U x (1 + τ) ≤ logisticODESol a β c τ := by
    intro c hc hc_ge x τ hτ
    rcases eq_or_lt_of_le hτ with rfl | hpos
    · simpa [logisticODESol_zero ha.ne'] using hc_ge x
    · exact wholeLogistic_comparison D k ha hβ hpos
        (fun y s hs ↦ hU_nn y (1 + s) (by linarith [hs.1]))
        (fun _ s hs ↦ (logisticODESol_pos ha hβ hc hs.1).le)
        (isTimeC1Ici_shift zero_le_one hU_reg)
        (isTimeC1Ici_const_logisticODESol Set.univ ha hβ hc)
        ⟨uU_shift', fun y s hs ↦ ⟨by
          simpa [Function.comp_def, uU_shift'] using
            (hU_pde y (1 + s) (by linarith [hs.1])).comp s ((hasDerivAt_id s).const_add 1),
          by dsimp only [uU_shift']; linarith⟩⟩
        ⟨fun _ s ↦ logisticODESol a β c s * (a - β * logisticODESol a β c s),
          fun y s hs ↦ ⟨hasDerivAt_logisticODESol ha hβ hc hs.1.le, by
            have hlap : wholeLaplacian D k (fun _ ↦ logisticODESol a β c s) y = 0 := by simp
            rw [hlap, mul_zero, sub_zero]⟩⟩
        (fun y ↦ by simpa [logisticODESol_zero ha.ne'] using hc_ge y) x τ ⟨hpos.le, le_rfl⟩
  intro x
  rw [← tendsto_shift_atTop_iff (1 : ℝ)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_logisticODESol_atTop ha hβ hm₁_pos)
    (tendsto_logisticODESol_atTop ha hβ hM₁_pos) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact hshift_cmp m₁ hm₁_pos (fun y ↦ Finset.inf'_le (fun z : V ↦ U z 1) (Finset.mem_univ y))
      x τ hτ
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact hshift_cmp_hi M₁ hM₁_pos (fun y ↦ Finset.le_sup' (fun z : V ↦ U z 1) (Finset.mem_univ y))
      x τ hτ

end WholeLogistic

/-! ### Dirichlet Single-Species Logistic Equation (`\eqref{12}`, `[HL]` Theorems 3.8, 4.1, 5.5) -/

section DirichletLogistic

variable {W : Type*} [Fintype W] {m : ℕ}

/-- Solution predicate for the single-species Dirichlet logistic parabolic problem `\eqref{12}` on
`\bar{Ω} × [0, ∞)` (`U = 0` on `∂Ω × [0, ∞)`). -/
def IsDirichletLogisticParabolicSol (D : BoundaryGraphData W m) (k : Fin m) (a β : ℝ)
    (u₀ : W → ℝ) (U : W → ℝ → ℝ) : Prop :=
  IsTimeC1Ici (D.interior : Set W) U ∧
  (∀ x ∈ D.interior, ∀ t > 0,
    HasDerivAt (U x)
      (D.diff k * interiorLaplacian D k (fun y ↦ U y t) x +
        U x t * (a - β * U x t)) t) ∧
  (∀ x ∉ D.interior, ∀ t ≥ 0, U x t = 0) ∧
  (∀ x : W, U x 0 = u₀ x)

/-- Definitional equality for `IsDirichletLogisticParabolicSol`. -/
theorem isDirichletLogisticParabolicSol_def (D : BoundaryGraphData W m) (k : Fin m)
    (a β : ℝ) (u₀ : W → ℝ) (U : W → ℝ → ℝ) :
    IsDirichletLogisticParabolicSol D k a β u₀ U =
      (IsTimeC1Ici (D.interior : Set W) U ∧
      (∀ x ∈ D.interior, ∀ t > 0,
        HasDerivAt (U x)
          (D.diff k * interiorLaplacian D k (fun y ↦ U y t) x +
            U x t * (a - β * U x t)) t) ∧
      (∀ x ∉ D.interior, ∀ t ≥ 0, U x t = 0) ∧
      (∀ x : W, U x 0 = u₀ x)) := (rfl)

/-- Unfolding characterization of `IsDirichletLogisticParabolicSol`. -/
@[simp, grind =]
theorem isDirichletLogisticParabolicSol_iff {D : BoundaryGraphData W m} {k : Fin m}
    {a β : ℝ} {u₀ : W → ℝ} {U : W → ℝ → ℝ} :
    IsDirichletLogisticParabolicSol D k a β u₀ U ↔
      IsTimeC1Ici (D.interior : Set W) U ∧
      (∀ x ∈ D.interior, ∀ t > 0,
        HasDerivAt (U x)
          (D.diff k * interiorLaplacian D k (fun y ↦ U y t) x +
            U x t * (a - β * U x t)) t) ∧
      (∀ x ∉ D.interior, ∀ t ≥ 0, U x t = 0) ∧
      (∀ x : W, U x 0 = u₀ x) := Iff.rfl

private noncomputable def dirichletExtend (D : BoundaryGraphData W m)
    (v : D.interior → ℝ) (x : W) : ℝ := by
  classical
  exact if hx : x ∈ D.interior then v ⟨x, hx⟩ else 0

private lemma dirichletExtend_in (D : BoundaryGraphData W m)
    (v : D.interior → ℝ) (x : D.interior) :
    dirichletExtend D v x.1 = v x := by
  classical
  simp [dirichletExtend, x.2]

private lemma dirichletExtend_out (D : BoundaryGraphData W m)
    (v : D.interior → ℝ) {z : W} (hz : z ∉ D.interior) :
    dirichletExtend D v z = 0 := by
  classical
  simp [dirichletExtend, hz]

private lemma dirichletExtend_sub (D : BoundaryGraphData W m)
    (v₁ v₂ : D.interior → ℝ) (x : W) :
    dirichletExtend D v₁ x - dirichletExtend D v₂ x = dirichletExtend D (v₁ - v₂) x := by
  classical
  by_cases hx : x ∈ D.interior <;> simp [dirichletExtend, hx]

private lemma abs_dirichletExtend_le (D : BoundaryGraphData W m)
    (v : D.interior → ℝ) (x : W) :
    |dirichletExtend D v x| ≤ ‖v‖ := by
  classical
  by_cases hx : x ∈ D.interior
  · rw [dirichletExtend_in D v ⟨x, hx⟩]; exact norm_le_pi_norm v ⟨x, hx⟩
  · rw [dirichletExtend_out D v hx, abs_zero]; exact norm_nonneg v

private lemma dirichletLogistic_comparison (D : BoundaryGraphData W m) (k : Fin m)
    {a β T : ℝ} (ha : 0 < a) (hβ : 0 < β) (hT : 0 < T)
    {u_sub u_sup : W → ℝ → ℝ}
    (hsub_nn : ∀ x : W, ∀ t ∈ Icc 0 T, 0 ≤ u_sub x t)
    (hsup_nn : ∀ x : W, ∀ t ∈ Icc 0 T, 0 ≤ u_sup x t)
    (hreg_sub : IsTimeC1Ici (D.interior : Set W) u_sub)
    (hreg_sup : IsTimeC1Ici (D.interior : Set W) u_sup)
    (hineq_sub : ∃ u_sub' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u_sub x) (u_sub' x t) t ∧
      u_sub' x t - D.diff k * interiorLaplacian D k (fun y ↦ u_sub y t) x ≤
        u_sub x t * (a - β * u_sub x t))
    (hineq_sup : ∃ u_sup' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u_sup x) (u_sup' x t) t ∧
      u_sup x t * (a - β * u_sup x t) ≤
        u_sup' x t - D.diff k * interiorLaplacian D k (fun y ↦ u_sup y t) x)
    (hbc : ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, u_sub x t ≤ u_sup x t)
    (hinit : ∀ x : W, u_sub x 0 ≤ u_sup x 0) :
    ∀ x : W, ∀ t ∈ Icc 0 T, u_sub x t ≤ u_sup x t := by
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  let dirBk : Fin m → BoundaryKind := fun _ ↦ .dirichlet
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_on_Icc hT.le (fun y ↦ (hreg_sub.1 y).mono Icc_subset_Ici_self)
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_on_Icc hT.le (fun y ↦ (hreg_sup.1 y).mono Icc_subset_Ici_self)
  obtain ⟨u₁', hu₁⟩ := hineq_sub
  obtain ⟨u₂', hu₂⟩ := hineq_sup
  exact scalar_comparison_boundary D dirBk k hT
    (f := fun _ _ s ↦ s * (a - β * s)) (u_sub := u_sub) (u_sup := u_sup)
    ⟨a + 2 * β * max M₁ M₂, fun y _ t ht ↦ logisticReaction_lipschitz_le ha.le hβ.le
      (hsub_nn y t (Ioc_subset_Icc_self ht))
      (((le_abs_self _).trans (hM₁ y t (Ioc_subset_Icc_self ht))).trans (le_max_left _ _))
      (hsup_nn y t (Ioc_subset_Icc_self ht))
      (((le_abs_self _).trans (hM₂ y t (Ioc_subset_Icc_self ht))).trans (le_max_right _ _))⟩
    (isTimeC1On_of_isTimeC1Ici hreg_sub) (isTimeC1On_of_isTimeC1Ici hreg_sup)
    ⟨u₁', fun y hy t ht ↦ ⟨(hu₁ y hy t ht).1.hasDerivWithinAt,
      by rw [parabolicBoundaryVal_apply]; exact (hu₁ y hy t ht).2⟩⟩
    ⟨u₂', fun y hy t ht ↦ ⟨(hu₂ y hy t ht).1.hasDerivWithinAt,
      by rw [parabolicBoundaryVal_apply]; exact (hu₂ y hy t ht).2⟩⟩
    (fun z hz t ht ↦ by
      rw [boundaryOp_dirichlet D (rfl : dirBk k = .dirichlet),
        boundaryOp_dirichlet D (rfl : dirBk k = .dirichlet)]
      exact hbc z hz t ht)
    hinit

/-- Global existence, uniqueness, nonnegativity, and uniform upper bound for the single-species
Dirichlet logistic parabolic problem `\eqref{12}` (`[HL]` Theorem 5.5, well-posedness). -/
theorem existsUnique_dirichletLogisticParabolicSol (D : BoundaryGraphData W m) (k : Fin m)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {u₀ : W → ℝ} (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0) :
    ∃ U : W → ℝ → ℝ,
      IsDirichletLogisticParabolicSol D k a β u₀ U ∧
      (∀ x : W, ∀ t ≥ 0, 0 ≤ U x t) ∧
      (∀ x : W, ∀ t ≥ 0,
        U x t ≤ max (a / β) (Finset.univ.sup'
          ⟨D.interior_nonempty.choose, Finset.mem_univ _⟩ u₀)) ∧
      ∀ U₁ : W → ℝ → ℝ, IsDirichletLogisticParabolicSol D k a β u₀ U₁ →
        (∀ x : W, ∀ t ≥ 0, 0 ≤ U₁ x t) →
        ∀ x : W, ∀ t ≥ 0, U₁ x t = U x t := by
  classical
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  let dirBk : Fin m → BoundaryKind := fun _ ↦ .dirichlet
  let M : ℝ := max (a / β) (Finset.univ.sup' Finset.univ_nonempty u₀)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos ha hβ) (le_max_left _ _)
  have hu₀_le_M : ∀ x : W, u₀ x ≤ M := fun x ↦
    (Finset.le_sup' u₀ (Finset.mem_univ x)).trans (le_max_right _ _)
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun x : W ↦ ∑ y : W, D.weight k y x / D.meas k x)
  have hdmax_nn : 0 ≤ dmax :=
    (Finset.sum_nonneg fun y _ ↦
      div_nonneg ((D.isWeight k).nonneg y x_any) (D.meas_pos k x_any).le).trans
      (Finset.le_sup' (fun x : W ↦ ∑ y : W, D.weight k y x / D.meas k x)
        (Finset.mem_univ x_any))
  let L : ℝ≥0 :=
    ⟨D.diff k * (2 * dmax) + (a + 2 * β * M), by have := (D.diff_pos k).le; positivity⟩
  let F : (D.interior → ℝ) → (D.interior → ℝ) := fun v x ↦
    D.diff k * interiorLaplacian D k (dirichletExtend D v) x.1 + clampedLogisticRHS a β M (v x)
  have hF_lip : LipschitzWith L F :=
    lipschitzWith_diffusion_clamped (D.diff_pos k).le (by positivity) (fun v₁ v₂ x ↦ by
      have hdiff_eq : interiorLaplacian D k (dirichletExtend D v₁) x.1 -
          interiorLaplacian D k (dirichletExtend D v₂) x.1 =
          ∑ y : W, (dirichletExtend D (v₁ - v₂) y - dirichletExtend D (v₁ - v₂) x.1) *
            (D.weight k y x.1 / D.meas k x.1) := by
        simp only [interiorLaplacian_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← sub_mul, sub_sub_sub_comm, dirichletExtend_sub, dirichletExtend_sub]
      have hdeg : ∑ y : W, D.weight k y x.1 / D.meas k x.1 ≤ dmax :=
        Finset.le_sup' (fun z : W ↦ ∑ y : W, D.weight k y z / D.meas k z) (Finset.mem_univ x.1)
      calc |interiorLaplacian D k (dirichletExtend D v₁) x.1 -
              interiorLaplacian D k (dirichletExtend D v₂) x.1|
        _ ≤ ∑ y : W, |(dirichletExtend D (v₁ - v₂) y - dirichletExtend D (v₁ - v₂) x.1) *
              (D.weight k y x.1 / D.meas k x.1)| := by
            rw [hdiff_eq]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : W, (2 * ‖v₁ - v₂‖) * (D.weight k y x.1 / D.meas k x.1) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hw := div_nonneg ((D.isWeight k).nonneg y x.1) (D.meas_pos k x.1).le
            rw [abs_mul, abs_of_nonneg hw]
            refine mul_le_mul_of_nonneg_right ?_ hw
            calc |dirichletExtend D (v₁ - v₂) y - dirichletExtend D (v₁ - v₂) x.1|
              _ ≤ |dirichletExtend D (v₁ - v₂) y| + |dirichletExtend D (v₁ - v₂) x.1| :=
                  abs_sub _ _
              _ ≤ ‖v₁ - v₂‖ + ‖v₁ - v₂‖ :=
                  add_le_add (abs_dirichletExtend_le D (v₁ - v₂) y)
                    (abs_dirichletExtend_le D (v₁ - v₂) x.1)
              _ = 2 * ‖v₁ - v₂‖ := by ring
        _ = (2 * ‖v₁ - v₂‖) * ∑ y : W, D.weight k y x.1 / D.meas k x.1 := by rw [← Finset.mul_sum]
        _ ≤ (2 * ‖v₁ - v₂‖) * dmax := mul_le_mul_of_nonneg_left hdeg (by positivity)
        _ = (2 * dmax) * ‖v₁ - v₂‖ := by ring) ha.le hβ.le hM_pos.le
  obtain ⟨v, hv_cont, hv_0, hv_deriv, hv_dIcc⟩ :=
    exists_global_ode_of_lipschitz hF_lip (fun x : D.interior ↦ u₀ x.1)
  let U : W → ℝ → ℝ := fun x t ↦ dirichletExtend D (v t) x
  have hU_0 : ∀ x : W, U x 0 = u₀ x := fun x ↦ by
    dsimp only [U]; by_cases hx : x ∈ D.interior
    · rw [dirichletExtend_in D (v 0) ⟨x, hx⟩, hv_0]
    · rw [dirichletExtend_out D (v 0) hx, hu₀_bc x hx]
  have hU_bc : ∀ x ∉ D.interior, ∀ t ≥ 0, U x t = 0 := fun x hx t _ ↦
    dirichletExtend_out D (v t) hx
  have hU_reg : IsTimeC1Ici (D.interior : Set W) U := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ D.interior
      · rw [show U x = fun t ↦ v t ⟨x, hx⟩ from funext fun t ↦ dirichletExtend_in D (v t) ⟨x, hx⟩]
        exact (continuous_apply (⟨x, hx⟩ : D.interior)).comp_continuousOn hv_cont
      · rw [show U x = fun _ ↦ 0 from funext fun t ↦ dirichletExtend_out D (v t) hx]
        exact continuousOn_const
    · refine ⟨fun x t ↦ if hx : x ∈ D.interior then F (v t) ⟨x, hx⟩ else 0, ?_, ?_⟩
      · intro x hx
        have heq : (fun t ↦ if hx' : x ∈ D.interior then F (v t) ⟨x, hx'⟩ else 0) =
            fun t ↦ F (v t) ⟨x, hx⟩ := funext fun t ↦ dite_eq_left_of_eq_true (eq_true hx)
        change ContinuousOn (fun t ↦ if hx' : x ∈ D.interior then F (v t) ⟨x, hx'⟩ else 0) (Ioi 0)
        rw [heq]
        exact ((continuous_apply (⟨x, hx⟩ : D.interior)).comp hF_lip.continuous).comp_continuousOn
          (hv_cont.mono Ioi_subset_Ici_self)
      · intro x hx t ht
        have hx' : x ∈ D.interior := hx
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hx')]
        rw [show U x = fun τ ↦ v τ ⟨x, hx'⟩ from funext fun τ ↦ dirichletExtend_in D (v τ) ⟨x, hx'⟩]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
          ⟨x, hx'⟩).hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht))
  have hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_0]; exact hu₀_nn x
    · exact scalar_comparison_boundary D dirBk k hpos
        (f := fun _ _ s ↦ clampedLogisticRHS a β M s) (u_sub := fun _ _ ↦ 0) (u_sup := U)
        ⟨a + 2 * β * M, fun _ _ _ _ ↦ clampedLogisticRHS_lipschitz ha.le hβ.le hM_pos.le _ _⟩
        (isTimeC1On_const (D.interior : Set W) t (fun _ ↦ 0))
        (isTimeC1On_of_isTimeC1Ici hU_reg)
        ⟨fun _ _ ↦ 0, fun y _ τ _ ↦ ⟨hasDerivWithinAt_const _ _ _, by
          simp [parabolicBoundaryVal_apply, clampedLogisticRHS, clamp0M]⟩⟩
        ⟨fun y τ ↦ if hy : y ∈ D.interior then F (v τ) ⟨y, hy⟩ else 0, fun y hy τ hτ ↦ by
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hy)]
          have heq : U y = fun s ↦ v s ⟨y, hy⟩ := funext fun s ↦ dirichletExtend_in D (v s) ⟨y, hy⟩
          refine ⟨heq ▸ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
              ⟨y, hy⟩).hasFDerivAt.comp_hasDerivWithinAt τ
              (hv_dIcc t hpos τ (Ioc_subset_Icc_self hτ))), ?_⟩
          rw [parabolicBoundaryVal_apply, congrFun heq τ]; dsimp only [F]; linarith⟩
        (fun z hz τ hτ ↦ by
          rw [boundaryOp_dirichlet D (rfl : dirBk k = .dirichlet),
            boundaryOp_dirichlet D (rfl : dirBk k = .dirichlet), hU_bc z hz τ hτ.1])
        (fun y ↦ by rw [hU_0]; exact hu₀_nn y) x t ⟨hpos.le, le_rfl⟩
  have hU_le_M : ∀ x : W, ∀ t ≥ 0, U x t ≤ M := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_0]; exact hu₀_le_M x
    · exact scalar_comparison_boundary D dirBk k hpos
        (f := fun _ _ s ↦ clampedLogisticRHS a β M s) (u_sub := U) (u_sup := fun _ _ ↦ M)
        ⟨a + 2 * β * M, fun _ _ _ _ ↦ clampedLogisticRHS_lipschitz ha.le hβ.le hM_pos.le _ _⟩
        (isTimeC1On_of_isTimeC1Ici hU_reg)
        (isTimeC1On_const (D.interior : Set W) t (fun _ ↦ M))
        ⟨fun y τ ↦ if hy : y ∈ D.interior then F (v τ) ⟨y, hy⟩ else 0, fun y hy τ hτ ↦ by
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hy)]
          have heq : U y = fun s ↦ v s ⟨y, hy⟩ := funext fun s ↦ dirichletExtend_in D (v s) ⟨y, hy⟩
          refine ⟨heq ▸ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
              ⟨y, hy⟩).hasFDerivAt.comp_hasDerivWithinAt τ
              (hv_dIcc t hpos τ (Ioc_subset_Icc_self hτ))), ?_⟩
          rw [parabolicBoundaryVal_apply, congrFun heq τ]; dsimp only [F]; linarith⟩
        ⟨fun _ _ ↦ 0, fun y _ _ _ ↦ ⟨hasDerivWithinAt_const _ _ _, by
          rw [parabolicBoundaryVal_apply, clampedLogisticRHS_eq hM_pos.le le_rfl]
          have hlap : interiorLaplacian D k (fun _ ↦ M) y = 0 := by simp
          rw [hlap, mul_zero, sub_zero]
          have hab : a - β * M ≤ 0 := by
            have := (div_le_iff₀ hβ).mp (le_max_left (a / β)
              (Finset.univ.sup' Finset.univ_nonempty u₀))
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hM_pos.le hab⟩⟩
        (fun z hz τ hτ ↦ by
          rw [boundaryOp_dirichlet D (rfl : dirBk k = .dirichlet),
            boundaryOp_dirichlet D (rfl : dirBk k = .dirichlet), hU_bc z hz τ hτ.1]
          exact hM_pos.le)
        (fun y ↦ by rw [hU_0]; exact hu₀_le_M y) x t ⟨hpos.le, le_rfl⟩
  have hU_sol : IsDirichletLogisticParabolicSol D k a β u₀ U := by
    refine ⟨hU_reg, fun x hx t ht ↦ ?_, hU_bc, hU_0⟩
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
      ⟨x, hx⟩).hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht)
    rw [show U x = fun τ ↦ v τ ⟨x, hx⟩ from funext fun τ ↦ dirichletExtend_in D (v τ) ⟨x, hx⟩]
    refine hd.congr_deriv ?_
    have hUx : U x t = v t ⟨x, hx⟩ := dirichletExtend_in D (v t) ⟨x, hx⟩
    dsimp only; rw [ContinuousLinearMap.proj_apply]; dsimp only [F]
    rw [← hUx, clampedLogisticRHS_eq (hU_nn x t ht.le) (hU_le_M x t ht.le)]
  refine ⟨U, hU_sol, hU_nn, hU_le_M, fun U₁ hU₁ hU₁_nn x t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hU₁.2.2.2 x, hU_0 x]
  · let u₁' : W → ℝ → ℝ := fun y τ ↦
      D.diff k * interiorLaplacian D k (fun z ↦ U₁ z τ) y + U₁ y τ * (a - β * U₁ y τ)
    let u' : W → ℝ → ℝ := fun y τ ↦
      D.diff k * interiorLaplacian D k (fun z ↦ U z τ) y + U y τ * (a - β * U y τ)
    have h12 := dirichletLogistic_comparison D k ha hβ hpos
      (fun y τ hτ ↦ hU₁_nn y τ hτ.1) (fun y τ hτ ↦ hU_nn y τ hτ.1) hU₁.1 hU_reg
      ⟨u₁', fun y hy τ hτ ↦ ⟨hU₁.2.1 y hy τ hτ.1, by dsimp only [u₁']; linarith⟩⟩
      ⟨u', fun y hy τ hτ ↦ ⟨hU_sol.2.1 y hy τ hτ.1, by dsimp only [u']; linarith⟩⟩
      (fun z hz τ hτ ↦ by rw [hU₁.2.2.1 z hz τ hτ.1, hU_bc z hz τ hτ.1])
      (fun y ↦ by rw [hU₁.2.2.2 y, hU_0 y]) x t ⟨hpos.le, le_rfl⟩
    have h21 := dirichletLogistic_comparison D k ha hβ hpos
      (fun y τ hτ ↦ hU_nn y τ hτ.1) (fun y τ hτ ↦ hU₁_nn y τ hτ.1) hU_reg hU₁.1
      ⟨u', fun y hy τ hτ ↦ ⟨hU_sol.2.1 y hy τ hτ.1, by dsimp only [u']; linarith⟩⟩
      ⟨u₁', fun y hy τ hτ ↦ ⟨hU₁.2.1 y hy τ hτ.1, by dsimp only [u₁']; linarith⟩⟩
      (fun z hz τ hτ ↦ by rw [hU_bc z hz τ hτ.1, hU₁.2.2.1 z hz τ hτ.1])
      (fun y ↦ by rw [hU_0 y, hU₁.2.2.2 y]) x t ⟨hpos.le, le_rfl⟩
    exact le_antisymm h12 h21

private lemma dirichletLogisticParabolicSol_le_of_le (D : BoundaryGraphData W m) (k : Fin m)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {u₀₁ u₀₂ : W → ℝ} (hu₀_le : ∀ x : W, u₀₁ x ≤ u₀₂ x)
    {U₁ U₂ : W → ℝ → ℝ}
    (hU₁ : IsDirichletLogisticParabolicSol D k a β u₀₁ U₁)
    (hU₂ : IsDirichletLogisticParabolicSol D k a β u₀₂ U₂)
    (hU₁_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U₁ x t)
    (hU₂_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U₂ x t) :
    ∀ x : W, ∀ t ≥ 0, U₁ x t ≤ U₂ x t := by
  intro x t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hU₁.2.2.2 x, hU₂.2.2.2 x]; exact hu₀_le x
  · let u₁' : W → ℝ → ℝ := fun y τ ↦
      D.diff k * interiorLaplacian D k (fun z ↦ U₁ z τ) y + U₁ y τ * (a - β * U₁ y τ)
    let u₂' : W → ℝ → ℝ := fun y τ ↦
      D.diff k * interiorLaplacian D k (fun z ↦ U₂ z τ) y + U₂ y τ * (a - β * U₂ y τ)
    exact dirichletLogistic_comparison D k ha hβ hpos
      (fun y τ hτ ↦ hU₁_nn y τ hτ.1) (fun y τ hτ ↦ hU₂_nn y τ hτ.1) hU₁.1 hU₂.1
      ⟨u₁', fun y hy τ hτ ↦ ⟨hU₁.2.1 y hy τ hτ.1, by dsimp only [u₁']; linarith⟩⟩
      ⟨u₂', fun y hy τ hτ ↦ ⟨hU₂.2.1 y hy τ hτ.1, by dsimp only [u₂']; linarith⟩⟩
      (fun z hz τ hτ ↦ by rw [hU₁.2.2.1 z hz τ hτ.1, hU₂.2.2.1 z hz τ hτ.1])
      (fun y ↦ by rw [hU₁.2.2.2 y, hU₂.2.2.2 y]; exact hu₀_le y) x t ⟨hpos.le, le_rfl⟩

private lemma dirichletLogisticParabolicSol_shift (D : BoundaryGraphData W m) (k : Fin m)
    {a β t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u₀ : W → ℝ} {U : W → ℝ → ℝ}
    (hU : IsDirichletLogisticParabolicSol D k a β u₀ U) :
    IsDirichletLogisticParabolicSol D k a β (fun x ↦ U x t₀) (fun x τ ↦ U x (t₀ + τ)) := by
  refine ⟨isTimeC1Ici_shift ht₀ hU.1, fun x hx τ hτ ↦ ?_,
    fun x hx τ hτ ↦ hU.2.2.1 x hx (t₀ + τ) (by linarith), fun x ↦ by simp⟩
  simpa [Function.comp_def] using
    (hU.2.1 x hx (t₀ + τ) (by linarith)).comp τ ((hasDerivAt_id τ).const_add t₀)

private lemma dirichletLogisticParabolicSol_stationary (D : BoundaryGraphData W m) (k : Fin m)
    {a β : ℝ} {s : W → ℝ}
    (hs : WeightedGraph.IsDirichletLogisticSol
      (D.weight k) (D.meas k) D.interior (D.diff k) a β s) :
    IsDirichletLogisticParabolicSol D k a β s (fun x _ ↦ s x) := by
  refine ⟨isTimeC1Ici_const (D.interior : Set W) s,
    fun x hx t _ ↦ ?_, fun x hx _ _ ↦ hs.1 x hx, fun _ ↦ rfl⟩
  have h0 : D.diff k * interiorLaplacian D k s x + s x * (a - β * s x) = 0 := by
    have heq := hs.2 x hx; rw [interiorLaplacian_def]; linarith
  rw [h0]; exact hasDerivAt_const t (s x)

private lemma antitoneOn_of_dirichletLogisticParabolicSol_le_init (D : BoundaryGraphData W m)
    (k : Fin m) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {u₀ : W → ℝ} {U : W → ℝ → ℝ}
    (hU : IsDirichletLogisticParabolicSol D k a β u₀ U)
    (hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t)
    (hle0 : ∀ x : W, ∀ h ≥ 0, U x h ≤ u₀ x) :
    ∀ x : W, AntitoneOn (U x) (Ici 0) := by
  intro x t₁ ht₁ t₂ ht₂ hle
  have hh : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hcmp := dirichletLogisticParabolicSol_le_of_le D k ha hβ
    (fun y ↦ hle0 y (t₂ - t₁) hh)
    (dirichletLogisticParabolicSol_shift D k hh hU) hU
    (fun y τ hτ ↦ hU_nn y (t₂ - t₁ + τ) (by linarith)) hU_nn x t₁ (mem_Ici.mp ht₁)
  simpa [sub_add_cancel] using hcmp

private lemma monotoneOn_of_dirichletLogisticParabolicSol_ge_init (D : BoundaryGraphData W m)
    (k : Fin m) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {u₀ : W → ℝ} {U : W → ℝ → ℝ}
    (hU : IsDirichletLogisticParabolicSol D k a β u₀ U)
    (hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t)
    (hge0 : ∀ x : W, ∀ h ≥ 0, u₀ x ≤ U x h) :
    ∀ x : W, MonotoneOn (U x) (Ici 0) := by
  intro x t₁ ht₁ t₂ ht₂ hle
  have hh : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hcmp := dirichletLogisticParabolicSol_le_of_le D k ha hβ
    (fun y ↦ hge0 y (t₂ - t₁) hh)
    hU (dirichletLogisticParabolicSol_shift D k hh hU)
    hU_nn (fun y τ hτ ↦ hU_nn y (t₂ - t₁ + τ) (by linarith)) x t₁ (mem_Ici.mp ht₁)
  simpa [sub_add_cancel] using hcmp

private lemma isDirichletLogisticSol_of_tendsto (D : BoundaryGraphData W m) (k : Fin m)
    {a β : ℝ} {u₀ : W → ℝ} {U : W → ℝ → ℝ}
    (hU : IsDirichletLogisticParabolicSol D k a β u₀ U)
    (hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t)
    {s : W → ℝ} (hlim : ∀ x : W, Tendsto (U x) atTop (𝓝 (s x))) :
    WeightedGraph.IsDirichletLogisticSol (D.weight k) (D.meas k) D.interior (D.diff k) a β s ∧
      ∀ x : W, 0 ≤ s x := by
  classical
  have hs_nn : ∀ x : W, 0 ≤ s x := fun x ↦ by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hlim x) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hU_nn x t ht
  have hs_out : ∀ x ∉ D.interior, s x = 0 := fun x hx ↦ by
    refine tendsto_nhds_unique (hlim x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hU.2.2.1 x hx t ht).symm
  refine ⟨⟨hs_out, fun x hx ↦ ?_⟩, hs_nn⟩
  let g : ℝ → ℝ := fun t ↦
    D.diff k * interiorLaplacian D k (fun y ↦ U y t) x + U x t * (a - β * U x t)
  let L : ℝ := D.diff k * interiorLaplacian D k s x + s x * (a - β * s x)
  have hg_lim : Tendsto g atTop (𝓝 L) := by
    have hlap_lim : Tendsto (fun t ↦ interiorLaplacian D k (fun y ↦ U y t) x)
        atTop (𝓝 (interiorLaplacian D k s x)) := by
      simp only [interiorLaplacian_apply]
      refine Finset.univ.induction_on (by simp) fun y S hy ih ↦ ?_
      simpa only [Finset.sum_insert hy] using (((hlim y).sub (hlim x)).mul_const _).add ih
    exact (tendsto_const_nhds.mul hlap_lim).add
      ((hlim x).mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hlim x))))
  have hmvt : ∀ n : ℕ, ∃ c : ℝ, (n : ℝ) + 1 < c ∧ c < (n : ℝ) + 2 ∧
      g c = U x ((n : ℝ) + 2) - U x ((n : ℝ) + 1) := fun n ↦ by
    have hab : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    have hsub : Icc ((n : ℝ) + 1) ((n : ℝ) + 2) ⊆ Ici 0 := fun t ht ↦
      mem_Ici.mpr (by linarith [ht.1])
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (U x) g hab
      ((hU.1.1 x).mono hsub) (fun t ht ↦ hU.2.1 x hx t (by linarith [ht.1]))
    have hden : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
    rw [hden, div_one] at hceq; exact ⟨c, hc.1, hc.2, hceq⟩
  choose c hc_gt _ hc_eq using hmvt
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc_gt n).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hgc_lim : Tendsto (fun n : ℕ ↦ g (c n)) atTop (𝓝 L) := hg_lim.comp hc_top
  have hdiff_lim : Tendsto (fun n : ℕ ↦ U x ((n : ℝ) + 2) - U x ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ U x ((n : ℝ) + 2)) atTop (𝓝 (s x)) :=
      (hlim x).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ U x ((n : ℝ) + 1)) atTop (𝓝 (s x)) :=
      (hlim x).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sub_self] using h2.sub h1
  have hL0 : L = 0 := tendsto_nhds_unique hgc_lim (by simpa only [hc_eq] using hdiff_lim)
  dsimp only [L] at hL0; rw [interiorLaplacian_def] at hL0; linarith

private lemma dirichlet_eigen_laplacian_scale (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (c : ℝ) {y : W} (hy : y ∈ D.interior) :
    0 - D.diff k * interiorLaplacian D k (fun z ↦ c * φ z) y =
      (lam₀ * D.diff k) * (c * φ y) := by
  have hlap : interiorLaplacian D k (fun z ↦ c * φ z) y =
      -(c * WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ y) := by
    rw [interiorLaplacian_def]
    change -WeightedGraph.measureLaplacian (D.weight k) (D.meas k) (c • φ) y = _
    rw [WeightedGraph.measureLaplacian_smul]
  have h1 : 0 - D.diff k * -(c * WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ y) =
      D.diff k * c * WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ y := by ring
  rw [hlap, h1, heig.2.2 y hy]; ring

private lemma dirichletEigenvalue_pos (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (hφ_pos : ∀ x ∈ D.interior, 0 < φ x) :
    0 < lam₀ := by
  obtain ⟨zb, hzb⟩ := D.boundary_nonempty
  obtain ⟨xb, hxb, hwb⟩ := D.boundary_adj k zb hzb
  have hwb' : 0 < D.weight k xb zb := by rw [(D.isWeight k).symm]; exact hwb
  have hray := WeightedGraph.sum_mul_measureLaplacian_eq (D.isWeight k).symm
    (fun x ↦ (D.meas_pos k x).ne') D.interior heig.2.1
  have hlhs : ∑ x ∈ D.interior, D.meas k x * φ x *
      WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ x =
      lam₀ * ∑ x ∈ D.interior, D.meas k x * φ x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [heig.2.2 x hx]; ring
  have hsum_pos : 0 < ∑ x : W, ∑ y : W, D.weight k x y * (φ x - φ y) ^ 2 := by
    have hterm : 0 < D.weight k xb zb * (φ xb - φ zb) ^ 2 := by
      rw [heig.2.1 zb hzb, sub_zero]; exact mul_pos hwb' (sq_pos_of_pos (hφ_pos xb hxb))
    have hinner : 0 < ∑ y : W, D.weight k xb y * (φ xb - φ y) ^ 2 :=
      Finset.sum_pos' (fun y _ ↦ mul_nonneg ((D.isWeight k).nonneg xb y) (sq_nonneg _))
        ⟨zb, Finset.mem_univ zb, hterm⟩
    exact Finset.sum_pos'
      (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg ((D.isWeight k).nonneg x y) (sq_nonneg _))
      ⟨xb, Finset.mem_univ xb, hinner⟩
  have hnorm_pos : 0 < ∑ x ∈ D.interior, D.meas k x * φ x ^ 2 :=
    Finset.sum_pos' (fun x hx ↦ mul_nonneg (D.meas_pos k x).le (sq_nonneg _))
      ⟨xb, hxb, mul_pos (D.meas_pos k xb) (sq_pos_of_pos (hφ_pos xb hxb))⟩
  have hprod_pos : 0 < lam₀ * ∑ x ∈ D.interior, D.meas k x * φ x ^ 2 := by
    rw [← hlhs, hray]; exact mul_pos (by positivity) hsum_pos
  exact pos_of_mul_pos_left hprod_pos hnorm_pos.le

private lemma exists_const_mul_eigen_ge (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (hφ_pos : ∀ x ∈ D.interior, 0 < φ x)
    {u₀ : W → ℝ} (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0) :
    ∃ C > 0, ∀ x : W, u₀ x ≤ C * φ x := by
  let φmin : ℝ := D.interior.inf' D.interior_nonempty φ
  have hφmin_pos : 0 < φmin := (Finset.lt_inf'_iff D.interior_nonempty).mpr hφ_pos
  let M₀ : ℝ := D.interior.sup' D.interior_nonempty u₀
  let C : ℝ := max 1 (M₀ / φmin)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  by_cases hx : x ∈ D.interior
  · exact (Finset.le_sup' u₀ hx).trans
      (((div_le_iff₀ hφmin_pos).mp (le_max_right 1 (M₀ / φmin))).trans
        (mul_le_mul_of_nonneg_left (Finset.inf'_le φ hx) hC_pos.le))
  · rw [hu₀_bc x hx, heig.2.1 x hx, mul_zero]

/-- Extinction `U(x, t) → 0` as `t → ∞` for the single-species Dirichlet logistic problem
`\eqref{12}` when `a ≤ λ₀ d_k` (`[HL]` Theorem 5.5, subcritical and critical regimes). -/
theorem tendsto_dirichletLogistic_zero_of_le (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (hφ_pos : ∀ x ∈ D.interior, 0 < φ x)
    {a β : ℝ} (ha : 0 < a) (hale : a ≤ lam₀ * D.diff k) (hβ : 0 < β)
    {u₀ : W → ℝ} (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0)
    {U : W → ℝ → ℝ} (hU : IsDirichletLogisticParabolicSol D k a β u₀ U)
    (hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t) :
    ∀ x : W, Tendsto (U x) atTop (𝓝 0) := by
  classical
  obtain ⟨x_any, hx_any⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  have : 0 ≤ u₀ x_any := hu₀_nn x_any
  obtain ⟨C, hC_pos, hC_ge⟩ := exists_const_mul_eigen_ge D k heig hφ_pos hu₀_bc
  rcases lt_or_eq_of_le hale with halt | haeq
  · let γ : ℝ := lam₀ * D.diff k - a
    have hγ_pos : 0 < γ := sub_pos.mpr halt
    let u_sup : W → ℝ → ℝ := fun x t ↦ C * Real.exp (-γ * t) * φ x
    have hsup_nn : ∀ x : W, ∀ t : ℝ, 0 ≤ u_sup x t := fun x t ↦ by
      by_cases hx : x ∈ D.interior
      · exact mul_nonneg (mul_nonneg hC_pos.le (Real.exp_pos _).le) (hφ_pos x hx).le
      · simp [u_sup, heig.2.1 x hx]
    have hsup_reg : IsTimeC1Ici (D.interior : Set W) u_sup := by
      refine ⟨fun x ↦ ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul continuous_const).continuousOn, ?_⟩
      refine ⟨fun x t ↦ -γ * u_sup x t,
        fun x _ ↦ (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).mul continuous_const)).continuousOn,
        fun x _ t _ ↦ ?_⟩
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-γ * τ)) (Real.exp (-γ * t) * (-γ)) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (-γ * t)).comp t ((hasDerivAt_id t).const_mul (-γ))
      convert (hexp.const_mul C).mul_const (φ x) using 1; dsimp only [u_sup]; ring
    have hU_le_sup : ∀ x : W, ∀ t ≥ 0, U x t ≤ u_sup x t := by
      intro x t ht
      rcases eq_or_lt_of_le ht with rfl | hpos
      · rw [hU.2.2.2 x]; simpa [u_sup] using hC_ge x
      · let u' : W → ℝ → ℝ := fun y τ ↦
          D.diff k * interiorLaplacian D k (fun z ↦ U z τ) y + U y τ * (a - β * U y τ)
        exact dirichletLogistic_comparison D k ha hβ hpos
          (fun y τ hτ ↦ hU_nn y τ hτ.1) (fun y τ _ ↦ hsup_nn y τ) hU.1 hsup_reg
          ⟨u', fun y hy τ hτ ↦ ⟨hU.2.1 y hy τ hτ.1, by dsimp only [u']; linarith⟩⟩
          ⟨fun y τ ↦ -γ * u_sup y τ, fun y hy τ _ ↦ by
            have hexp : HasDerivAt (fun s ↦ Real.exp (-γ * s)) (Real.exp (-γ * τ) * (-γ)) τ := by
              simpa [Function.comp_def] using
                (Real.hasDerivAt_exp (-γ * τ)).comp τ ((hasDerivAt_id τ).const_mul (-γ))
            have hd : HasDerivAt (u_sup y) (-γ * u_sup y τ) τ := by
              convert (hexp.const_mul C).mul_const (φ y) using 1; dsimp only [u_sup]; ring
            refine ⟨hd, ?_⟩
            have hscale := dirichlet_eigen_laplacian_scale D k heig (C * Real.exp (-γ * τ)) hy
            have hpar : -γ * u_sup y τ - D.diff k * interiorLaplacian D k (fun z ↦ u_sup z τ) y =
                a * u_sup y τ := by
              change -γ * u_sup y τ -
                D.diff k * interiorLaplacian D k (fun z ↦ (C * Real.exp (-γ * τ)) * φ z) y =
                a * u_sup y τ
              dsimp only [u_sup, γ] at hscale ⊢; linarith
            rw [hpar]; nlinarith [hsup_nn y τ, mul_nonneg hβ.le (sq_nonneg (u_sup y τ))]⟩
          (fun z hz τ hτ ↦ by rw [hU.2.2.1 z hz τ hτ.1]; simp [u_sup, heig.2.1 z hz])
          (fun y ↦ by rw [hU.2.2.2 y]; simpa [u_sup] using hC_ge y) x t ⟨hpos.le, le_rfl⟩
    intro x
    have hsup_lim : Tendsto (u_sup x) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.Tendsto.const_mul_atTop hγ_pos tendsto_id)
      simpa [u_sup] using (tendsto_const_nhds.mul hexp0).mul_const (φ x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hU_nn x t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hU_le_sup x t ht
  · let w₀ : W → ℝ := fun x ↦ C * φ x
    have hw₀_nn : ∀ x : W, 0 ≤ w₀ x := fun x ↦ by
      by_cases hx : x ∈ D.interior
      · exact mul_nonneg hC_pos.le (hφ_pos x hx).le
      · simp [w₀, heig.2.1 x hx]
    have hw₀_bc : ∀ x ∉ D.interior, w₀ x = 0 := fun x hx ↦ by simp [w₀, heig.2.1 x hx]
    obtain ⟨Wsol, hWsol, hWsol_nn, _, _⟩ :=
      existsUnique_dirichletLogisticParabolicSol D k ha hβ hw₀_nn hw₀_bc
    have hWsol_le_w₀ : ∀ x : W, ∀ t ≥ 0, Wsol x t ≤ w₀ x := by
      intro x t ht
      rcases eq_or_lt_of_le ht with rfl | hpos
      · rw [hWsol.2.2.2 x]
      · let uw' : W → ℝ → ℝ := fun y τ ↦
          D.diff k * interiorLaplacian D k (fun z ↦ Wsol z τ) y + Wsol y τ * (a - β * Wsol y τ)
        exact dirichletLogistic_comparison D k ha hβ hpos
          (fun y τ hτ ↦ hWsol_nn y τ hτ.1) (fun y _ _ ↦ hw₀_nn y) hWsol.1
          (isTimeC1Ici_const (D.interior : Set W) w₀)
          ⟨uw', fun y hy τ hτ ↦ ⟨hWsol.2.1 y hy τ hτ.1, by dsimp only [uw']; linarith⟩⟩
          ⟨fun _ _ ↦ 0, fun y hy _ _ ↦ ⟨hasDerivAt_const _ _, by
            have hscale := dirichlet_eigen_laplacian_scale D k heig C hy
            have hpar : 0 - D.diff k * interiorLaplacian D k w₀ y = a * w₀ y := by
              dsimp only [w₀] at hscale ⊢; rw [hscale, haeq]
            rw [hpar]; nlinarith [hw₀_nn y, mul_nonneg hβ.le (sq_nonneg (w₀ y))]⟩⟩
          (fun z hz τ hτ ↦ by rw [hWsol.2.2.1 z hz τ hτ.1, hw₀_bc z hz])
          (fun y ↦ by rw [hWsol.2.2.2 y]) x t ⟨hpos.le, le_rfl⟩
    have hWsol_anti : ∀ x : W, AntitoneOn (Wsol x) (Ici 0) :=
      antitoneOn_of_dirichletLogisticParabolicSol_le_init D k ha hβ hWsol hWsol_nn hWsol_le_w₀
    let sStar : W → ℝ := fun x ↦ ⨅ t : Ici (0 : ℝ), Wsol x t
    have hsStar_lim : ∀ x : W, Tendsto (Wsol x) atTop (𝓝 (sStar x)) := fun x ↦
      TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici (hWsol_anti x)
        ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hWsol_nn x t (mem_Ici.mp ht)⟩
    obtain ⟨hsStar_sol, hsStar_nn⟩ :=
      isDirichletLogisticSol_of_tendsto D k hWsol hWsol_nn hsStar_lim
    have hsStar_zero : ∀ x : W, sStar x = 0 := by
      by_contra hnot; push Not at hnot; obtain ⟨xw, hxw⟩ := hnot
      have hsStar_pos : ∀ x ∈ D.interior, 0 < sStar x := by
        have hstat := dirichletLogisticParabolicSol_stationary D k hsStar_sol
        obtain ⟨Ms, _, hMs⟩ :=
          exists_bound_on_Icc zero_le_one (fun y ↦ (hstat.1.1 y).mono Icc_subset_Ici_self)
        have hstr := strong_max_principle_boundary_gt (singleBoundaryGraph D k)
          (fun _ ↦ .dirichlet) zero_lt_one
          (u := fun _ y _ ↦ sStar y) (h := fun _ _ y _ ↦ -(a - β * sStar y))
          ⟨a + β * Ms, fun _ _ y _ τ hτ ↦ by
            have hle := hMs y τ (Ioc_subset_Icc_self hτ)
            have h1 : |-(a - β * sStar y)| ≤ a + β * |sStar y| := by
              rw [abs_neg]; exact (abs_sub _ _).trans
                (by rw [abs_of_pos ha, abs_mul, abs_of_pos hβ])
            exact h1.trans (by nlinarith)⟩
          (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
          (fun _ ↦ isTimeC1On_of_isTimeC1Ici hstat.1)
          (fun i ↦ by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            refine ⟨fun _ _ ↦ 0, fun y hy _ _ ↦ ⟨hasDerivWithinAt_const _ _ _, ?_⟩⟩
            rw [Fin.sum_univ_one]
            change 0 - D.diff k * interiorLaplacian D k sStar y + -(a - β * sStar y) * sStar y ≥ 0
            have heq := hsStar_sol.2 y hy; rw [interiorLaplacian_def]; linarith)
          (fun _ y ↦ hsStar_nn y)
          (fun i z hz _ _ ↦ by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            rw [boundaryOp_dirichlet (singleBoundaryGraph D k)
              (rfl : (fun _ : Fin 1 ↦ BoundaryKind.dirichlet) 0 = .dirichlet)]
            exact (hsStar_sol.1 z hz).ge)
          0 ⟨xw, hxw⟩
        exact fun x hx ↦ (hstr x 1 ⟨zero_lt_one, le_rfl⟩).1 rfl hx
      have hgreen := WeightedGraph.sum_mul_measureLaplacian_eq_symm (D.isWeight k).symm
        (fun x ↦ (D.meas_pos k x).ne') D.interior hsStar_sol.1 heig.2.1
      have hsum0 : ∑ x ∈ D.interior, D.meas k x * φ x * (β * sStar x ^ 2) = 0 := by
        have hterm : ∀ x ∈ D.interior, D.meas k x * φ x * (β * sStar x ^ 2) =
            (D.diff k * (D.meas k x * sStar x *
              WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ x)) -
            (D.diff k * (D.meas k x * φ x *
              WeightedGraph.measureLaplacian (D.weight k) (D.meas k) sStar x)) := by
          intro x hx
          have h1 := hsStar_sol.2 x hx
          have h2 := heig.2.2 x hx
          have h1' : D.diff k * (D.meas k x * φ x *
              WeightedGraph.measureLaplacian (D.weight k) (D.meas k) sStar x) =
              D.meas k x * φ x * (sStar x * (a - β * sStar x)) := by
            calc D.diff k * (D.meas k x * φ x *
                  WeightedGraph.measureLaplacian (D.weight k) (D.meas k) sStar x)
              _ = D.meas k x * φ x * (D.diff k *
                    WeightedGraph.measureLaplacian (D.weight k) (D.meas k) sStar x) := by ring
              _ = D.meas k x * φ x * (sStar x * (a - β * sStar x)) := by rw [h1]
          have h2' : D.diff k * (D.meas k x * sStar x *
              WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ x) =
              D.meas k x * φ x * (sStar x * a) := by
            calc D.diff k * (D.meas k x * sStar x *
                  WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ x)
              _ = D.meas k x * sStar x *
                    (WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ x * D.diff k) := by
                  ring
              _ = D.meas k x * φ x * (sStar x * (lam₀ * D.diff k)) := by rw [h2]; ring
              _ = D.meas k x * φ x * (sStar x * a) := by rw [← haeq]
          rw [h1', h2']; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hgreen.symm, sub_self]
      have hsum_pos : 0 < ∑ x ∈ D.interior, D.meas k x * φ x * (β * sStar x ^ 2) :=
        Finset.sum_pos'
          (fun x hx ↦ mul_nonneg (mul_nonneg (D.meas_pos k x).le (hφ_pos x hx).le)
            (mul_nonneg hβ.le (sq_nonneg _)))
          ⟨x_any, hx_any, mul_pos (mul_pos (D.meas_pos k x_any) (hφ_pos x_any hx_any))
            (mul_pos hβ (sq_pos_of_pos (hsStar_pos x_any hx_any)))⟩
      linarith
    have hU_le_W : ∀ x : W, ∀ t ≥ 0, U x t ≤ Wsol x t :=
      dirichletLogisticParabolicSol_le_of_le D k ha hβ hC_ge hU hWsol hU_nn hWsol_nn
    intro x
    have hW_lim0 : Tendsto (Wsol x) atTop (𝓝 0) := by simpa [hsStar_zero x] using hsStar_lim x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_lim0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hU_nn x t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hU_le_W x t ht

private lemma exists_dirichlet_subsol_scale (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ} (hφ_pos : ∀ x ∈ D.interior, 0 < φ x)
    {a β : ℝ} (hagt : lam₀ * D.diff k < a) (hβ : 0 < β) :
    ∃ δ > 0, ∀ x ∈ D.interior, δ * φ x ≤ (a - lam₀ * D.diff k) / β := by
  let φmax : ℝ := D.interior.sup' D.interior_nonempty φ
  have hφmax_pos : 0 < φmax := lt_of_lt_of_le (hφ_pos _ D.interior_nonempty.choose_spec)
    (Finset.le_sup' φ D.interior_nonempty.choose_spec)
  let δ : ℝ := (a - lam₀ * D.diff k) / (2 * β * φmax)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hagt) (by positivity)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  calc δ * φ x
    _ ≤ δ * φmax := mul_le_mul_of_nonneg_left (Finset.le_sup' φ hx) hδ_pos.le
    _ = ((a - lam₀ * D.diff k) / β) / 2 := by
        dsimp only [δ]; field_simp [hβ.ne', hφmax_pos.ne']
    _ ≤ (a - lam₀ * D.diff k) / β := half_le_self (div_nonneg (sub_nonneg.mpr hagt.le) hβ.le)

private lemma tendsto_dirichletLogistic_of_subsol_eigen (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (hφ_pos : ∀ x ∈ D.interior, 0 < φ x)
    {a β δ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ)
    (hδ_le : ∀ x ∈ D.interior, δ * φ x ≤ (a - lam₀ * D.diff k) / β) :
    ∃ (U_low : W → ℝ → ℝ) (s : W → ℝ),
      IsDirichletLogisticParabolicSol D k a β (fun x ↦ δ * φ x) U_low ∧
      (∀ x : W, ∀ t ≥ 0, 0 ≤ U_low x t) ∧
      (∀ x : W, Tendsto (U_low x) atTop (𝓝 (s x))) ∧
      WeightedGraph.IsDirichletLogisticSol (D.weight k) (D.meas k) D.interior (D.diff k) a β s ∧
      (∀ x ∈ D.interior, 0 < s x) := by
  classical
  let u_low₀ : W → ℝ := fun x ↦ δ * φ x
  have hu_nn : ∀ x : W, 0 ≤ u_low₀ x := fun x ↦ by
    by_cases hx : x ∈ D.interior
    · exact mul_nonneg hδ.le (hφ_pos x hx).le
    · simp [u_low₀, heig.2.1 x hx]
  have hu_bc : ∀ x ∉ D.interior, u_low₀ x = 0 := fun x hx ↦ by simp [u_low₀, heig.2.1 x hx]
  obtain ⟨U_low, hU_low, hU_low_nn, hU_low_le_M, _⟩ :=
    existsUnique_dirichletLogisticParabolicSol D k ha hβ hu_nn hu_bc
  have hlow_ge_init : ∀ x : W, ∀ t ≥ 0, u_low₀ x ≤ U_low x t := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_low.2.2.2 x]
    · let u' : W → ℝ → ℝ := fun y τ ↦
        D.diff k * interiorLaplacian D k (fun z ↦ U_low z τ) y + U_low y τ * (a - β * U_low y τ)
      exact dirichletLogistic_comparison D k ha hβ hpos
        (fun y _ _ ↦ hu_nn y) (fun y τ hτ ↦ hU_low_nn y τ hτ.1)
        (isTimeC1Ici_const (D.interior : Set W) u_low₀) hU_low.1
        ⟨fun _ _ ↦ 0, fun y hy _ _ ↦ ⟨hasDerivAt_const _ _, by
          have hscale := dirichlet_eigen_laplacian_scale D k heig δ hy
          have hbound : δ * φ y * β ≤ a - lam₀ * D.diff k := (le_div_iff₀ hβ).mp (hδ_le y hy)
          have hdiff : lam₀ * D.diff k ≤ a - β * u_low₀ y := by dsimp only [u_low₀]; linarith
          have hpar : 0 - D.diff k * interiorLaplacian D k u_low₀ y =
              (lam₀ * D.diff k) * u_low₀ y := hscale
          rw [hpar]; nlinarith [hu_nn y]⟩⟩
        ⟨u', fun y hy τ hτ ↦ ⟨hU_low.2.1 y hy τ hτ.1, by dsimp only [u']; linarith⟩⟩
        (fun z hz τ hτ ↦ by rw [hu_bc z hz, hU_low.2.2.1 z hz τ hτ.1])
        (fun y ↦ by rw [hU_low.2.2.2 y]) x t ⟨hpos.le, le_rfl⟩
  have hlow_mono : ∀ x : W, MonotoneOn (U_low x) (Ici 0) :=
    monotoneOn_of_dirichletLogisticParabolicSol_ge_init D k ha hβ hU_low hU_low_nn hlow_ge_init
  let M_low : ℝ := max (a / β)
    (Finset.univ.sup' ⟨D.interior_nonempty.choose, Finset.mem_univ _⟩ u_low₀)
  let s : W → ℝ := fun x ↦ ⨆ t : Ici (0 : ℝ), U_low x t
  have hs_lim : ∀ x : W, Tendsto (U_low x) atTop (𝓝 (s x)) := fun x ↦
    TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici (hlow_mono x)
      ⟨M_low, by rintro _ ⟨t, ht, rfl⟩; exact hU_low_le_M x t (mem_Ici.mp ht)⟩
  obtain ⟨hs_sol, _⟩ := isDirichletLogisticSol_of_tendsto D k hU_low hU_low_nn hs_lim
  have hs_pos : ∀ x ∈ D.interior, 0 < s x := fun x hx ↦ by
    have h0_le : δ * φ x ≤ s x := by
      change u_low₀ x ≤ s x
      rw [← hU_low.2.2.2 x]
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (hs_lim x) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hlow_mono x (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    exact lt_of_lt_of_le (mul_pos hδ (hφ_pos x hx)) h0_le
  exact ⟨U_low, s, hU_low, hU_low_nn, hs_lim, hs_sol, hs_pos⟩

/-- Existence and uniqueness of a strictly positive steady-state solution to the single-species
Dirichlet logistic problem `\eqref{20220904-1}` when `a > λ₀ d_k` (`[HL]` Theorem 5.5). -/
theorem existsUnique_pos_dirichletLogisticSol_of_gt (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (hφ_pos : ∀ x ∈ D.interior, 0 < φ x)
    {a β : ℝ} (hagt : lam₀ * D.diff k < a) (hβ : 0 < β) :
    ∃ s : W → ℝ,
      WeightedGraph.IsDirichletLogisticSol (D.weight k) (D.meas k) D.interior (D.diff k) a β s ∧
      (∀ x ∈ D.interior, 0 < s x) ∧
      ∀ s₁ : W → ℝ,
        WeightedGraph.IsDirichletLogisticSol (D.weight k) (D.meas k) D.interior (D.diff k) a β s₁ →
        (∀ x ∈ D.interior, 0 < s₁ x) → s₁ = s := by
  have ha : 0 < a :=
    lt_trans (mul_pos (dirichletEigenvalue_pos D k heig hφ_pos) (D.diff_pos k)) hagt
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_dirichlet_subsol_scale D k hφ_pos hagt hβ
  obtain ⟨_, s, _, _, _, hs_sol, hs_pos⟩ :=
    tendsto_dirichletLogistic_of_subsol_eigen D k heig hφ_pos ha hβ hδ_pos hδ_le
  exact ⟨s, hs_sol, hs_pos, fun s₁ hs₁ hs₁_pos ↦
    WeightedGraph.eq_of_isDirichletLogisticSol (D.isWeight k) (D.meas_pos k) (D.diff_pos k)
      hβ hs₁ hs_sol hs₁_pos hs_pos⟩

/-- Global asymptotic convergence `U(x, t) → s(x)` as `t → ∞` to the unique positive Dirichlet
logistic steady state `s` for nontrivial nonnegative initial data when `a > λ₀ d_k` (`[HL]`
Theorem 5.5, supercritical regime). -/
theorem tendsto_dirichletLogistic_pos_of_gt (D : BoundaryGraphData W m) (k : Fin m)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (hφ_pos : ∀ x ∈ D.interior, 0 < φ x)
    {a β : ℝ} (hagt : lam₀ * D.diff k < a) (hβ : 0 < β)
    {s : W → ℝ}
    (hs : WeightedGraph.IsDirichletLogisticSol (D.weight k) (D.meas k) D.interior (D.diff k) a β s)
    (hs_pos : ∀ x ∈ D.interior, 0 < s x)
    {u₀ : W → ℝ} (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0)
    (hu₀_nt : ∃ x ∈ D.interior, u₀ x ≠ 0)
    {U : W → ℝ → ℝ} (hU : IsDirichletLogisticParabolicSol D k a β u₀ U)
    (hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t) :
    ∀ x : W, Tendsto (U x) atTop (𝓝 (s x)) := by
  classical
  obtain ⟨x_any, hx_any⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  have hlam₀_pos : 0 < lam₀ := dirichletEigenvalue_pos D k heig hφ_pos
  have ha : 0 < a := lt_trans (mul_pos hlam₀_pos (D.diff_pos k)) hagt
  have : ∀ x ∉ D.interior, U x 0 = 0 := fun x hx ↦ (hU.2.2.2 x).trans (hu₀_bc x hx)
  obtain ⟨M₁_bnd, _, hM₁_bnd⟩ :=
    exists_bound_on_Icc zero_le_one (fun y ↦ (hU.1.1 y).mono Icc_subset_Ici_self)
  let uU' : W → ℝ → ℝ := fun y τ ↦
    D.diff k * interiorLaplacian D k (fun z ↦ U z τ) y + U y τ * (a - β * U y τ)
  have hpos1 : ∀ x ∈ D.interior, 0 < U x 1 := by
    obtain ⟨xnt, _, hxnt⟩ := hu₀_nt
    have hstr := strong_max_principle_boundary_gt (singleBoundaryGraph D k)
      (fun _ ↦ .dirichlet) zero_lt_one
      (u := fun _ y τ ↦ U y τ) (h := fun _ _ y τ ↦ -(a - β * U y τ))
      ⟨a + β * M₁_bnd, fun _ _ y _ τ hτ ↦ by
        have hle := hM₁_bnd y τ (Ioc_subset_Icc_self hτ)
        have h1 : |-(a - β * U y τ)| ≤ a + β * |U y τ| := by
          rw [abs_neg]; exact (abs_sub _ _).trans (by rw [abs_of_pos ha, abs_mul, abs_of_pos hβ])
        exact h1.trans (by nlinarith)⟩
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (fun _ ↦ isTimeC1On_of_isTimeC1Ici hU.1)
      (fun i ↦ by
        have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        refine ⟨uU', fun y hy τ hτ ↦ ⟨(hU.2.1 y hy τ hτ.1).hasDerivWithinAt, ?_⟩⟩
        rw [Fin.sum_univ_one]
        change uU' y τ - D.diff k * interiorLaplacian D k (fun z ↦ U z τ) y +
          -(a - β * U y τ) * U y τ ≥ 0
        dsimp only [uU']; linarith)
      (fun _ y ↦ by rw [hU.2.2.2 y]; exact hu₀_nn y)
      (fun i z hz τ hτ ↦ by
        have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        rw [boundaryOp_dirichlet (singleBoundaryGraph D k)
          (rfl : (fun _ : Fin 1 ↦ BoundaryKind.dirichlet) 0 = .dirichlet)]
        exact (hU.2.2.1 z hz τ hτ.1).ge)
      0 ⟨xnt, by rw [hU.2.2.2 xnt]; exact hxnt⟩
    exact fun x hx ↦ (hstr x 1 ⟨zero_lt_one, le_rfl⟩).1 rfl hx
  let m₁ : ℝ := D.interior.inf' D.interior_nonempty (fun x ↦ U x 1)
  let M₁ : ℝ := D.interior.sup' D.interior_nonempty (fun x ↦ U x 1)
  have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff D.interior_nonempty).mpr hpos1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (hpos1 x_any hx_any)
    (Finset.le_sup' (fun x ↦ U x 1) hx_any)
  let φmax : ℝ := D.interior.sup' D.interior_nonempty φ
  have hφmax_pos : 0 < φmax := lt_of_lt_of_le (hφ_pos x_any hx_any) (Finset.le_sup' φ hx_any)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := exists_dirichlet_subsol_scale D k hφ_pos hagt hβ
  let δ : ℝ := min δ₀ (m₁ / φmax)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hm₁_pos hφmax_pos)
  have hδ_sub : ∀ x ∈ D.interior, δ * φ x ≤ (a - lam₀ * D.diff k) / β := fun x hx ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (hφ_pos x hx).le).trans (hδ₀_le x hx)
  obtain ⟨U_low, s_low, hU_low, hU_low_nn, hs_low_lim, hs_low_sol, hs_low_pos⟩ :=
    tendsto_dirichletLogistic_of_subsol_eigen D k heig hφ_pos ha hβ hδ_pos hδ_sub
  have hs_low_eq : s_low = s :=
    WeightedGraph.eq_of_isDirichletLogisticSol (D.isWeight k) (D.meas_pos k) (D.diff_pos k)
      hβ hs_low_sol hs hs_low_pos hs_pos
  have hlow_le_U1 : ∀ x : W, δ * φ x ≤ U x 1 := fun x ↦ by
    by_cases hx : x ∈ D.interior
    · calc δ * φ x
        _ ≤ (m₁ / φmax) * φ x := mul_le_mul_of_nonneg_right (min_le_right _ _) (hφ_pos x hx).le
        _ ≤ (m₁ / φmax) * φmax :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' φ hx) (div_nonneg hm₁_pos.le hφmax_pos.le)
        _ = m₁ := div_mul_cancel₀ m₁ hφmax_pos.ne'
        _ ≤ U x 1 := Finset.inf'_le (fun y ↦ U y 1) hx
    · rw [heig.2.1 x hx, mul_zero, hU.2.2.1 x hx 1 zero_le_one]
  let C : ℝ := max (a / β) M₁
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos ha hβ) (le_max_left _ _)
  let u_high₀ : W → ℝ := fun x ↦ if x ∈ D.interior then C else 0
  have hu_high_nn : ∀ x : W, 0 ≤ u_high₀ x := fun x ↦ by
    dsimp only [u_high₀]; split_ifs <;> linarith
  have hu_high_bc : ∀ x ∉ D.interior, u_high₀ x = 0 := fun x hx ↦ by simp [u_high₀, hx]
  obtain ⟨U_high, hU_high, hU_high_nn, _, _⟩ :=
    existsUnique_dirichletLogisticParabolicSol D k ha hβ hu_high_nn hu_high_bc
  have hU_high_le_init : ∀ x : W, ∀ t ≥ 0, U_high x t ≤ u_high₀ x := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_high.2.2.2 x]
    · let uh' : W → ℝ → ℝ := fun y τ ↦
        D.diff k * interiorLaplacian D k (fun z ↦ U_high z τ) y + U_high y τ * (a - β * U_high y τ)
      exact dirichletLogistic_comparison D k ha hβ hpos
        (fun y τ hτ ↦ hU_high_nn y τ hτ.1) (fun y _ _ ↦ hu_high_nn y) hU_high.1
        (isTimeC1Ici_const (D.interior : Set W) u_high₀)
        ⟨uh', fun y hy τ hτ ↦ ⟨hU_high.2.1 y hy τ hτ.1, by dsimp only [uh']; linarith⟩⟩
        ⟨fun _ _ ↦ 0, fun y hy _ _ ↦ ⟨hasDerivAt_const _ _, by
          have hyC : u_high₀ y = C := by simp [u_high₀, hy]
          have hlap_nonpos : interiorLaplacian D k u_high₀ y ≤ 0 := by
            rw [interiorLaplacian_apply]
            refine Finset.sum_nonpos fun z _ ↦ ?_
            have hz_le : u_high₀ z ≤ u_high₀ y := by
              rw [hyC]; dsimp only [u_high₀]; split_ifs <;> linarith
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz_le)
              (div_nonneg ((D.isWeight k).nonneg z y) (D.meas_pos k y).le)
          have hdiff_nn : 0 ≤ 0 - D.diff k * interiorLaplacian D k u_high₀ y := by
            have := mul_nonpos_of_nonneg_of_nonpos (D.diff_pos k).le hlap_nonpos; linarith
          have hab : a - β * C ≤ 0 := by
            have := (div_le_iff₀ hβ).mp (le_max_left (a / β) M₁); linarith
          have hrhs_np : u_high₀ y * (a - β * u_high₀ y) ≤ 0 := by
            rw [hyC]; exact mul_nonpos_of_nonneg_of_nonpos hC_pos.le hab
          exact hrhs_np.trans hdiff_nn⟩⟩
        (fun z hz τ hτ ↦ by rw [hU_high.2.2.1 z hz τ hτ.1, hu_high_bc z hz])
        (fun y ↦ by rw [hU_high.2.2.2 y]) x t ⟨hpos.le, le_rfl⟩
  have hhigh_anti : ∀ x : W, AntitoneOn (U_high x) (Ici 0) :=
    antitoneOn_of_dirichletLogisticParabolicSol_le_init D k ha hβ hU_high hU_high_nn hU_high_le_init
  let s_high : W → ℝ := fun x ↦ ⨅ t : Ici (0 : ℝ), U_high x t
  have hs_high_lim : ∀ x : W, Tendsto (U_high x) atTop (𝓝 (s_high x)) := fun x ↦
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici (hhigh_anti x)
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hU_high_nn x t (mem_Ici.mp ht)⟩
  obtain ⟨hs_high_sol, _⟩ := isDirichletLogisticSol_of_tendsto D k hU_high hU_high_nn hs_high_lim
  have hlow_le_high₀ : ∀ x : W, δ * φ x ≤ u_high₀ x := fun x ↦ by
    by_cases hx : x ∈ D.interior
    · have hnum : a - lam₀ * D.diff k ≤ a := by linarith [mul_pos hlam₀_pos (D.diff_pos k)]
      exact (hδ_sub x hx).trans
        ((div_le_div_of_nonneg_right hnum hβ.le).trans (by simp [u_high₀, hx, C]))
    · rw [heig.2.1 x hx, mul_zero, hu_high_bc x hx]
  have hs_high_pos : ∀ x ∈ D.interior, 0 < s_high x := fun x hx ↦ by
    have hle : s_low x ≤ s_high x := by
      refine le_of_tendsto_of_tendsto (hs_low_lim x) (hs_high_lim x) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact dirichletLogisticParabolicSol_le_of_le D k ha hβ hlow_le_high₀ hU_low hU_high
        hU_low_nn hU_high_nn x t ht
    rw [hs_low_eq] at hle; exact lt_of_lt_of_le (hs_pos x hx) hle
  have hs_high_eq : s_high = s :=
    WeightedGraph.eq_of_isDirichletLogisticSol (D.isWeight k) (D.meas_pos k) (D.diff_pos k)
      hβ hs_high_sol hs hs_high_pos hs_pos
  have hU1_le_high₀ : ∀ x : W, U x 1 ≤ u_high₀ x := fun x ↦ by
    by_cases hx : x ∈ D.interior
    · simp only [u_high₀, hx, ↓reduceIte, C]
      exact (Finset.le_sup' (fun y ↦ U y 1) hx).trans (le_max_right _ _)
    · rw [hU.2.2.1 x hx 1 zero_le_one, hu_high_bc x hx]
  have hshift := dirichletLogisticParabolicSol_shift D k zero_le_one hU
  have hshift_nn : ∀ x : W, ∀ τ ≥ 0, 0 ≤ U x (1 + τ) := fun x τ hτ ↦ hU_nn x (1 + τ) (by linarith)
  intro x
  rw [← tendsto_shift_atTop_iff (1 : ℝ)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [hs_low_eq] using hs_low_lim x) (by simpa [hs_high_eq] using hs_high_lim x) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact dirichletLogisticParabolicSol_le_of_le D k ha hβ hlow_le_U1 hU_low hshift
      hU_low_nn hshift_nn x τ hτ
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact dirichletLogisticParabolicSol_le_of_le D k ha hβ hU1_le_high₀ hshift hU_high
      hshift_nn hU_high_nn x τ hτ

end DirichletLogistic

end Papers.arxiv_2209_13327
