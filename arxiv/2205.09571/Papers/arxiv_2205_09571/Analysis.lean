module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyang Liu, Xiantao Xiao, Liwei Zhang,
   "Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization",
   arXiv:2205.09571, https://arxiv.org/abs/2205.09571. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09571.Problem
public import Papers.arxiv_2205_09571.Drift

import Mathlib.Tactic

/-!
# Model Properties, Step Comparison, and Dual Multiplier Stability for Delayed MALM

This module formalizes the model subdifferential properties, variational proximal step inequality,
recursive dual-norm drift inequality, and uniform dual-multiplier bound for the delayed Model-based
Augmented Lagrangian Method (MALM) from Liu, Xiao, and Zhang, *Augmented Lagrangian Methods for
Time-varying Constrained Online Convex Optimization* (`arXiv:2205.09571`), in Lean with standard
axioms:

1. **Trajectory admissibility**: `malmPrimal_mem_of_traj` and `malmDual_nonneg_of_traj`.
2. **Model subdifferential and lower bounds**: `hilbertSubdiff_model_subset`,
   `hilbertSubdiff_model_constraint_subset`, `model_subgrad_norm_le`,
   `model_constraint_subgrad_norm_le`, `model_obj_lower_bound`, `model_constraint_lower_bound`,
   and `abs_model_constraint_sub_le`.
3. **Variational proximal step and comparison inequality**: `augLagProxStep_variational_le` and
   `malm_step_comparison_ineq`.
4. **Dual-norm recurrence and uniform multiplier bound**: `dual_sq_diff_recurrence`,
   `kappa0`–`kappa3`, `psiBound`, `eps0_le_model_bound`, `kappa0_pos`, `kappa1_pos`,
   `kappa2_nonneg`, `kappa3_pos`, and `dual_norm_le_psi`.

## Source correspondence

Corresponds to Section 3.2 (`eq:subgradient`, `eq:a1`, `eq:a2`) and Section 3.3 (`lem:recur`,
`eq:b1`–`eq:b4`, `eq:psi`, `eq:kappa`, `lem:multiplier`, `eq:b5`–`eq:b7`) of `arXiv:2205.09571`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2205_09571

/-! ### Trajectory admissibility helpers -/

section TrajectoryAdmissibility

/-- Every primal iterate `x k` along a delayed MALM trajectory `IsMalmDelayTraj` remains in `C`
for `k ≤ τ + T` whenever `x₀ ∈ C`. -/
theorem malmPrimal_mem_of_traj {E : Type*} [NormedAddCommGroup E] {p : ℕ} {C : Set E}
    {F : ℕ → E → E → ℝ} {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α : ℝ} {τ T : ℕ}
    {x₀ : E} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C) :
    ∀ k ≤ τ + T, x k ∈ C := by
  rw [isMalmDelayTraj_def] at htraj
  intro k hk
  rcases le_or_gt k τ with hkτ | hkτ
  · rw [(htraj.1 k hkτ).1]
    exact hx₀
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    exact (htraj.2 t (by omega) (by omega)).1

/-- Every dual iterate `lam k` along a delayed MALM trajectory `IsMalmDelayTraj` is coordinatewise
nonnegative for `k ≤ τ + T`. -/
theorem malmDual_nonneg_of_traj {E : Type*} [NormedAddCommGroup E] {p : ℕ} {C : Set E}
    {F : ℕ → E → E → ℝ} {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α : ℝ} {τ T : ℕ}
    {x₀ : E} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) :
    ∀ k ≤ τ + T, ∀ i : Fin p, 0 ≤ lam k i := by
  rw [isMalmDelayTraj_def] at htraj
  intro k hk i
  rcases le_or_gt k τ with hkτ | hkτ
  · rw [(htraj.1 k hkτ).2, PiLp.zero_apply]
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [(htraj.2 t (by omega) (by omega)).2.2]
    exact posPartVec_nonneg _ i

end TrajectoryAdmissibility

/-! ### Section 3.2: Model subdifferential inclusions and lower bounds -/

section ModelProperties

/-- Under `IsGlobalLowerModel`, any Hilbert subgradient of the model `F t x` at `x ∈ C` is also a
Hilbert subgradient of `f t` at `x`. -/
theorem hilbertSubdiff_model_subset {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {νg : ℝ}
    (hModel : IsGlobalLowerModel C f g F G T νg) {t : ℕ} (ht : t < T) {x : E} (hx : x ∈ C) :
    Optimization.hilbertSubdiff (F t x) x ⊆ Optimization.hilbertSubdiff (f t) x := by
  rw [isGlobalLowerModel_def] at hModel
  have hm := hModel.2 t ht x hx
  intro u hu
  rw [Optimization.mem_hilbertSubdiff_iff] at hu ⊢
  intro y
  calc
    f t x + ⟪u, y - x⟫_ℝ = F t x x + ⟪u, y - x⟫_ℝ := by rw [hm.2.2.1]
    _ ≤ F t x y := hu y
    _ ≤ f t y := hm.2.1 y

/-- Under `IsGlobalLowerModel`, any Hilbert subgradient of `y ↦ G t x y i` at `x ∈ C` is also a
Hilbert subgradient of `y ↦ g t y i` at `x`. -/
theorem hilbertSubdiff_model_constraint_subset {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {νg : ℝ}
    (hModel : IsGlobalLowerModel C f g F G T νg) {t : ℕ} (ht : t < T) {x : E} (hx : x ∈ C)
    (i : Fin p) :
    Optimization.hilbertSubdiff (fun y ↦ G t x y i) x ⊆
      Optimization.hilbertSubdiff (fun y ↦ g t y i) x := by
  rw [isGlobalLowerModel_def] at hModel
  have hmi := (hModel.2 t ht x hx).2.2.2.1 i
  intro v hv
  rw [Optimization.mem_hilbertSubdiff_iff] at hv ⊢
  intro y
  calc
    g t x i + ⟪v, y - x⟫_ℝ = G t x x i + ⟪v, y - x⟫_ℝ := by rw [hmi.2.2]
    _ ≤ G t x y i := hv y
    _ ≤ g t y i := hmi.2.1 y

/-- Subgradient norm bound for the objective model `F t x` at `x ∈ C`. -/
theorem model_subgrad_norm_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)}
    {F : ℕ → E → E → ℝ} {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {κf κg νg : ℝ}
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    {t : ℕ} (ht : t < T) {x : E} (hx : x ∈ C) :
    ∀ u ∈ Optimization.hilbertSubdiff (F t x) x, ‖u‖ ≤ κf := by
  rw [hasBoundedSubgrad_def] at hSub
  intro u hu
  exact (hSub.2.2 t ht).2.2 x hx |>.1 u (hilbertSubdiff_model_subset hModel ht hx hu)

/-- Subgradient norm bound for each constraint model `y ↦ G t x y i` at `x ∈ C`. -/
theorem model_constraint_subgrad_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {κf κg νg : ℝ}
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    {t : ℕ} (ht : t < T) {x : E} (hx : x ∈ C) (i : Fin p) :
    ∀ v ∈ Optimization.hilbertSubdiff (fun y ↦ G t x y i) x, ‖v‖ ≤ κg := by
  rw [hasBoundedSubgrad_def] at hSub
  intro v hv
  exact (hSub.2.2 t ht).2.2 x hx |>.2 i v
    (hilbertSubdiff_model_constraint_subset hModel ht hx i hv)

/-- Linear lower bound on the objective model: `f t x - κf * ‖y - x‖ ≤ F t x y` for `x ∈ C` and
all `y : E`. -/
theorem model_obj_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {κf κg νg : ℝ}
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    {t : ℕ} (ht : t < T) {x : E} (hx : x ∈ C) (y : E) :
    f t x - κf * ‖y - x‖ ≤ F t x y := by
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hm := hM.2 t ht x hx
  obtain ⟨u, hu⟩ := _root_.ConvexOn.exists_forall_add_inner_le isOpen_univ hm.1 (Set.mem_univ x)
  have hu_mem : u ∈ Optimization.hilbertSubdiff (F t x) x :=
    Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ by
      rw [real_inner_comm]
      exact hu z (Set.mem_univ z)
  have hu_norm : ‖u‖ ≤ κf := model_subgrad_norm_le hSub hModel ht hx u hu_mem
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hu_mem y
  have hcs : -⟪u, y - x⟫_ℝ ≤ κf * ‖y - x‖ := by
    calc
      -⟪u, y - x⟫_ℝ = ⟪u, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖u‖ * ‖x - y‖ := real_inner_le_norm u (x - y)
      _ = ‖u‖ * ‖y - x‖ := by rw [norm_sub_rev]
      _ ≤ κf * ‖y - x‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)
  linarith [hm.2.2.1]

/-- Linear lower bound on each constraint model: `g t x i - κg * ‖y - x‖ ≤ G t x y i` for `x ∈ C`
and all `y : E`. -/
theorem model_constraint_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {κf κg νg : ℝ}
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    {t : ℕ} (ht : t < T) {x : E} (hx : x ∈ C) (y : E) (i : Fin p) :
    g t x i - κg * ‖y - x‖ ≤ G t x y i := by
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hmi := (hM.2 t ht x hx).2.2.2.1 i
  obtain ⟨v, hv⟩ := _root_.ConvexOn.exists_forall_add_inner_le isOpen_univ hmi.1 (Set.mem_univ x)
  have hv_mem : v ∈ Optimization.hilbertSubdiff (fun z ↦ G t x z i) x :=
    Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ by
      rw [real_inner_comm]
      exact hv z (Set.mem_univ z)
  have hv_norm : ‖v‖ ≤ κg := model_constraint_subgrad_norm_le hSub hModel ht hx i v hv_mem
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hv_mem y
  have hcs : -⟪v, y - x⟫_ℝ ≤ κg * ‖y - x‖ := by
    calc
      -⟪v, y - x⟫_ℝ = ⟪v, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖v‖ * ‖x - y‖ := real_inner_le_norm v (x - y)
      _ = ‖v‖ * ‖y - x‖ := by rw [norm_sub_rev]
      _ ≤ κg * ‖y - x‖ := mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)
  linarith [hmi.2.2]

/-- Lipschitz-type displacement bound `|G t x x i - G t x y i| ≤ κg * ‖y - x‖` for `x, y ∈ C`. -/
theorem abs_model_constraint_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {κf κg νg : ℝ}
    (hSub : HasBoundedSubgrad C f g T κf κg) (hModel : IsGlobalLowerModel C f g F G T νg)
    {t : ℕ} (ht : t < T) {x y : E} (hx : x ∈ C) (hy : y ∈ C) (i : Fin p) :
    |G t x x i - G t x y i| ≤ κg * ‖y - x‖ := by
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hmi := (hM.2 t ht x hx).2.2.2.1 i
  have hlow := model_constraint_lower_bound hSub hModel ht hx y i
  have hS := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hg_conv := (hS.2.2 t ht).2.1 i
  obtain ⟨w, hw⟩ := _root_.ConvexOn.exists_forall_add_inner_le isOpen_univ hg_conv (Set.mem_univ y)
  have hw_mem : w ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) y :=
    Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ by
      rw [real_inner_comm]
      exact hw z (Set.mem_univ z)
  have hw_norm : ‖w‖ ≤ κg := (hS.2.2 t ht).2.2 y hy |>.2 i w hw_mem
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hw_mem x
  have hcs : -⟪w, x - y⟫_ℝ ≤ κg * ‖y - x‖ := by
    calc
      -⟪w, x - y⟫_ℝ = ⟪w, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖w‖ * ‖y - x‖ := real_inner_le_norm w (y - x)
      _ ≤ κg * ‖y - x‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)
  have hupp1 : G t x y i ≤ g t y i := hmi.2.1 y
  have heq : G t x x i = g t x i := hmi.2.2
  rw [abs_le]
  constructor <;> linarith

end ModelProperties

/-! ### Section 3.3: Variational proximal step and comparison inequality -/

section StepComparison

/-- Variational proximal step inequality for `augLagProxObj`: if `w ∈ C` minimizes
`augLagProxObj F G σ α xRef lam` over a convex set `C`, then for every `y ∈ C`,
`augLag F G σ w lam + (α / 2) * ‖w - xRef‖ ^ 2 ≤`
`augLag F G σ y lam + (α / 2) * (‖y - xRef‖ ^ 2 - ‖y - w‖ ^ 2)`. -/
theorem augLagProxStep_variational_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} {C : Set E} {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)} {σ α : ℝ}
    {xRef w y : E} {lam : EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hσ : 0 ≤ σ) (hα : 0 < α)
    (hF : ConvexOn ℝ Set.univ F) (hG : ∀ i, ConvexOn ℝ Set.univ (fun z ↦ G z i))
    (hw : w ∈ C) (hy : y ∈ C) (hmin : IsMinOn (augLagProxObj F G σ α xRef lam) C w) :
    augLag F G σ w lam + (α / 2) * ‖w - xRef‖ ^ 2 ≤
      augLag F G σ y lam + (α / 2) * (‖y - xRef‖ ^ 2 - ‖y - w‖ ^ 2) := by
  let φ : E → ℝ := fun z ↦ (2 / α) * augLag F G σ z lam
  have hFC : ConvexOn ℝ C F := hF.subset (subset_univ C) hC
  have hGC : ∀ i, ConvexOn ℝ C (fun z ↦ G z i) := fun i ↦ (hG i).subset (subset_univ C) hC
  have hφ : ConvexOn ℝ C φ :=
    (convexOn_augLag lam hσ hFC hGC).smul (by positivity)
  have hmin_φ : IsMinOn (fun z ↦ φ z + ‖z - xRef‖ ^ 2) C w := by
    intro z hz
    have hz_min : augLagProxObj F G σ α xRef lam w ≤ augLagProxObj F G σ α xRef lam z := hmin hz
    rw [augLagProxObj_apply, augLagProxObj_apply] at hz_min
    have hmul : (2 / α) * (augLag F G σ w lam + (α / 2) * ‖w - xRef‖ ^ 2) ≤
        (2 / α) * (augLag F G σ z lam + (α / 2) * ‖z - xRef‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hz_min (by positivity)
    calc
      φ w + ‖w - xRef‖ ^ 2
          = (2 / α) * (augLag F G σ w lam + (α / 2) * ‖w - xRef‖ ^ 2) := by
            simp only [φ]
            field_simp
      _ ≤ (2 / α) * (augLag F G σ z lam + (α / 2) * ‖z - xRef‖ ^ 2) := hmul
      _ = φ z + ‖z - xRef‖ ^ 2 := by
            simp only [φ]
            field_simp
  have hvi := (Optimization.isMinOn_add_norm_sq_iff hφ hw).mp hmin_φ y hy
  have hmul : (α / 2) * (φ w - φ y) ≤ (α / 2) * (‖y - xRef‖ ^ 2 - ‖y - w‖ ^ 2 - ‖w - xRef‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hvi (by positivity)
  have hleft : (α / 2) * (φ w - φ y) = augLag F G σ w lam - augLag F G σ y lam := by
    simp only [φ]
    field_simp
  rw [hleft] at hmul
  linarith

/-- One-step delayed MALM comparison inequality relative to an arbitrary comparator `y ∈ C`. -/
theorem malm_step_comparison_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α κf κg νg : ℝ} {τ T : ℕ}
    {x₀ : E} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hModel : IsGlobalLowerModel C f g F G T νg) (hσ : 0 < σ) (hα : 0 < α)
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C)
    {t : ℕ} (htτ : τ ≤ t) (htT : t < τ + T) {y : E} (hy : y ∈ C) :
    (1 / (2 * σ)) * (‖lam (t + 1)‖ ^ 2 - ‖lam t‖ ^ 2) + (α / 2) * ‖x (t + 1) - x (t - τ)‖ ^ 2 ≤
      f (t - τ) y - f (t - τ) (x (t - τ)) + ⟪lam t, g (t - τ) y⟫_ℝ +
        κf * ‖x (t + 1) - x (t - τ)‖ + (σ / 2) * νg ^ 2 +
        (α / 2) * (‖y - x (t - τ)‖ ^ 2 - ‖y - x (t + 1)‖ ^ 2) := by
  set t' : ℕ := t - τ
  have ht'T : t' < T := by omega
  have hx_t' : x t' ∈ C := malmPrimal_mem_of_traj htraj hx₀ t' (by omega)
  have hlam_t : ∀ i : Fin p, 0 ≤ lam t i := malmDual_nonneg_of_traj htraj t (by omega)
  have hstep := ((isMalmDelayTraj_def C F G σ α τ T x₀ x lam).mp htraj).2 t htτ htT
  have hx_succ : x (t + 1) ∈ C := hstep.1
  have hmin : IsMinOn (augLagProxObj (F t' (x t')) (G t' (x t')) σ α (x t') (lam t))
      C (x (t + 1)) := hstep.2.1
  have hlam_succ : lam (t + 1) = posPartVec (lam t + σ • G t' (x t') (x (t + 1))) := hstep.2.2
  have hm := ((isGlobalLowerModel_def C f g F G T νg).mp hModel).2 t' ht'T (x t') hx_t'
  have hvar := augLagProxStep_variational_le hC hσ.le hα hm.1 (fun i ↦ (hm.2.2.2.1 i).1)
    hx_succ hy hmin
  have hlow_obj : f t' (x t') - κf * ‖x (t + 1) - x t'‖ ≤ F t' (x t') (x (t + 1)) :=
    model_obj_lower_bound hSub hModel ht'T hx_t' (x (t + 1))
  have hlhs_lag :
      f t' (x t') - κf * ‖x (t + 1) - x t'‖ +
          (1 / (2 * σ)) * (‖lam (t + 1)‖ ^ 2 - ‖lam t‖ ^ 2) ≤
        augLag (F t' (x t')) (G t' (x t')) σ (x (t + 1)) (lam t) := by
    rw [augLag_apply, ← hlam_succ]
    linarith
  have hpos_sq : ‖posPartVec (lam t + σ • G t' (x t') y)‖ ^ 2 ≤
      ‖lam t + σ • G t' (x t') y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_posPartVec_le _)
  have hquad_exp :
      ‖lam t + σ • G t' (x t') y‖ ^ 2 - ‖lam t‖ ^ 2 =
        2 * σ * ⟪lam t, G t' (x t') y⟫_ℝ + σ ^ 2 * ‖G t' (x t') y‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hσ.le]
    ring
  have hinner_g : ⟪lam t, G t' (x t') y⟫_ℝ ≤ ⟪lam t, g t' y⟫_ℝ :=
    inner_posPartVec_mono hlam_t fun i ↦ (hm.2.2.2.1 i).2.1 y
  have hG_sq : ‖G t' (x t') y‖ ^ 2 ≤ νg ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((isGlobalLowerModel_def C f g F G T νg).mp hModel).1.le).mpr
      (hm.2.2.2.2 y hy)
  have hrhs_lag :
      augLag (F t' (x t')) (G t' (x t')) σ y (lam t) ≤
        f t' y + ⟪lam t, g t' y⟫_ℝ + (σ / 2) * νg ^ 2 := by
    rw [augLag_apply]
    have hpen :
        (1 / (2 * σ)) * (‖posPartVec (lam t + σ • G t' (x t') y)‖ ^ 2 - ‖lam t‖ ^ 2) ≤
          (1 / (2 * σ)) * (2 * σ * ⟪lam t, G t' (x t') y⟫_ℝ + σ ^ 2 * ‖G t' (x t') y‖ ^ 2) := by
      rw [← hquad_exp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hpen_eq :
        (1 / (2 * σ)) * (2 * σ * ⟪lam t, G t' (x t') y⟫_ℝ + σ ^ 2 * ‖G t' (x t') y‖ ^ 2) =
          ⟪lam t, G t' (x t') y⟫_ℝ + (σ / 2) * ‖G t' (x t') y‖ ^ 2 := by
      field_simp
    have hF_y : F t' (x t') y ≤ f t' y := hm.2.1 y
    have hsig_sq : (σ / 2) * ‖G t' (x t') y‖ ^ 2 ≤ (σ / 2) * νg ^ 2 :=
      mul_le_mul_of_nonneg_left hG_sq (by positivity)
    linarith
  linarith

end StepComparison

/-! ### Section 3.3: Lemma 1, constants, and Lemma 3 -/

section DualStability

/-- Recursive dual-norm squared difference inequality for delayed MALM. -/
theorem dual_sq_diff_recurrence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ} {xHat x₀ : E}
    {τ T : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hC : Convex ℝ C) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hSlater : HasSlaterPoint C g T ε₀ xHat) (hModel : IsGlobalLowerModel C f g F G T νg)
    (hσ : 0 < σ) (hα : 0 < α) (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam)
    (hx₀ : x₀ ∈ C) {t : ℕ} (htτ : τ ≤ t) (htT : t < τ + T) :
    (1 / (2 * σ)) * (‖lam (t + 1)‖ ^ 2 - ‖lam t‖ ^ 2) ≤
      2 * κf * D + (σ / 2) * νg ^ 2 +
        (α / 2) * (‖xHat - x (t - τ)‖ ^ 2 - ‖xHat - x (t + 1)‖ ^ 2) - ε₀ * ‖lam t‖ := by
  set t' : ℕ := t - τ
  have ht'T : t' < T := by omega
  have hSl := (hasSlaterPoint_def C g T ε₀ xHat).mp hSlater
  have hxHat : xHat ∈ C := hSl.2.1
  have hx_t' : x t' ∈ C := malmPrimal_mem_of_traj htraj hx₀ t' (by omega)
  have hx_succ : x (t + 1) ∈ C := malmPrimal_mem_of_traj htraj hx₀ (t + 1) (by omega)
  have hcomp := malm_step_comparison_ineq hC hSub hModel hσ hα htraj hx₀ htτ htT hxHat
  have hS := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hBd := (hasBoundedDiam_def C D).mp hD
  have hprox_nn : 0 ≤ (α / 2) * ‖x (t + 1) - x t'‖ ^ 2 := by positivity
  have hκf_diff : κf * ‖x (t + 1) - x t'‖ ≤ κf * D :=
    mul_le_mul_of_nonneg_left (hBd.2 (x (t + 1)) hx_succ (x t') hx_t') hS.1.le
  have hf_diff : f t' xHat - f t' (x t') ≤ κf * D := by
    obtain ⟨u, hu⟩ := _root_.ConvexOn.exists_forall_add_inner_le isOpen_univ
      (hS.2.2 t' ht'T).1 (Set.mem_univ xHat)
    have hu_mem : u ∈ Optimization.hilbertSubdiff (f t') xHat :=
      Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ by
        rw [real_inner_comm]
        exact hu z (Set.mem_univ z)
    have hu_norm : ‖u‖ ≤ κf := (hS.2.2 t' ht'T).2.2 xHat hxHat |>.1 u hu_mem
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hu_mem (x t')
    have hcs : -⟪u, x t' - xHat⟫_ℝ ≤ κf * D := by
      calc
        -⟪u, x t' - xHat⟫_ℝ = ⟪u, xHat - x t'⟫_ℝ := by rw [← inner_neg_right, neg_sub]
        _ ≤ ‖u‖ * ‖xHat - x t'‖ := real_inner_le_norm u (xHat - x t')
        _ ≤ κf * D := mul_le_mul hu_norm (hBd.2 xHat hxHat (x t') hx_t')
            (norm_nonneg _) hS.1.le
    linarith
  have hlam_nn : ∀ i : Fin p, 0 ≤ lam t i := malmDual_nonneg_of_traj htraj t (by omega)
  have hinner_slater : ⟪lam t, g t' xHat⟫_ℝ ≤ -ε₀ * ‖lam t‖ := by
    have hsum_le : ⟪lam t, g t' xHat⟫_ℝ ≤ -ε₀ * ∑ i : Fin p, lam t i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc
        ∑ i : Fin p, g t' xHat i * lam t i
            ≤ ∑ i : Fin p, (-ε₀) * lam t i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (hSl.2.2 t' ht'T i) (hlam_nn i)
        _ = -ε₀ * ∑ i : Fin p, lam t i := by rw [← Finset.mul_sum]
    have hnorm_le : ε₀ * ‖lam t‖ ≤ ε₀ * ∑ i : Fin p, lam t i :=
      mul_le_mul_of_nonneg_left (norm_le_sum_of_nonneg hlam_nn) hSl.1.le
    linarith
  linarith

/-- Constant `κ₀ = 4 * κf * D / ε₀`. -/
noncomputable def kappa0 (D κf ε₀ : ℝ) : ℝ :=
  4 * κf * D / ε₀

/-- Definitional unfolding of `kappa0`. -/
theorem kappa0_def (D κf ε₀ : ℝ) :
    kappa0 D κf ε₀ = 4 * κf * D / ε₀ :=
  rfl

/-- Constant `κ₁ = D ^ 2 / ε₀`. -/
noncomputable def kappa1 (D ε₀ : ℝ) : ℝ :=
  D ^ 2 / ε₀

/-- Definitional unfolding of `kappa1`. -/
theorem kappa1_def (D ε₀ : ℝ) :
    kappa1 D ε₀ = D ^ 2 / ε₀ :=
  rfl

/-- Constant `κ₂ = νg ^ 2 / ε₀ - νg`. -/
noncomputable def kappa2 (ε₀ νg : ℝ) : ℝ :=
  νg ^ 2 / ε₀ - νg

/-- Definitional unfolding of `kappa2`. -/
theorem kappa2_def (ε₀ νg : ℝ) :
    kappa2 ε₀ νg = νg ^ 2 / ε₀ - νg :=
  rfl

/-- Constant `κ₃ = 2 * νg + ε₀ / 2 + (8 * νg ^ 2 / ε₀) * log (32 * νg ^ 2 / ε₀ ^ 2)`. -/
noncomputable def kappa3 (ε₀ νg : ℝ) : ℝ :=
  2 * νg + ε₀ / 2 + 8 * νg ^ 2 / ε₀ * Real.log (32 * νg ^ 2 / ε₀ ^ 2)

/-- Definitional unfolding of `kappa3`. -/
theorem kappa3_def (ε₀ νg : ℝ) :
    kappa3 ε₀ νg = 2 * νg + ε₀ / 2 + 8 * νg ^ 2 / ε₀ * Real.log (32 * νg ^ 2 / ε₀ ^ 2) :=
  rfl

/-- Dual-multiplier upper bound function
`ψ(σ, α, s) = κ₀ + (τ + 1) * κ₁ * (α / s) + κ₂ * σ + κ₃ * σ * s`. -/
noncomputable def psiBound (D κf ε₀ νg σ α : ℝ) (τ s : ℕ) : ℝ :=
  kappa0 D κf ε₀ + ((τ : ℝ) + 1) * kappa1 D ε₀ * (α / (s : ℝ)) +
    kappa2 ε₀ νg * σ + kappa3 ε₀ νg * σ * (s : ℝ)

/-- Definitional unfolding of `psiBound`. -/
theorem psiBound_def (D κf ε₀ νg σ α : ℝ) (τ s : ℕ) :
    psiBound D κf ε₀ νg σ α τ s =
      kappa0 D κf ε₀ + ((τ : ℝ) + 1) * kappa1 D ε₀ * (α / (s : ℝ)) +
        kappa2 ε₀ νg * σ + kappa3 ε₀ νg * σ * (s : ℝ) :=
  rfl

/-- Under Slater's condition and the global lower model assumption with `0 < T` and `p ≠ 0`,
`√p * ε₀ ≤ νg` and `ε₀ ≤ νg`. -/
theorem eps0_le_model_bound {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ} [NeZero p]
    {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)}
    {F : ℕ → E → E → ℝ} {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ}
    {ε₀ νg : ℝ} {xHat : E} (hT : 0 < T) (hSlater : HasSlaterPoint C g T ε₀ xHat)
    (hModel : IsGlobalLowerModel C f g F G T νg) :
    √(p : ℝ) * ε₀ ≤ νg ∧ ε₀ ≤ νg := by
  have hSl := (hasSlaterPoint_def C g T ε₀ xHat).mp hSlater
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hm := hM.2 0 hT xHat hSl.2.1
  have hcoord : ∀ i : Fin p, ε₀ ^ 2 ≤ (G 0 xHat xHat i) ^ 2 := by
    intro i
    have hle : G 0 xHat xHat i ≤ -ε₀ :=
      ((hm.2.2.2.1 i).2.1 xHat).trans (hSl.2.2 0 hT i)
    rw [← sq_abs (G 0 xHat xHat i)]
    exact (sq_le_sq₀ hSl.1.le (abs_nonneg _)).mpr
      (by
        rw [abs_of_nonpos (by linarith [hSl.1])]
        linarith)
  have hsum_sq : (p : ℝ) * ε₀ ^ 2 ≤ νg ^ 2 := by
    calc
      (p : ℝ) * ε₀ ^ 2 = ∑ _i : Fin p, ε₀ ^ 2 := by simp
      _ ≤ ∑ i : Fin p, (G 0 xHat xHat i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ‖G 0 xHat xHat‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
      _ ≤ νg ^ 2 := (sq_le_sq₀ (norm_nonneg _) hM.1.le).mpr (hm.2.2.2.2 xHat hSl.2.1)
  have hsqrt_le : √(p : ℝ) * ε₀ ≤ νg := by
    rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hSl.1.le) hM.1.le, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg p)]
    exact hsum_sq
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_neZero p
  have hsqrt1 : 1 ≤ √(p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp1
  have heps_le : ε₀ ≤ √(p : ℝ) * ε₀ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt1 hSl.1.le
  exact ⟨hsqrt_le, heps_le.trans hsqrt_le⟩

/-- Positivity of `kappa0` for positive `D, κf, ε₀`. -/
theorem kappa0_pos {D κf ε₀ : ℝ} (hD : 0 < D) (hκf : 0 < κf) (hε₀ : 0 < ε₀) :
    0 < kappa0 D κf ε₀ := by
  rw [kappa0_def]
  positivity

/-- Positivity of `kappa1` for positive `D, ε₀`. -/
theorem kappa1_pos {D ε₀ : ℝ} (hD : 0 < D) (hε₀ : 0 < ε₀) :
    0 < kappa1 D ε₀ := by
  rw [kappa1_def]
  positivity

/-- Nonnegativity of `kappa2` when `0 < ε₀` and `ε₀ ≤ νg`. -/
theorem kappa2_nonneg {ε₀ νg : ℝ} (hε₀ : 0 < ε₀) (hεν : ε₀ ≤ νg) :
    0 ≤ kappa2 ε₀ νg := by
  rw [kappa2_def, sub_nonneg, le_div_iff₀ hε₀]
  have hνg : 0 ≤ νg := hε₀.le.trans hεν
  nlinarith

/-- Positivity of `kappa3` when `0 < ε₀`, `0 < νg`, and `ε₀ ≤ νg`. -/
theorem kappa3_pos {ε₀ νg : ℝ} (hε₀ : 0 < ε₀) (hνg : 0 < νg) (hεν : ε₀ ≤ νg) :
    0 < kappa3 ε₀ νg := by
  rw [kappa3_def]
  have hratio : 1 ≤ 32 * νg ^ 2 / ε₀ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε₀)]
    nlinarith
  have hlog : 0 ≤ Real.log (32 * νg ^ 2 / ε₀ ^ 2) := Real.log_nonneg hratio
  have hterm : 0 ≤ 8 * νg ^ 2 / ε₀ * Real.log (32 * νg ^ 2 / ε₀ ^ 2) := by positivity
  linarith

private lemma two_mul_sum_range_cast (s : ℕ) :
    2 * ∑ l ∈ Finset.range s, (l : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Uniform dual-multiplier norm bound: for every `t` in `[τ, τ + T]` and any positive integer
`s : ℕ`, `‖lam t‖ ≤ psiBound D κf ε₀ νg σ α τ s`. -/
theorem dual_norm_le_psi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} [NeZero p] {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α D κf κg ε₀ νg : ℝ} {xHat x₀ : E}
    {τ T s : ℕ} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hT : 0 < T) (hC : Convex ℝ C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hSlater : HasSlaterPoint C g T ε₀ xHat)
    (hModel : IsGlobalLowerModel C f g F G T νg) (hσ : 0 < σ) (hα : 0 < α)
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) (hx₀ : x₀ ∈ C) (hs : 0 < s) :
    ∀ t, τ ≤ t → t ≤ τ + T → ‖lam t‖ ≤ psiBound D κf ε₀ νg σ α τ s := by
  have hBd := (hasBoundedDiam_def C D).mp hD
  have hS := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hSl := (hasSlaterPoint_def C g T ε₀ xHat).mp hSlater
  have hM := (isGlobalLowerModel_def C f g F G T νg).mp hModel
  have hεν : ε₀ ≤ νg := (eps0_le_model_bound hT hSlater hModel).2
  let Z : ℕ → ℝ := fun k ↦ ‖lam (τ + k)‖
  let θ : ℝ :=
    kappa0 D κf ε₀ + ((τ : ℝ) + 1) * kappa1 D ε₀ * (α / (s : ℝ)) +
      kappa2 ε₀ νg * σ + (νg + ε₀ / 2) * σ * (s : ℝ)
  have hZ0 : Z 0 = 0 := by
    simp only [Z, Nat.add_zero]
    rw [(((isMalmDelayTraj_def C F G σ α τ T x₀ x lam).mp htraj).1 τ le_rfl).2, norm_zero]
  have hε₀_ne : ε₀ ≠ 0 := hSl.1.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hθ_pos : 0 < θ := by
    have hk0 : 0 < kappa0 D κf ε₀ := kappa0_pos hBd.1 hS.1 hSl.1
    have hk1 : 0 < kappa1 D ε₀ := kappa1_pos hBd.1 hSl.1
    have hk2 : 0 ≤ kappa2 ε₀ νg := kappa2_nonneg hSl.1 hεν
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have h1 : 0 ≤ ((τ : ℝ) + 1) * kappa1 D ε₀ * (α / (s : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) hk1.le) (div_nonneg hα.le hs_pos.le)
    have h2 : 0 ≤ kappa2 ε₀ νg * σ := mul_nonneg hk2 hσ.le
    have h3 : 0 < (νg + ε₀ / 2) * σ * (s : ℝ) :=
      mul_pos (mul_pos (add_pos hM.1 (half_pos hSl.1)) hσ) hs_pos
    dsimp only [θ]
    linarith
  have hδ_pos : 0 < σ * νg := mul_pos hσ hM.1
  have hζ_pos : 0 < σ * ε₀ / 2 := div_pos (mul_pos hσ hSl.1) two_pos
  have hζδ : σ * ε₀ / 2 ≤ σ * νg := by nlinarith
  have hstep : ∀ k < T, |Z (k + 1) - Z k| ≤ σ * νg := by
    intro k hkT
    simp only [Z]
    have htτ : τ ≤ τ + k := Nat.le_add_right τ k
    have htT : τ + k < τ + T := by omega
    have hst := ((isMalmDelayTraj_def C F G σ α τ T x₀ x lam).mp htraj).2 (τ + k) htτ htT
    have hx_prev : x (τ + k - τ) ∈ C :=
      malmPrimal_mem_of_traj htraj hx₀ (τ + k - τ) (by omega)
    have hm := hM.2 (τ + k - τ) (by omega) (x (τ + k - τ)) hx_prev
    have hlam_eq : lam (τ + k) = posPartVec (lam (τ + k)) :=
      (posPartVec_eq_self (malmDual_nonneg_of_traj htraj (τ + k) (by omega))).symm
    have h_add : τ + (k + 1) = τ + k + 1 := by omega
    calc
      |‖lam (τ + (k + 1))‖ - ‖lam (τ + k)‖|
          = |‖lam (τ + k + 1)‖ - ‖lam (τ + k)‖| := by rw [h_add]
      _ ≤ ‖lam (τ + k + 1) - lam (τ + k)‖ := abs_norm_sub_norm_le _ _
      _ = ‖posPartVec (lam (τ + k) + σ • G (τ + k - τ) (x (τ + k - τ)) (x (τ + k + 1))) -
            posPartVec (lam (τ + k))‖ := by
          rw [hst.2.2]
          nth_rw 2 [hlam_eq]
      _ ≤ ‖(lam (τ + k) + σ • G (τ + k - τ) (x (τ + k - τ)) (x (τ + k + 1))) -
            lam (τ + k)‖ := norm_posPartVec_sub_le _ _
      _ = ‖σ • G (τ + k - τ) (x (τ + k - τ)) (x (τ + k + 1))‖ := by rw [add_sub_cancel_left]
      _ = σ * ‖G (τ + k - τ) (x (τ + k - τ)) (x (τ + k + 1))‖ := by
          rw [norm_smul, Real.norm_of_nonneg hσ.le]
      _ ≤ σ * νg := mul_le_mul_of_nonneg_left (hm.2.2.2.2 (x (τ + k + 1)) hst.1) hσ.le
  have hdrift : ∀ k, k + s ≤ T → θ ≤ Z k → Z (k + s) - Z k ≤ -(s : ℝ) * (σ * ε₀ / 2) := by
    intro k hks hθk
    set t : ℕ := τ + k
    have hZ_lower : ∀ l ≤ s, ‖lam t‖ - (l : ℝ) * (σ * νg) ≤ ‖lam (t + l)‖ := by
      intro l hl
      induction l with
      | zero => simp
      | succ l ih =>
        have hstep_l : |‖lam (t + l + 1)‖ - ‖lam (t + l)‖| ≤ σ * νg := by
          have h := hstep (k + l) (by omega)
          simpa only [Z, show τ + (k + l + 1) = t + l + 1 by omega,
            show τ + (k + l) = t + l by omega] using h
        have h1 : ‖lam (t + l)‖ - σ * νg ≤ ‖lam (t + l + 1)‖ := by
          linarith [(abs_le.mp hstep_l).1]
        have hih := ih (by omega)
        rw [← Nat.add_assoc]
        push_cast
        linarith
    have hrecur_sum :
        (1 / (2 * σ)) * (‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2) ≤
          (2 * κf * D + (σ / 2) * νg ^ 2) * (s : ℝ) +
            (α / 2) * ∑ l ∈ Finset.range s,
              (‖xHat - x (t - τ + l)‖ ^ 2 - ‖xHat - x (t + l + 1)‖ ^ 2) -
            ε₀ * ∑ l ∈ Finset.range s, ‖lam (t + l)‖ := by
      have hterm : ∀ l ∈ Finset.range s,
          (1 / (2 * σ)) * (‖lam (t + l + 1)‖ ^ 2 - ‖lam (t + l)‖ ^ 2) ≤
            (2 * κf * D + (σ / 2) * νg ^ 2) +
              (α / 2) * (‖xHat - x (t - τ + l)‖ ^ 2 - ‖xHat - x (t + l + 1)‖ ^ 2) -
              ε₀ * ‖lam (t + l)‖ := by
        intro l hl
        have hls : l < s := Finset.mem_range.mp hl
        have hrec := dual_sq_diff_recurrence hC hD hSub hSlater hModel hσ hα htraj hx₀
          (t := t + l) (by omega) (by omega)
        have hidx : t + l - τ = t - τ + l := by omega
        rw [hidx] at hrec
        linarith
      have hsum_le := Finset.sum_le_sum hterm
      have hlhs_tel :
          ∑ l ∈ Finset.range s, (1 / (2 * σ)) * (‖lam (t + l + 1)‖ ^ 2 - ‖lam (t + l)‖ ^ 2) =
            (1 / (2 * σ)) * (‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2) := by
        have hidx : ∀ l, t + l + 1 = t + (l + 1) := fun l ↦ by omega
        simp_rw [hidx]
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun l ↦ ‖lam (t + l)‖ ^ 2) s, add_zero]
      rw [hlhs_tel, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_comm (s : ℝ), ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_le
      exact hsum_le
    have hdelay_le :
        ∑ l ∈ Finset.range s, (‖xHat - x (t - τ + l)‖ ^ 2 - ‖xHat - x (t + l + 1)‖ ^ 2) ≤
          ((τ : ℝ) + 1) * D ^ 2 := by
      refine delayed_diff_sum_le_on (w := fun m ↦ ‖xHat - x m‖ ^ 2) (W := D ^ 2)
        (Nat.le_add_right τ k) (fun _ _ _ ↦ sq_nonneg _) fun m _ hm2 ↦ ?_
      have hx_m : x m ∈ C := malmPrimal_mem_of_traj htraj hx₀ m (by omega)
      exact (sq_le_sq₀ (norm_nonneg _) hBd.1.le).mpr (hBd.2 xHat hSl.2.1 (x m) hx_m)
    have hlam_sum_ge :
        (s : ℝ) * ‖lam t‖ - (s : ℝ) * ((s : ℝ) - 1) / 2 * (σ * νg) ≤
          ∑ l ∈ Finset.range s, ‖lam (t + l)‖ := by
      have hterm_ge : ∀ l ∈ Finset.range s, ‖lam t‖ - (l : ℝ) * (σ * νg) ≤ ‖lam (t + l)‖ :=
        fun l hl ↦ hZ_lower l (Finset.mem_range.mp hl).le
      have hsum_ge := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul] at hsum_ge
      have hid := two_mul_sum_range_cast s
      have hdiv : ∑ l ∈ Finset.range s, (l : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by linarith
      rw [hdiv] at hsum_ge
      exact hsum_ge
    have h1 :
        (1 / (2 * σ)) * (‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2) ≤
          (2 * κf * D + (σ / 2) * νg ^ 2) * (s : ℝ) + (α / 2) * (((τ : ℝ) + 1) * D ^ 2) -
            ε₀ * ((s : ℝ) * ‖lam t‖ - (s : ℝ) * ((s : ℝ) - 1) / 2 * (σ * νg)) := by
      have ha_delay :
          (α / 2) * ∑ l ∈ Finset.range s,
              (‖xHat - x (t - τ + l)‖ ^ 2 - ‖xHat - x (t + l + 1)‖ ^ 2) ≤
            (α / 2) * (((τ : ℝ) + 1) * D ^ 2) :=
        mul_le_mul_of_nonneg_left hdelay_le (by positivity)
      have he_lam :
          ε₀ * ((s : ℝ) * ‖lam t‖ - (s : ℝ) * ((s : ℝ) - 1) / 2 * (σ * νg)) ≤
            ε₀ * ∑ l ∈ Finset.range s, ‖lam (t + l)‖ :=
        mul_le_mul_of_nonneg_left hlam_sum_ge hSl.1.le
      linarith
    have h2 :
        ‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2 ≤
          2 * σ * ((2 * κf * D + (σ / 2) * νg ^ 2) * (s : ℝ) +
            (α / 2) * (((τ : ℝ) + 1) * D ^ 2) -
            ε₀ * ((s : ℝ) * ‖lam t‖ - (s : ℝ) * ((s : ℝ) - 1) / 2 * (σ * νg))) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * σ)
      have hlhs_eq :
          2 * σ * ((1 / (2 * σ)) * (‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2)) =
            ‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2 := by
        field_simp
      linarith
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hθ_eq :
        2 * σ * ((2 * κf * D + (σ / 2) * νg ^ 2) * (s : ℝ) +
            (α / 2) * (((τ : ℝ) + 1) * D ^ 2) +
            ε₀ * ((s : ℝ) * ((s : ℝ) - 1) / 2 * (σ * νg))) =
          σ * ε₀ * (s : ℝ) * (θ - (ε₀ / 2) * σ * (s : ℝ)) := by
      simp only [θ, kappa0_def, kappa1_def, kappa2_def]
      field_simp
      ring
    have hθ_sub : θ - (ε₀ / 2) * σ * (s : ℝ) ≤ ‖lam t‖ - (ε₀ / 2) * σ * (s : ℝ) := by
      have h : θ ≤ ‖lam t‖ := hθk
      linarith
    have hθ_prod :
        σ * ε₀ * (s : ℝ) * (θ - (ε₀ / 2) * σ * (s : ℝ)) ≤
          σ * ε₀ * (s : ℝ) * (‖lam t‖ - (ε₀ / 2) * σ * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hθ_sub (mul_nonneg (mul_nonneg hσ.le hSl.1.le) hs_pos.le)
    have hsq : ‖lam (t + s)‖ ^ 2 ≤ (‖lam t‖ - (s : ℝ) * (σ * ε₀ / 2)) ^ 2 := by
      have h2' :
          ‖lam (t + s)‖ ^ 2 - ‖lam t‖ ^ 2 ≤
            2 * σ * ((2 * κf * D + (σ / 2) * νg ^ 2) * (s : ℝ) +
              (α / 2) * (((τ : ℝ) + 1) * D ^ 2) +
              ε₀ * ((s : ℝ) * ((s : ℝ) - 1) / 2 * (σ * νg))) -
              2 * σ * ε₀ * (s : ℝ) * ‖lam t‖ := by
        linarith
      have hsq_nn : 0 ≤ (σ * ε₀ * (s : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    have hdiff_nn : 0 ≤ ‖lam t‖ - (s : ℝ) * (σ * ε₀ / 2) := by
      have hpart : (s : ℝ) * (σ * ε₀ / 2) ≤ (νg + ε₀ / 2) * σ * (s : ℝ) := by
        nlinarith [hM.1]
      have hrest : 0 ≤ kappa0 D κf ε₀ + ((τ : ℝ) + 1) * kappa1 D ε₀ * (α / (s : ℝ)) +
          kappa2 ε₀ νg * σ := by
        have hk0 := (kappa0_pos hBd.1 hS.1 hSl.1).le
        have hk1 := (kappa1_pos hBd.1 hSl.1).le
        have hk2 := kappa2_nonneg hSl.1 hεν
        exact add_nonneg (add_nonneg hk0
          (mul_nonneg (mul_nonneg (by positivity) hk1) (div_nonneg hα.le hs_pos.le)))
          (mul_nonneg hk2 hσ.le)
      have h_le : (s : ℝ) * (σ * ε₀ / 2) ≤ θ := by
        simp only [θ]
        linarith
      linarith [hθk]
    have hnorm_le := (sq_le_sq₀ (norm_nonneg _) hdiff_nn).mp hsq
    change ‖lam (τ + (k + s))‖ - ‖lam (τ + k)‖ ≤ -(s : ℝ) * (σ * ε₀ / 2)
    have hts : τ + (k + s) = t + s := by omega
    rw [hts]
    linarith
  have hbound := drift_bound_finite hZ0 hs hθ_pos hδ_pos hζ_pos hζδ hstep hdrift
  have hpsi_eq :
      θ + (s : ℝ) * (σ * νg) +
          (s : ℝ) * (4 * (σ * νg) ^ 2 / (σ * ε₀ / 2)) *
            Real.log (8 * (σ * νg) ^ 2 / (σ * ε₀ / 2) ^ 2) =
        psiBound D κf ε₀ νg σ α τ s := by
    simp only [θ, psiBound_def, kappa3_def]
    have hlog_arg : 8 * (σ * νg) ^ 2 / (σ * ε₀ / 2) ^ 2 = 32 * νg ^ 2 / ε₀ ^ 2 := by
      field_simp
      ring
    rw [hlog_arg]
    have hcoeff : (s : ℝ) * (4 * (σ * νg) ^ 2 / (σ * ε₀ / 2)) =
        (8 * νg ^ 2 / ε₀) * σ * (s : ℝ) := by
      field_simp
      ring
    rw [hcoeff]
    ring
  intro t htτ htT
  obtain ⟨k, rfl⟩ : ∃ k, t = τ + k := ⟨t - τ, by omega⟩
  have hkT : k ≤ T := by omega
  simpa only [Z, hpsi_eq] using hbound k hkT

end DualStability

end Papers.arxiv_2205_09571
