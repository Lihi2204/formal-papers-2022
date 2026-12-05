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

public import Papers.arxiv_2209_13327.Defs

import Mathlib.Topology.Sequences
import Papers.arxiv_2209_13327.DirichletAndWholeLogistic
import Papers.arxiv_2209_13327.GlobalParabolic
import Papers.arxiv_2209_13327.GlobalWellPosedness
import Papers.arxiv_2209_13327.SingleSpecies
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Long-Time Dynamics of the Dirichlet Lotka–Volterra Competition System on Finite Graphs

This module proves the global asymptotic extinction, semitrivial exclusion, and coexistence
results for the two-species Lotka–Volterra competition system with homogeneous Dirichlet boundary
conditions on finite weighted graphs with boundary (`Theorem \ref{Th}`, the unlabelled semitrivial
exclusion theorem in Section 4.3, and `Theorem \ref{m1}` of Hu and Lei, `arXiv:2209.13327`).

## Main declarations

- `theorem_4_5_dirichlet_extinction`: extinction of species `u` when `a₁ ≤ λ₀₁ d₁` and of species
  `v` when `a₂ ≤ λ₀₂ d₂` (`Theorem \ref{Th}`).
- `theorem_4_6_dirichlet_semitrivial`: global convergence to `(s₁, 0)` when `a₁ > λ₀₁ d₁`,
  `a₂ ≤ λ₀₂ d₂`, and `u₀ ≢ 0`, and symmetrically to `(0, s₂)` when `a₁ ≤ λ₀₁ d₁`, `a₂ > λ₀₂ d₂`,
  and `v₀ ≢ 0` (Section 4.3).
- `theorem_1_3_dirichlet_dynamics`: complete classification of Dirichlet dynamics
  (`Theorem \ref{m1}`), covering competitive-exclusion regimes `(i)`–`(ii)` and the
  strong-coexistence asymptotic trapping rectangle `(sUnder, rUnder) ≤ (liminf, limsup) ≤
  (sBar, rBar)` in `(iii)`, together with uniqueness `sBar = sUnder` and `rBar = rUnder` under
  `\eqref{d}` and `\eqref{tj}`.

## Source correspondence

Corresponds to `sy1019.tex` (`arXiv:2209.13327`):
- Section 1 (`Theorem \ref{m1}`, `\eqref{k1}`, `\eqref{458}`, `\eqref{d}`, `\eqref{tj}`,
  lines 226–254).
- Section 4.3 (`Theorem \ref{Th}`, unlabelled semitrivial exclusion theorem, `\eqref{452}`,
  `\eqref{20220924-6}`, and proof of `Theorem \ref{m1}` `(iii)`, lines 1039–1225).

## Formalization notes

In `Theorem \ref{m1}` and the Section 4.3 semitrivial exclusion theorem
(`sy1019.tex`, lines 226–254, 1049–1051, `arXiv:2209.13327v1`):
1. `theorem_1_3_dirichlet_dynamics` and `theorem_4_6_dirichlet_semitrivial` explicitly include
   nonnegativity `u_0, v_0 \ge 0`, `t = 0` Dirichlet compatibility `u_0 = v_0 = 0` on
   `\partial \Omega` (witnessed by `GlobalWellPosedness.counterexample_dirichlet_without_compat`
   and `GlobalWellPosedness.counterexample_dirichlet_boundary_only_support`), and nontriviality
   `u_0 \not\equiv 0`, `v_0 \not\equiv 0`.
2. At `sy1019.tex:1050`, `(u, u) = (0, s_2(x))` is a typographical error for
   `(u, v) \to (0, s_2(x))` as `t \to \infty`, formalized in `theorem_4_6_dirichlet_semitrivial`.
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology BigOperators

/-! ### Private Symmetry, Calculus, Comparison, and Asymptotic Helpers -/

section Helpers

variable {W : Type*} [Fintype W]

private def swapBoundaryGraph (D : BoundaryGraphData W 2) : BoundaryGraphData W 2 where
  interior := D.interior
  interior_nonempty := D.interior_nonempty
  boundary_nonempty := D.boundary_nonempty
  weight := fun k ↦ D.weight (1 - k)
  meas := fun k ↦ D.meas (1 - k)
  diff := fun k ↦ D.diff (1 - k)
  isWeight := fun k ↦ D.isWeight (1 - k)
  meas_pos := fun k ↦ D.meas_pos (1 - k)
  diff_pos := fun k ↦ D.diff_pos (1 - k)
  boundary_adj := fun k ↦ D.boundary_adj (1 - k)
  interior_connected := fun k ↦ D.interior_connected (1 - k)

private def swapLVParams (p : LVParams) : LVParams where
  a₁ := p.a₂
  b₁ := p.c₂
  c₁ := p.b₂
  a₂ := p.a₁
  b₂ := p.c₁
  c₂ := p.b₁
  ha₁ := p.ha₂
  hb₁ := p.hc₂
  hc₁ := p.hb₂
  ha₂ := p.ha₁
  hb₂ := p.hc₁
  hc₂ := p.hb₁

private lemma isLVBoundarySol_swap (D : BoundaryGraphData W 2) (p : LVParams)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v) :
    IsLVBoundarySol (swapBoundaryGraph D) .dirichlet (swapLVParams p) v₀ u₀ v u := by
  refine ⟨hsol.2.1, hsol.1, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hu, hv⟩ := hsol.2.2.1 x hx t ht
    refine ⟨?_, ?_⟩
    · refine hv.congr_deriv ?_
      dsimp only [swapBoundaryGraph, swapLVParams, interiorLaplacian_def]
      have h0 : (1 : Fin 2) - 0 = 1 := rfl
      rw [h0]; ring
    · refine hu.congr_deriv ?_
      dsimp only [swapBoundaryGraph, swapLVParams, interiorLaplacian_def]
      have h1 : (1 : Fin 2) - 1 = 0 := rfl
      rw [h1]; ring
  · obtain ⟨hbu, hbv⟩ := hsol.2.2.2.1 x hx t ht
    exact ⟨by simpa [boundaryOp_dirichlet] using hbv, by simpa [boundaryOp_dirichlet] using hbu⟩
  · exact ⟨(hsol.2.2.2.2 x).2, (hsol.2.2.2.2 x).1⟩

private lemma isTimeC1Ici_const_fn {α : Type*} (S : Set α) (c : α → ℝ) :
    IsTimeC1Ici S (fun x _ ↦ c x) :=
  ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
    fun _ _ t _ ↦ hasDerivAt_const t _⟩⟩

private lemma isTimeC1Ici_shift_fn {α : Type*} {S : Set α} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {u : α → ℝ → ℝ} (hreg : IsTimeC1Ici S u) :
    IsTimeC1Ici S (fun x τ ↦ u x (t₀ + τ)) := by
  have hmap : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ici 0) (Ici 0) := fun τ hτ ↦ by
    have h0 : 0 ≤ τ := hτ; exact mem_Ici.mpr (by linarith)
  refine ⟨fun x ↦ (hreg.1 x).comp (continuous_const.add continuous_id).continuousOn hmap, ?_⟩
  obtain ⟨u', hu'c, hu'd⟩ := hreg.2
  have hmap' : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ioi 0) (Ioi 0) := fun τ hτ ↦ by
    have h0 : 0 < τ := hτ; exact mem_Ioi.mpr (by linarith)
  refine ⟨fun x τ ↦ u' x (t₀ + τ),
    fun x hx ↦ (hu'c x hx).comp (continuous_const.add continuous_id).continuousOn hmap',
    fun x hx τ hτ ↦ ?_⟩
  simpa [Function.comp_def] using
    (hu'd x hx (t₀ + τ) (hmap' hτ)).comp τ ((hasDerivAt_id τ).const_add t₀)

private lemma exists_bound_Icc {α : Type*} [Finite α] [Nonempty α] {T : ℝ} (hT : 0 ≤ T)
    {u : α → ℝ → ℝ} (hcont : ∀ x : α, ContinuousOn (u x) (Icc 0 T)) :
    ∃ M > 0, ∀ x : α, ∀ t ∈ Icc 0 T, |u x t| ≤ M := by
  classical
  have := Fintype.ofFinite α
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  choose C hC using fun x : α ↦ isCompact_Icc.exists_bound_of_continuousOn (hcont x)
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty C),
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun x t ht ↦ ?_⟩
  exact (hC x t ht).trans ((Finset.le_sup' C (Finset.mem_univ x)).trans (le_max_right 1 _))

private lemma logistic_lipschitz {a β M u v : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hv0 : 0 ≤ v) (hvM : v ≤ M) :
    |u * (a - β * u) - v * (a - β * v)| ≤ (a + 2 * β * M) * |u - v| := by
  have hfact : u * (a - β * u) - v * (a - β * v) = (a - β * (u + v)) * (u - v) := by ring
  rw [hfact, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |a - β * (u + v)| ≤ a + β * (u + v) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hβ (add_nonneg hu0 hv0))]
  exact h1.trans (by nlinarith)

private lemma exists_uniform_le_of_tendsto_zero {α : Type*} [Finite α] [Nonempty α]
    {f : α → ℝ → ℝ} (hlim : ∀ x : α, Tendsto (f x) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ 1, ∀ x : α, ∀ t ≥ T, f x t ≤ ε := by
  have := Fintype.ofFinite α
  choose Tx hTx using fun x : α ↦ eventually_atTop.mp ((hlim x).eventually (gt_mem_nhds hε))
  let T : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Tx)
  refine ⟨T, le_max_left 1 _, fun x t ht ↦ (hTx x t ?_).le⟩
  exact ((Finset.le_sup' Tx (Finset.mem_univ x)).trans (le_max_right 1 _)).trans ht

private lemma dirichlet_eigenvalue_pos (D : BoundaryGraphData W 2) (k : Fin 2)
    {lam₀ : ℝ} {φ : W → ℝ}
    (heig : WeightedGraph.IsDirichletEigenpair (D.weight k) (D.meas k) D.interior lam₀ φ)
    (hφ : ∀ x ∈ D.interior, 0 < φ x) :
    0 < lam₀ := by
  obtain ⟨zb, hzb⟩ := D.boundary_nonempty
  obtain ⟨xb, hxb, hwb⟩ := D.boundary_adj k zb hzb
  have hwb' : 0 < D.weight k xb zb := by rw [(D.isWeight k).symm]; exact hwb
  have hray := WeightedGraph.sum_mul_measureLaplacian_eq (D.isWeight k).symm
    (fun x ↦ (D.meas_pos k x).ne') D.interior heig.2.1
  have hlhs : ∑ x ∈ D.interior, D.meas k x * φ x *
      WeightedGraph.measureLaplacian (D.weight k) (D.meas k) φ x =
      lam₀ * ∑ x ∈ D.interior, D.meas k x * φ x ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [heig.2.2 x hx]; ring
  have hsp : 0 < ∑ x : W, ∑ y : W, D.weight k x y * (φ x - φ y) ^ 2 :=
    Finset.sum_pos' (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg ((D.isWeight k).nonneg x y) (sq_nonneg _))
      ⟨xb, Finset.mem_univ xb, Finset.sum_pos'
        (fun y _ ↦ mul_nonneg ((D.isWeight k).nonneg xb y) (sq_nonneg _))
        ⟨zb, Finset.mem_univ zb, by
          rw [heig.2.1 zb hzb, sub_zero]; exact mul_pos hwb' (sq_pos_of_pos (hφ xb hxb))⟩⟩
  have hnp : 0 < ∑ x ∈ D.interior, D.meas k x * φ x ^ 2 :=
    Finset.sum_pos' (fun x hx ↦ mul_nonneg (D.meas_pos k x).le (sq_nonneg _))
      ⟨xb, hxb, mul_pos (D.meas_pos k xb) (sq_pos_of_pos (hφ xb hxb))⟩
  exact pos_of_mul_pos_left (by rw [← hlhs, hray]; exact mul_pos (by positivity) hsp) hnp.le

private lemma tendsto_interiorLaplacian {ι : Type*} {F : Filter ι} (D : BoundaryGraphData W 2)
    (k : Fin 2) {u : W → ι → ℝ} {s : W → ℝ} (hlim : ∀ y : W, Tendsto (u y) F (𝓝 (s y)))
    (x : W) :
    Tendsto (fun t ↦ interiorLaplacian D k (fun y ↦ u y t) x)
      F (𝓝 (interiorLaplacian D k s x)) := by
  classical
  simp only [interiorLaplacian_apply]
  refine Finset.univ.induction_on tendsto_const_nhds fun y S hy ih ↦ ?_
  simp_rw [Finset.sum_insert hy]
  exact (((hlim y).sub (hlim x)).mul_const _).add ih

private lemma isLVSteady_coord_eq_zero {u g : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn u (Ici 0)) (hd : ∀ t > 0, HasDerivAt u (g t) t)
    (hg : Tendsto g atTop (𝓝 L)) (hlim : ∃ l, Tendsto u atTop (𝓝 l)) : L = 0 := by
  obtain ⟨l, hl⟩ := hlim
  have hmvt : ∀ n : ℕ, ∃ c : ℝ, (n : ℝ) + 1 < c ∧ c < (n : ℝ) + 2 ∧
      g c = u ((n : ℝ) + 2) - u ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope u g (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
      (hcont.mono fun t ht ↦ mem_Ici.mpr (by linarith [ht.1]))
      (fun t ht ↦ hd t (by linarith [ht.1]))
    have hden : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
    rw [hden, div_one] at hceq; exact ⟨c, hc.1, hc.2, hceq⟩
  choose c hc_gt _ hc_eq using hmvt
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc_gt n).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiff : Tendsto (fun n : ℕ ↦ u ((n : ℝ) + 2) - u ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using
      (hl.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (hl.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact tendsto_nhds_unique (hg.comp hc_top) (hdiff.congr fun n ↦ (hc_eq n).symm)

private lemma isLVBoundarySteadyState_of_tendsto (D : BoundaryGraphData W 2) (p : LVParams)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    {s r : W → ℝ}
    (hlims : ∀ x : W, Tendsto (u x) atTop (𝓝 (s x)))
    (hlimr : ∀ x : W, Tendsto (v x) atTop (𝓝 (r x))) :
    IsLVBoundarySteadyState D .dirichlet p s r := by
  have hs_out : ∀ x ∉ D.interior, s x = 0 := fun x hx ↦
    tendsto_nhds_unique (hlims x) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hsol.2.2.2.1 x hx t ht).1.symm))
  have hr_out : ∀ x ∉ D.interior, r x = 0 := fun x hx ↦
    tendsto_nhds_unique (hlimr x) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hsol.2.2.2.1 x hx t ht).2.symm))
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨hs_out x hx, hr_out x hx⟩⟩
  · have hL := isLVSteady_coord_eq_zero (hsol.1.1 x) (fun t ht ↦ (hsol.2.2.1 x hx t ht).1)
      ((tendsto_const_nhds.mul (tendsto_interiorLaplacian D 0 hlims x)).add
        ((hlims x).mul ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hlims x))).sub
          (tendsto_const_nhds.mul (hlimr x))))) ⟨s x, hlims x⟩
    linarith
  · have hL := isLVSteady_coord_eq_zero (hsol.2.1.1 x) (fun t ht ↦ (hsol.2.2.1 x hx t ht).2)
      ((tendsto_const_nhds.mul (tendsto_interiorLaplacian D 1 hlimr x)).add
        ((hlimr x).mul ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hlims x))).sub
          (tendsto_const_nhds.mul (hlimr x))))) ⟨r x, hlimr x⟩
    linarith

private lemma liminf_limsup_of_sandwich {T₀ : ℝ} {a b f : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hlo : ∀ τ ≥ 0, a τ ≤ f (T₀ + τ))
    (hhi : ∀ τ ≥ 0, f (T₀ + τ) ≤ b τ)
    (hlima : Tendsto a atTop (𝓝 L₁))
    (hlimb : Tendsto b atTop (𝓝 L₂)) :
    L₁ ≤ liminf f atTop ∧ limsup f atTop ≤ L₂ := by
  have hsh_lo : ∀ᶠ t in atTop, a (t - T₀) ≤ f t :=
    eventually_atTop.mpr ⟨T₀, fun t ht ↦ by
      simpa [add_sub_cancel] using hlo (t - T₀) (sub_nonneg.mpr ht)⟩
  have hsh_hi : ∀ᶠ t in atTop, f t ≤ b (t - T₀) :=
    eventually_atTop.mpr ⟨T₀, fun t ht ↦ by
      simpa [add_sub_cancel] using hhi (t - T₀) (sub_nonneg.mpr ht)⟩
  have hsub_tendsto : Tendsto (fun t : ℝ ↦ t - T₀) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := -T₀))
  have hlima' : Tendsto (fun t ↦ a (t - T₀)) atTop (𝓝 L₁) := hlima.comp hsub_tendsto
  have hlimb' : Tendsto (fun t ↦ b (t - T₀)) atTop (𝓝 L₂) := hlimb.comp hsub_tendsto
  have ha_bdd : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ a (t - T₀)) := hlima'.isBoundedUnder_ge
  have hb_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ b (t - T₀)) := hlimb'.isBoundedUnder_le
  have hf_ge : IsBoundedUnder (· ≥ ·) atTop f := ha_bdd.mono_ge hsh_lo
  have hf_le : IsBoundedUnder (· ≤ ·) atTop f := hb_bdd.mono_le hsh_hi
  refine ⟨?_, ?_⟩
  · rw [← hlima'.liminf_eq]
    exact liminf_le_liminf hsh_lo ha_bdd hf_le.isCoboundedUnder_ge
  · rw [← hlimb'.limsup_eq]
    exact limsup_le_limsup hsh_hi hf_ge.isCoboundedUnder_le hb_bdd

/-! ### Private Scalar and Coupled Parabolic Comparison Helpers -/

private lemma lv_dirichlet_le_logistic_u (D : BoundaryGraphData W 2) (p : LVParams)
    {u₀ v₀ : W → ℝ} {u v U : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    (hnn : ∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    (hU : IsDirichletLogisticParabolicSol D 0 p.a₁ p.b₁ u₀ U)
    (hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t) : ∀ x : W, ∀ t ≥ 0, u x t ≤ U x t := by
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  obtain ⟨hU_reg, hU_pde, hU_bc, hU_0⟩ := isDirichletLogisticParabolicSol_iff.mp hU
  refine scalar_comparison_boundary_Ici D (fun _ ↦ .dirichlet) 0 le_rfl
    (f := fun _ _ s ↦ s * (p.a₁ - p.b₁ * s)) (u_sub := u) (u_sup := U)
    (fun T hT ↦ ?_) hsol.1 hU_reg ?_ ?_
    (fun z hz τ hτ ↦ by
      rw [boundaryOp_dirichlet D rfl, boundaryOp_dirichlet D rfl,
        (by simpa [boundaryOp_dirichlet] using (hsol.2.2.2.1 z hz τ hτ).1 : u z τ = 0),
        hU_bc z hz τ hτ])
    (fun y ↦ by rw [(hsol.2.2.2.2 y).1, hU_0 y])
  · obtain ⟨Mu, _, hMu⟩ := exists_bound_Icc hT.le (fun y ↦ (hsol.1.1 y).mono Icc_subset_Ici_self)
    obtain ⟨MU, _, hMU⟩ := exists_bound_Icc hT.le (fun y ↦ (hU_reg.1 y).mono Icc_subset_Ici_self)
    exact ⟨p.a₁ + 2 * p.b₁ * max Mu MU, fun y _ τ hτ ↦
      logistic_lipschitz p.ha₁.le p.hb₁.le (hnn y τ hτ.1.le).1
        (((le_abs_self _).trans (hMu y τ (Ioc_subset_Icc_self hτ))).trans (le_max_left _ _))
        (hU_nn y τ hτ.1.le)
        (((le_abs_self _).trans (hMU y τ (Ioc_subset_Icc_self hτ))).trans (le_max_right _ _))⟩
  · refine ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u z τ) y +
        u y τ * (p.a₁ - p.b₁ * u y τ - p.c₁ * v y τ),
      fun y hy τ hτ ↦ ⟨(hsol.2.2.1 y hy τ hτ).1, by
        rw [parabolicBoundaryVal_apply]
        have h1 : 0 ≤ u y τ * (p.c₁ * v y τ) := mul_nonneg (hnn y τ (mem_Ioi.mp hτ).le).1
          (mul_nonneg p.hc₁.le (hnn y τ (mem_Ioi.mp hτ).le).2)
        linarith⟩⟩
  · exact ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ U z τ) y +
        U y τ * (p.a₁ - p.b₁ * U y τ),
      fun y hy τ hτ ↦ ⟨hU_pde y hy τ hτ, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩

private lemma lv_dirichlet_ge_sub_logistic_u (D : BoundaryGraphData W 2) (p : LVParams)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    (hnn : ∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    {T₁ ε : ℝ} (hT₁ : 0 ≤ T₁) (ha_ε : 0 < p.a₁ - p.c₁ * ε)
    (hv_le : ∀ x : W, ∀ t ≥ T₁, v x t ≤ ε)
    {U_ε : W → ℝ → ℝ}
    (hU_ε : IsDirichletLogisticParabolicSol D 0 (p.a₁ - p.c₁ * ε) p.b₁ (fun x ↦ u x T₁) U_ε)
    (hU_ε_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U_ε x t) :
    ∀ x : W, ∀ τ ≥ 0, U_ε x τ ≤ u x (T₁ + τ) := by
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  obtain ⟨hU_reg, hU_pde, hU_bc, hU_0⟩ := isDirichletLogisticParabolicSol_iff.mp hU_ε
  let u_sh : W → ℝ → ℝ := fun x τ ↦ u x (T₁ + τ)
  exact scalar_comparison_boundary_Ici D (fun _ ↦ .dirichlet) 0 le_rfl
    (f := fun _ _ s ↦ s * ((p.a₁ - p.c₁ * ε) - p.b₁ * s)) (u_sub := U_ε) (u_sup := u_sh)
    (fun T hT ↦ by
      obtain ⟨M₁, _, hM₁⟩ := exists_bound_Icc hT.le (fun y ↦ (hU_reg.1 y).mono Icc_subset_Ici_self)
      obtain ⟨M₂, _, hM₂⟩ := exists_bound_Icc hT.le
        (fun y ↦ ((isTimeC1Ici_shift_fn hT₁ hsol.1).1 y).mono Icc_subset_Ici_self)
      refine ⟨(p.a₁ - p.c₁ * ε) + 2 * p.b₁ * max M₁ M₂, fun y _ τ hτ ↦
        logistic_lipschitz ha_ε.le p.hb₁.le (hU_ε_nn y τ hτ.1.le)
          (((le_abs_self _).trans (hM₁ y τ (Ioc_subset_Icc_self hτ))).trans (le_max_left _ _))
          (hnn y (T₁ + τ) (by linarith [hτ.1.le])).1
          (((le_abs_self _).trans (hM₂ y τ (Ioc_subset_Icc_self hτ))).trans (le_max_right _ _))⟩)
    hU_reg (isTimeC1Ici_shift_fn hT₁ hsol.1)
    ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ U_ε z τ) y +
        U_ε y τ * ((p.a₁ - p.c₁ * ε) - p.b₁ * U_ε y τ),
      fun y hy τ hτ ↦ ⟨hU_pde y hy τ hτ, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
    ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u_sh z τ) y +
        u_sh y τ * (p.a₁ - p.b₁ * u_sh y τ - p.c₁ * v y (T₁ + τ)),
      fun y hy τ hτ ↦ by
        have hτ0 : 0 < τ := hτ
        have hd : HasDerivAt (u_sh y)
            (D.diff 0 * interiorLaplacian D 0 (fun z ↦ u_sh z τ) y +
              u_sh y τ * (p.a₁ - p.b₁ * u_sh y τ - p.c₁ * v y (T₁ + τ))) τ := by
          simpa [u_sh, Function.comp_def] using
            ((hsol.2.2.1 y hy (T₁ + τ) (mem_Ioi.mpr (by linarith))).1).comp τ
              ((hasDerivAt_id τ).const_add T₁)
        refine ⟨hd, ?_⟩
        rw [parabolicBoundaryVal_apply]
        have hu_nn := (hnn y (T₁ + τ) (by linarith)).1
        have hv_bnd := hv_le y (T₁ + τ) (by linarith)
        have hmul : p.c₁ * v y (T₁ + τ) ≤ p.c₁ * ε := mul_le_mul_of_nonneg_left hv_bnd p.hc₁.le
        nlinarith⟩
    (fun z hz τ hτ ↦ by
      rw [boundaryOp_dirichlet D rfl, boundaryOp_dirichlet D rfl, hU_bc z hz τ hτ]
      exact (by simpa [u_sh, boundaryOp_dirichlet] using
        (hsol.2.2.2.1 z hz (T₁ + τ) (mem_Ici.mpr (by linarith [hτ]))).1 :
        u_sh z τ = 0).ge)
    (fun y ↦ by simp [u_sh, hU_0 y])

private lemma lv_dirichlet_coupled_cmp (D : BoundaryGraphData W 2) (p : LVParams)
    {uSup uSub vSup vSub : W → ℝ → ℝ}
    (hnn : ∀ x : W, ∀ t ≥ 0, 0 ≤ uSup x t ∧ 0 ≤ uSub x t ∧ 0 ≤ vSup x t ∧ 0 ≤ vSub x t)
    (hreg_uSup : IsTimeC1Ici (D.interior : Set W) uSup)
    (hreg_uSub : IsTimeC1Ici (D.interior : Set W) uSub)
    (hreg_vSup : IsTimeC1Ici (D.interior : Set W) vSup)
    (hreg_vSub : IsTimeC1Ici (D.interior : Set W) vSub)
    (hpde_u : ∃ uSup' uSub' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t > 0,
      HasDerivAt (uSup x) (uSup' x t) t ∧ HasDerivAt (uSub x) (uSub' x t) t ∧
      uSup x t * (p.a₁ - p.b₁ * uSup x t - p.c₁ * vSub x t) ≤
        parabolicBoundaryVal D 0 (uSup' x t) (fun y ↦ uSup y t) x ∧
      parabolicBoundaryVal D 0 (uSub' x t) (fun y ↦ uSub y t) x ≤
        uSub x t * (p.a₁ - p.b₁ * uSub x t - p.c₁ * vSup x t))
    (hpde_v : ∃ vSup' vSub' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t > 0,
      HasDerivAt (vSup x) (vSup' x t) t ∧ HasDerivAt (vSub x) (vSub' x t) t ∧
      vSup x t * (p.a₂ - p.b₂ * uSub x t - p.c₂ * vSup x t) ≤
        parabolicBoundaryVal D 1 (vSup' x t) (fun y ↦ vSup y t) x ∧
      parabolicBoundaryVal D 1 (vSub' x t) (fun y ↦ vSub y t) x ≤
        vSub x t * (p.a₂ - p.b₂ * uSup x t - p.c₂ * vSub x t))
    (hbc : ∀ x ∉ D.interior, ∀ t ≥ 0,
      uSub x t ≤ 0 ∧ 0 ≤ uSup x t ∧ vSub x t ≤ 0 ∧ 0 ≤ vSup x t)
    (hinit : ∀ x : W, uSub x 0 ≤ uSup x 0 ∧ vSub x 0 ≤ vSup x 0) :
    ∀ x : W, ∀ t ≥ 0, uSub x t ≤ uSup x t ∧ vSub x t ≤ vSup x t := by
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  let wBar : Fin 2 → W → ℝ → ℝ := fun k x t ↦ if k = 0 then uSup x t else vSup x t
  let wUnder : Fin 2 → W → ℝ → ℝ := fun k x t ↦ if k = 0 then uSub x t else vSub x t
  let wBarC : Fin 2 → W → ℝ → ℝ := fun k x t ↦ wBar k x (max 0 t)
  let wUnderC : Fin 2 → W → ℝ → ℝ := fun k x t ↦ wUnder k x (max 0 t)
  have hmin_nn : ∀ k x t, 0 ≤ min (wBarC k x t) (wUnderC k x t) := fun k x t ↦ by
    have ht0 : 0 ≤ max 0 t := le_max_left 0 t
    fin_cases k <;> simp [wBarC, wUnderC, wBar, wUnder, (hnn x (max 0 t) ht0).1,
      (hnn x (max 0 t) ht0).2.1, (hnn x (max 0 t) ht0).2.2.1, (hnn x (max 0 t) ht0).2.2.2]
  have hqm : IsMixedQuasimonotone (D.interior : Set W) (Ioi 0) (lvReaction p) (fun _ ↦ ∅)
      (fun k x t ↦ min (wBar k x t) (wUnder k x t))
      (fun k x t ↦ max (wBar k x t) (wUnder k x t)) := by
    have hbase := lvReaction_mixedQuasimonotone (D.interior : Set W) (Ioi 0) p
      (Z := fun k x t ↦ max (wBarC k x t) (wUnderC k x t)) hmin_nn
    refine ⟨hbase.1, fun k x hx t ht u v hu hv j hdiff huv ↦ ?_⟩
    have ht0 : max 0 t = t := max_eq_right (mem_Ioi.mp ht).le
    exact hbase.2 k x hx t ht u v (by simpa [wBarC, wUnderC, ht0] using hu)
      (by simpa [wBarC, wUnderC, ht0] using hv) j hdiff huv
  have hcmp := comparison_coupled_boundary_Ici D (fun _ ↦ .dirichlet)
    (F := lvReaction p) (inc := fun _ ↦ ∅) (g := fun _ _ _ ↦ 0) le_rfl hqm
    (fun T hT ↦ by
      obtain ⟨M₁, _, hM₁⟩ :=
        exists_bound_Icc hT.le (fun y ↦ (hreg_uSup.1 y).mono Icc_subset_Ici_self)
      obtain ⟨M₂, _, hM₂⟩ :=
        exists_bound_Icc hT.le (fun y ↦ (hreg_uSub.1 y).mono Icc_subset_Ici_self)
      obtain ⟨M₃, _, hM₃⟩ :=
        exists_bound_Icc hT.le (fun y ↦ (hreg_vSup.1 y).mono Icc_subset_Ici_self)
      obtain ⟨M₄, _, hM₄⟩ :=
        exists_bound_Icc hT.le (fun y ↦ (hreg_vSub.1 y).mono Icc_subset_Ici_self)
      obtain ⟨L, _, hL⟩ := lvReaction_lipschitzOn (D.interior : Set W) (Ioc 0 T) p
        (B₁ := max M₁ M₂) (B₂ := max M₃ M₄) (by positivity) (by positivity)
      have hmem : ∀ u : Fin 2 → ℝ, ∀ {x : W} {t : ℝ}, t ∈ Ioc 0 T →
          inOrderInterval u (fun l ↦ min (wBar l x t) (wUnder l x t))
            (fun l ↦ max (wBar l x t) (wUnder l x t)) →
          inOrderInterval u (fun _ ↦ 0)
            (fun k ↦ if k = 0 then max M₁ M₂ else max M₃ M₄) := by
        intro u x t ht hu l
        have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
        fin_cases l
        · refine ⟨(hmin_nn 0 x t).trans ?_, (hu 0).2.trans ?_⟩
          · simpa [wBarC, wUnderC, max_eq_right htIcc.1] using (hu 0).1
          · simpa [wBar, wUnder] using max_le
              (((le_abs_self _).trans (hM₁ x t htIcc)).trans (le_max_left M₁ M₂))
              (((le_abs_self _).trans (hM₂ x t htIcc)).trans (le_max_right M₁ M₂))
        · refine ⟨(hmin_nn 1 x t).trans ?_, (hu 1).2.trans ?_⟩
          · simpa [wBarC, wUnderC, max_eq_right htIcc.1] using (hu 1).1
          · simpa [wBar, wUnder] using max_le
              (((le_abs_self _).trans (hM₃ x t htIcc)).trans (le_max_left M₃ M₄))
              (((le_abs_self _).trans (hM₄ x t htIcc)).trans (le_max_right M₃ M₄))
      refine ⟨L, hL.1, fun k x hx t ht u v hu hv ↦
        hL.2 k x hx t ht u v (hmem u ht hu) (hmem v ht hv)⟩)
    (fun k ↦ by fin_cases k <;> [exact hreg_uSup; exact hreg_vSup])
    (fun k ↦ by fin_cases k <;> [exact hreg_uSub; exact hreg_vSub])
    (fun k ↦ by
      fin_cases k
      · obtain ⟨uSup', uSub', hu⟩ := hpde_u
        refine ⟨uSup', uSub', fun x hx t ht ↦ ?_⟩
        obtain ⟨hd1, hd2, hp1, hp2⟩ := hu x hx t ht
        exact ⟨hd1, hd2, by simpa [lvReaction_zero, coupleVec_apply, wBar, wUnder] using hp1,
          by simpa [lvReaction_zero, coupleVec_apply, wBar, wUnder] using hp2⟩
      · obtain ⟨vSup', vSub', hv⟩ := hpde_v
        refine ⟨vSup', vSub', fun x hx t ht ↦ ?_⟩
        obtain ⟨hd1, hd2, hp1, hp2⟩ := hv x hx t ht
        exact ⟨hd1, hd2, by simpa [lvReaction_one, coupleVec_apply, wBar, wUnder] using hp1,
          by simpa [lvReaction_one, coupleVec_apply, wBar, wUnder] using hp2⟩)
    (fun k x hx t ht ↦ by
      fin_cases k
      · simp [boundaryOp_dirichlet, wBar, wUnder, (hbc x hx t ht).1, (hbc x hx t ht).2.1]
      · simp [boundaryOp_dirichlet, wBar, wUnder, (hbc x hx t ht).2.2.1, (hbc x hx t ht).2.2.2])
    (fun k x ↦ by fin_cases k <;> [exact (hinit x).1; exact (hinit x).2])
  exact fun x t ht ↦ ⟨by simpa [wBar, wUnder] using hcmp 0 x t ht,
    by simpa [wBar, wUnder] using hcmp 1 x t ht⟩

private lemma isLVBoundarySol_shift (D : BoundaryGraphData W 2) (p : LVParams)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v) :
    IsLVBoundarySol D .dirichlet p (fun x ↦ u x t₀) (fun x ↦ v x t₀)
      (fun x τ ↦ u x (t₀ + τ)) (fun x τ ↦ v x (t₀ + τ)) := by
  refine ⟨isTimeC1Ici_shift_fn ht₀ hsol.1, isTimeC1Ici_shift_fn ht₀ hsol.2.1,
    fun x hx τ hτ ↦ ?_, fun x hx τ hτ ↦ ?_, fun x ↦ by simp⟩
  · have hτ0 : 0 < τ := hτ
    obtain ⟨hu, hv⟩ := hsol.2.2.1 x hx (t₀ + τ) (mem_Ioi.mpr (by linarith))
    exact ⟨by simpa [Function.comp_def] using hu.comp τ ((hasDerivAt_id τ).const_add t₀),
      by simpa [Function.comp_def] using hv.comp τ ((hasDerivAt_id τ).const_add t₀)⟩
  · have hτ0 : 0 ≤ τ := hτ
    exact hsol.2.2.2.1 x hx (t₀ + τ) (mem_Ici.mpr (by linarith))

private lemma lv_dirichlet_sol_pair_cmp (D : BoundaryGraphData W 2) (p : LVParams)
    {u₀₁ v₀₁ u₀₂ v₀₂ : W → ℝ} {u₁ v₁ u₂ v₂ : W → ℝ → ℝ}
    (hsol₁ : IsLVBoundarySol D .dirichlet p u₀₁ v₀₁ u₁ v₁)
    (hsol₂ : IsLVBoundarySol D .dirichlet p u₀₂ v₀₂ u₂ v₂)
    (hnn₁ : ∀ x : W, ∀ t ≥ 0, 0 ≤ u₁ x t ∧ 0 ≤ v₁ x t)
    (hnn₂ : ∀ x : W, ∀ t ≥ 0, 0 ≤ u₂ x t ∧ 0 ≤ v₂ x t)
    (hinit : ∀ x : W, u₀₁ x ≤ u₀₂ x ∧ v₀₂ x ≤ v₀₁ x) :
    ∀ x : W, ∀ t ≥ 0, u₁ x t ≤ u₂ x t ∧ v₂ x t ≤ v₁ x t :=
  lv_dirichlet_coupled_cmp D p
    (fun x t ht ↦ ⟨(hnn₂ x t ht).1, (hnn₁ x t ht).1, (hnn₁ x t ht).2, (hnn₂ x t ht).2⟩)
    hsol₂.1 hsol₁.1 hsol₁.2.1 hsol₂.2.1
    ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u₂ z τ) y +
        u₂ y τ * (p.a₁ - p.b₁ * u₂ y τ - p.c₁ * v₂ y τ),
      fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u₁ z τ) y +
        u₁ y τ * (p.a₁ - p.b₁ * u₁ y τ - p.c₁ * v₁ y τ),
      fun y hy τ hτ ↦ ⟨(hsol₂.2.2.1 y hy τ hτ).1, (hsol₁.2.2.1 y hy τ hτ).1,
        by rw [parabolicBoundaryVal_apply]; linarith, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
    ⟨fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ v₁ z τ) y +
        v₁ y τ * (p.a₂ - p.b₂ * u₁ y τ - p.c₂ * v₁ y τ),
      fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ v₂ z τ) y +
        v₂ y τ * (p.a₂ - p.b₂ * u₂ y τ - p.c₂ * v₂ y τ),
      fun y hy τ hτ ↦ ⟨(hsol₁.2.2.1 y hy τ hτ).2, (hsol₂.2.2.1 y hy τ hτ).2,
        by rw [parabolicBoundaryVal_apply]; linarith, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
    (fun z hz τ hτ ↦ ⟨(by simpa [boundaryOp_dirichlet] using (hsol₁.2.2.2.1 z hz τ hτ).1 :
        u₁ z τ = 0).le,
      (by simpa [boundaryOp_dirichlet] using (hsol₂.2.2.2.1 z hz τ hτ).1 : u₂ z τ = 0).ge,
      (by simpa [boundaryOp_dirichlet] using (hsol₂.2.2.2.1 z hz τ hτ).2 : v₂ z τ = 0).le,
      (by simpa [boundaryOp_dirichlet] using (hsol₁.2.2.2.1 z hz τ hτ).2 : v₁ z τ = 0).ge⟩)
    (fun x ↦ ⟨by rw [(hsol₁.2.2.2.2 x).1, (hsol₂.2.2.2.2 x).1]; exact (hinit x).1,
      by rw [(hsol₂.2.2.2.2 x).2, (hsol₁.2.2.2.2 x).2]; exact (hinit x).2⟩)

/-! ### Private Section 4.3 & Theorem 1.3 (iii) Core Proofs -/

private lemma dirichlet_semitrivial_u_wins (D : BoundaryGraphData W 2) (p : LVParams)
    {lam₀₁ lam₀₂ : ℝ} {φ₁ φ₂ : W → ℝ}
    (heig₁ : WeightedGraph.IsDirichletEigenpair (D.weight 0) (D.meas 0) D.interior lam₀₁ φ₁)
    (hφ₁ : ∀ x ∈ D.interior, 0 < φ₁ x)
    (heig₂ : WeightedGraph.IsDirichletEigenpair (D.weight 1) (D.meas 1) D.interior lam₀₂ φ₂)
    (hφ₂ : ∀ x ∈ D.interior, 0 < φ₂ x)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    (hnn : ∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0) (hv₀_bc : ∀ x ∉ D.interior, v₀ x = 0)
    (hgt₁ : lam₀₁ * D.diff 0 < p.a₁) (hle₂ : p.a₂ ≤ lam₀₂ * D.diff 1)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) :
    ∃ s₁ : W → ℝ,
      WeightedGraph.IsDirichletLogisticSol (D.weight 0) (D.meas 0) D.interior (D.diff 0)
        p.a₁ p.b₁ s₁ ∧
      (∀ x ∈ D.interior, 0 < s₁ x) ∧
      ∀ x : W, Tendsto (u x) atTop (𝓝 (s₁ x)) ∧ Tendsto (v x) atTop (𝓝 0) := by
  classical
  obtain ⟨x_any, hx_any⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  obtain ⟨s₁, hs₁_sol, hs₁_pos, hs₁_uniq⟩ :=
    existsUnique_pos_dirichletLogisticSol_of_gt D 0 heig₁ hφ₁ hgt₁ p.hb₁
  obtain ⟨V_chk, hV_chk, hV_chk_nn, _, _⟩ :=
    existsUnique_dirichletLogisticParabolicSol D 1 p.ha₂ p.hc₂ hv₀_nn hv₀_bc
  have hv_le_V : ∀ x : W, ∀ t ≥ 0, v x t ≤ V_chk x t := by
    obtain ⟨hV_reg, hV_pde, hV_bc, hV_0⟩ := isDirichletLogisticParabolicSol_iff.mp hV_chk
    have hV' : IsDirichletLogisticParabolicSol (swapBoundaryGraph D) 0
        (swapLVParams p).a₁ (swapLVParams p).b₁ v₀ V_chk :=
      isDirichletLogisticParabolicSol_iff.mpr ⟨hV_reg,
        fun y hy t ht ↦ hV_pde y hy t ht,
        fun y hy t ht ↦ hV_bc y hy t ht, hV_0⟩
    exact lv_dirichlet_le_logistic_u (swapBoundaryGraph D) (swapLVParams p)
      (isLVBoundarySol_swap D p hsol) (fun x t ht ↦ ⟨(hnn x t ht).2, (hnn x t ht).1⟩) hV' hV_chk_nn
  have hv_lim : ∀ x : W, Tendsto (v x) atTop (𝓝 0) := fun x ↦ by
    have hV_lim := tendsto_dirichletLogistic_zero_of_le D 1 heig₂ hφ₂ p.ha₂ hle₂ p.hc₂
      hv₀_nn hv₀_bc hV_chk hV_chk_nn x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hnn x t ht).2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hv_le_V x t ht
  obtain ⟨U_sup, hU_sup, hU_sup_nn, _, _⟩ :=
    existsUnique_dirichletLogisticParabolicSol D 0 p.ha₁ p.hb₁ hu₀_nn hu₀_bc
  have hu₀_nt_in : ∃ x ∈ D.interior, u₀ x ≠ 0 := by
    obtain ⟨xw, hxw⟩ := hu₀_nt; refine ⟨xw, ?_, hxw⟩; by_contra h; exact hxw (hu₀_bc xw h)
  have hU_sup_lim : ∀ x : W, Tendsto (U_sup x) atTop (𝓝 (s₁ x)) :=
    tendsto_dirichletLogistic_pos_of_gt D 0 heig₁ hφ₁ hgt₁ p.hb₁ hs₁_sol hs₁_pos
      hu₀_nn hu₀_bc hu₀_nt_in hU_sup hU_sup_nn
  have hu_le_sup : ∀ x : W, ∀ t ≥ 0, u x t ≤ U_sup x t :=
    lv_dirichlet_le_logistic_u D p hsol hnn hU_sup hU_sup_nn
  refine ⟨s₁, hs₁_sol, hs₁_pos, ?_⟩
  have hlam₀₁_pos : 0 < lam₀₁ := dirichlet_eigenvalue_pos D 0 heig₁ hφ₁
  by_cases hv₀_nt : ∃ x : W, v₀ x ≠ 0
  · let ε₀ : ℝ := (p.a₁ - lam₀₁ * D.diff 0) / p.c₁
    have hε₀_pos : 0 < ε₀ := div_pos (sub_pos.mpr hgt₁) p.hc₁
    have hsub_eps : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ s_ε : W → ℝ,
          WeightedGraph.IsDirichletLogisticSol (D.weight 0) (D.meas 0) D.interior
            (D.diff 0) (p.a₁ - p.c₁ * ε) p.b₁ s_ε ∧
          (∀ x ∈ D.interior, 0 < s_ε x) ∧
          (∀ x : W, 0 ≤ s_ε x ∧ s_ε x ≤ p.a₁ / p.b₁) ∧
          ∀ x : W, ∀ η > 0, ∀ᶠ t in atTop, s_ε x - η ≤ u x t := by
      intro ε hε hε_lt
      have hgt_ε : lam₀₁ * D.diff 0 < p.a₁ - p.c₁ * ε := by
        have := (lt_div_iff₀ p.hc₁).mp hε_lt; linarith
      have ha_ε : 0 < p.a₁ - p.c₁ * ε := lt_trans (mul_pos hlam₀₁_pos (D.diff_pos 0)) hgt_ε
      obtain ⟨T₁, hT₁_ge1, hv_bnd⟩ := exists_uniform_le_of_tendsto_zero hv_lim hε
      have hT₁_pos : 0 < T₁ := by linarith
      let u_T₁ : W → ℝ := fun x ↦ u x T₁
      have hu_T₁_nn : ∀ x : W, 0 ≤ u_T₁ x := fun x ↦ (hnn x T₁ hT₁_pos.le).1
      have hu_T₁_bc : ∀ x ∉ D.interior, u_T₁ x = 0 := fun x hx ↦ by
        simpa [u_T₁, boundaryOp_dirichlet] using (hsol.2.2.2.1 x hx T₁ hT₁_pos.le).1
      have hu_T₁_nt : ∃ x ∈ D.interior, u_T₁ x ≠ 0 := ⟨x_any, hx_any,
        (lvBoundarySol_pos_dirichlet D rfl p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt
          x_any hx_any T₁ hT₁_pos).1.ne'⟩
      obtain ⟨s_ε, hs_ε_sol, hs_ε_pos, _⟩ :=
        existsUnique_pos_dirichletLogisticSol_of_gt D 0 heig₁ hφ₁ hgt_ε p.hb₁
      obtain ⟨U_ε, hU_ε, hU_ε_nn, _, _⟩ :=
        existsUnique_dirichletLogisticParabolicSol D 0 ha_ε p.hb₁ hu_T₁_nn hu_T₁_bc
      have hU_ε_lim := tendsto_dirichletLogistic_pos_of_gt D 0 heig₁ hφ₁ hgt_ε p.hb₁
        hs_ε_sol hs_ε_pos hu_T₁_nn hu_T₁_bc hu_T₁_nt hU_ε hU_ε_nn
      have hU_ε_le_u :=
        lv_dirichlet_ge_sub_logistic_u D p hsol hnn hT₁_pos.le ha_ε hv_bnd hU_ε hU_ε_nn
      refine ⟨s_ε, hs_ε_sol, hs_ε_pos, fun x ↦ ⟨?_, ?_⟩, fun x η hη ↦ ?_⟩
      · by_cases hx : x ∈ D.interior <;> [exact (hs_ε_pos x hx).le; rw [hs_ε_sol.1 x hx]]
      · exact (WeightedGraph.isDirichletLogisticSol_le_div (D.isWeight 0) (D.meas_pos 0)
          (D.diff_pos 0).le ha_ε.le p.hb₁
          (fun y ↦ by
            by_cases hy : y ∈ D.interior <;> [exact (hs_ε_pos y hy).le; rw [hs_ε_sol.1 y hy]])
          hs_ε_sol x).trans (div_le_div_of_nonneg_right (by linarith [mul_pos p.hc₁ hε]) p.hb₁.le)
      · obtain ⟨T_ε, hT_ε⟩ := eventually_atTop.mp
          ((hU_ε_lim x).eventually (lt_mem_nhds (sub_lt_self (s_ε x) hη)))
        refine eventually_atTop.mpr ⟨T₁ + max 0 T_ε, fun t ht ↦ ?_⟩
        calc s_ε x - η
          _ ≤ U_ε x (t - T₁) := (hT_ε (t - T₁) (by linarith [le_max_right (0 : ℝ) T_ε])).le
          _ ≤ u x (T₁ + (t - T₁)) := hU_ε_le_u x (t - T₁) (by linarith [le_max_left (0 : ℝ) T_ε])
          _ = u x t := by ring_nf
    obtain ⟨s_half, hs_half_sol, hs_half_pos, _, _⟩ := hsub_eps (ε₀ / 2) (by linarith) (by linarith)
    let epsSeq : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 2)
    have heps_pos : ∀ n : ℕ, 0 < epsSeq n := fun n ↦ div_pos hε₀_pos (by positivity)
    have heps_le_half : ∀ n : ℕ, epsSeq n ≤ ε₀ / 2 := fun n ↦
      div_le_div_of_nonneg_left hε₀_pos.le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have heps_lt : ∀ n : ℕ, epsSeq n < ε₀ := fun n ↦ lt_of_le_of_lt (heps_le_half n) (by linarith)
    have heps_lim : Tendsto epsSeq atTop (𝓝 0) := by
      simpa [epsSeq] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    choose sSeq hsSeq_sol hsSeq_pos hsSeq_bnd hSeq_ev using
      fun n : ℕ ↦ hsub_eps (epsSeq n) (heps_pos n) (heps_lt n)
    have hsSeq_ge_half : ∀ n : ℕ, ∀ x : W, s_half x ≤ sSeq n x := by
      intro n x
      have hgt_n : lam₀₁ * D.diff 0 < p.a₁ - p.c₁ * epsSeq n := by
        have := (lt_div_iff₀ p.hc₁).mp (heps_lt n); linarith
      have ha_n : 0 < p.a₁ - p.c₁ * epsSeq n := lt_trans (mul_pos hlam₀₁_pos (D.diff_pos 0)) hgt_n
      have hs_half_nn : ∀ y : W, 0 ≤ s_half y := fun y ↦ by
        by_cases hy : y ∈ D.interior <;> [exact (hs_half_pos y hy).le; rw [hs_half_sol.1 y hy]]
      obtain ⟨U_n, hU_n, hU_n_nn, _, _⟩ :=
        existsUnique_dirichletLogisticParabolicSol D 0 ha_n p.hb₁ hs_half_nn hs_half_sol.1
      obtain ⟨hU_n_reg, hU_n_pde, hU_n_bc, hU_n_0⟩ := isDirichletLogisticParabolicSol_iff.mp hU_n
      have hhalf_le_Un : ∀ y : W, ∀ t ≥ 0, s_half y ≤ U_n y t := by
        intro y t ht
        rcases eq_or_lt_of_le ht with rfl | hpos
        · rw [hU_n_0 y]
        · exact scalar_comparison_boundary_Ici D (fun _ ↦ .dirichlet) 0 le_rfl
            (f := fun _ _ z ↦ z * ((p.a₁ - p.c₁ * epsSeq n) - p.b₁ * z))
            (u_sub := fun z _ ↦ s_half z) (u_sup := U_n)
            (fun T hT ↦ by
              obtain ⟨M₁, _, hM₁⟩ := exists_bound_Icc hT.le (fun z ↦
                ((isTimeC1Ici_const_fn (D.interior : Set W) s_half).1 z).mono Icc_subset_Ici_self)
              obtain ⟨M₂, _, hM₂⟩ := exists_bound_Icc hT.le
                (fun z ↦ (hU_n_reg.1 z).mono Icc_subset_Ici_self)
              refine ⟨(p.a₁ - p.c₁ * epsSeq n) + 2 * p.b₁ * max M₁ M₂, fun z _ τ hτ ↦
                logistic_lipschitz ha_n.le p.hb₁.le (hs_half_nn z)
                  (((le_abs_self _).trans (hM₁ z τ (Ioc_subset_Icc_self hτ))).trans
                    (le_max_left _ _))
                  (hU_n_nn z τ hτ.1.le)
                  (((le_abs_self _).trans (hM₂ z τ (Ioc_subset_Icc_self hτ))).trans
                    (le_max_right _ _))⟩)
            (isTimeC1Ici_const_fn (D.interior : Set W) s_half) hU_n_reg
            ⟨fun _ _ ↦ 0, fun z hz _ _ ↦ ⟨hasDerivAt_const _ _, by
              rw [parabolicBoundaryVal_apply]
              have heq := hs_half_sol.2 z hz; rw [interiorLaplacian_def]
              have hmul : p.c₁ * epsSeq n ≤ p.c₁ * (ε₀ / 2) :=
                mul_le_mul_of_nonneg_left (heps_le_half n) p.hc₁.le
              nlinarith [hs_half_nn z]⟩⟩
            ⟨fun z τ ↦ D.diff 0 * interiorLaplacian D 0 (fun w ↦ U_n w τ) z +
                U_n z τ * ((p.a₁ - p.c₁ * epsSeq n) - p.b₁ * U_n z τ),
              fun z hz τ hτ ↦ ⟨hU_n_pde z hz τ hτ, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
            (fun z hz τ hτ ↦ by
              rw [boundaryOp_dirichlet D rfl, boundaryOp_dirichlet D rfl,
                hs_half_sol.1 z hz, hU_n_bc z hz τ hτ])
            (fun z ↦ by rw [hU_n_0 z]) y t ht
      have hUn_lim := tendsto_dirichletLogistic_pos_of_gt D 0 heig₁ hφ₁ hgt_n p.hb₁
        (hsSeq_sol n) (hsSeq_pos n) hs_half_nn hs_half_sol.1
        ⟨x_any, hx_any, (hs_half_pos x_any hx_any).ne'⟩ hU_n hU_n_nn x
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hUn_lim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hhalf_le_Un x t ht
    obtain ⟨S_bar, _, φ_sub, hφ_mono, hφ_lim⟩ :=
      (isCompact_univ_pi fun _ : W ↦ isCompact_Icc).tendsto_subseq (fun n x _ ↦ hsSeq_bnd n x)
    have hS_lim : ∀ x : W, Tendsto (fun k ↦ sSeq (φ_sub k) x) atTop (𝓝 (S_bar x)) :=
      tendsto_pi_nhds.mp hφ_lim
    have hS_sol : WeightedGraph.IsDirichletLogisticSol (D.weight 0) (D.meas 0) D.interior
        (D.diff 0) p.a₁ p.b₁ S_bar := by
      refine ⟨fun x hx ↦ tendsto_nhds_unique (hS_lim x)
        (tendsto_const_nhds.congr fun k ↦ ((hsSeq_sol (φ_sub k)).1 x hx).symm), fun x hx ↦ ?_⟩
      have hlhs : Tendsto (fun k ↦ D.diff 0 *
          WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) (sSeq (φ_sub k)) x)
          atTop (𝓝 (D.diff 0 *
            WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) S_bar x)) := by
        have ht := (tendsto_interiorLaplacian D 0 hS_lim x).neg
        simp only [interiorLaplacian_def, neg_neg] at ht
        exact tendsto_const_nhds.mul ht
      have hrhs : Tendsto (fun k ↦ sSeq (φ_sub k) x *
          ((p.a₁ - p.c₁ * epsSeq (φ_sub k)) - p.b₁ * sSeq (φ_sub k) x))
          atTop (𝓝 (S_bar x * (p.a₁ - p.b₁ * S_bar x))) := by
        have heq_lim : S_bar x * ((p.a₁ - p.c₁ * 0) - p.b₁ * S_bar x) =
            S_bar x * (p.a₁ - p.b₁ * S_bar x) := by ring
        rw [← heq_lim]
        exact (hS_lim x).mul ((tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (heps_lim.comp hφ_mono.tendsto_atTop))).sub
          (tendsto_const_nhds.mul (hS_lim x)))
      exact tendsto_nhds_unique (hlhs.congr fun k ↦ (hsSeq_sol (φ_sub k)).2 x hx) hrhs
    have hS_eq : S_bar = s₁ := hs₁_uniq S_bar hS_sol fun x hx ↦
      lt_of_lt_of_le (hs_half_pos x hx) (le_of_tendsto_of_tendsto tendsto_const_nhds (hS_lim x)
        (Eventually.of_forall fun k ↦ hsSeq_ge_half (φ_sub k) x))
    intro x
    refine ⟨Metric.tendsto_atTop.mpr fun η hη ↦ ?_, hv_lim x⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hS_lim x) (η / 2) (by linarith)
    have hdistK : dist (sSeq (φ_sub K) x) (s₁ x) < η / 2 := by rw [← hS_eq]; exact hK K le_rfl
    obtain ⟨T_low, hT_low⟩ := eventually_atTop.mp (hSeq_ev (φ_sub K) x (η / 2) (by linarith))
    obtain ⟨T_high, hT_high⟩ := Metric.tendsto_atTop.mp (hU_sup_lim x) η hη
    refine ⟨max 0 (max T_low T_high), fun t ht ↦ ?_⟩
    have hlow_t : s₁ x - η < u x t := by
      have h1 : s₁ x - η / 2 < sSeq (φ_sub K) x := by
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hdistK)).1]
      have h2 := hT_low t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
      linarith
    have hhigh_t : u x t < s₁ x + η := by
      have h1 := (abs_lt.mp (by
        simpa [Real.dist_eq] using
          hT_high t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).2
      have h2 := hu_le_sup x t ((le_max_left _ _).trans ht)
      linarith
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · push Not at hv₀_nt
    obtain ⟨_, _, _, _, _, huniq⟩ := existsUnique_lvBoundarySol D .dirichlet (Or.inr rfl) p
      hu₀_nn hv₀_nn (fun x hx ↦ ⟨by simp [boundaryOp_dirichlet, hu₀_bc x hx],
        by simp [boundaryOp_dirichlet, hv₀_bc x hx]⟩)
    have hU0_sol : IsLVBoundarySol D .dirichlet p u₀ v₀ U_sup (fun _ _ ↦ 0) := by
      obtain ⟨hU_reg, hU_pde, hU_bc, hU_0⟩ := isDirichletLogisticParabolicSol_iff.mp hU_sup
      refine ⟨hU_reg, isTimeC1Ici_const_fn _ _, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
        fun x ↦ ⟨hU_0 x, (hv₀_nt x).symm⟩⟩
      · refine ⟨(hU_pde x hx t ht).congr_deriv (by ring), ?_⟩
        have h0 : D.diff 1 * interiorLaplacian D 1 (fun _ ↦ 0) x +
            0 * (p.a₂ - p.b₂ * U_sup x t - p.c₂ * 0) = 0 := by simp
        rw [h0]; exact hasDerivAt_const t 0
      · exact ⟨hU_bc x hx t ht, by simp [boundaryOp_dirichlet]⟩
    have hu_eq : ∀ x : W, ∀ t ≥ 0, u x t = U_sup x t := fun x t ht ↦
      (huniq u v hsol x t ht).1.trans (huniq U_sup (fun _ _ ↦ 0) hU0_sol x t ht).1.symm
    intro x
    refine ⟨(hU_sup_lim x).congr' ?_, hv_lim x⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hu_eq x t ht).symm

private lemma dirichlet_coexistence_trap (D : BoundaryGraphData W 2) (p : LVParams)
    {lam₀₁ lam₀₂ : ℝ} {φ₁ φ₂ : W → ℝ}
    (heig₁ : WeightedGraph.IsDirichletEigenpair (D.weight 0) (D.meas 0) D.interior lam₀₁ φ₁)
    (hφ₁ : ∀ x ∈ D.interior, 0 < φ₁ x)
    (heig₂ : WeightedGraph.IsDirichletEigenpair (D.weight 1) (D.meas 1) D.interior lam₀₂ φ₂)
    (hφ₂ : ∀ x ∈ D.interior, 0 < φ₂ x)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    (hnn : ∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0) (hv₀_bc : ∀ x ∉ D.interior, v₀ x = 0)
    (hgt₁ : lam₀₁ * D.diff 0 < p.a₁) (hgt₂ : lam₀₂ * D.diff 1 < p.a₂)
    (hk1₁ : (p.c₁ / p.c₂) * p.a₂ < p.a₁ - lam₀₁ * D.diff 0)
    (hk1₂ : (p.b₂ / p.b₁) * p.a₁ < p.a₂ - lam₀₂ * D.diff 1)
    (hu₀_nt : ∃ x : W, u₀ x ≠ 0) (hv₀_nt : ∃ x : W, v₀ x ≠ 0) :
    ∃ sBar rUnder sUnder rBar : W → ℝ,
      IsLVBoundarySteadyState D .dirichlet p sBar rUnder ∧
      IsLVBoundarySteadyState D .dirichlet p sUnder rBar ∧
      (∀ x ∈ D.interior, 0 < sUnder x ∧ sUnder x ≤ sBar x ∧ 0 < rUnder x ∧ rUnder x ≤ rBar x) ∧
      (∀ x ∉ D.interior, sUnder x = 0 ∧ sBar x = 0 ∧ rUnder x = 0 ∧ rBar x = 0) ∧
      (∀ x : W, sUnder x ≤ liminf (u x) atTop ∧ limsup (u x) atTop ≤ sBar x ∧
        rUnder x ≤ liminf (v x) atTop ∧ limsup (v x) atTop ≤ rBar x) := by
  classical
  obtain ⟨x_any, hx_any⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  obtain ⟨s₁, hs₁_sol, hs₁_pos, _⟩ :=
    existsUnique_pos_dirichletLogisticSol_of_gt D 0 heig₁ hφ₁ hgt₁ p.hb₁
  obtain ⟨s₂, hs₂_sol, hs₂_pos, _⟩ :=
    existsUnique_pos_dirichletLogisticSol_of_gt D 1 heig₂ hφ₂ hgt₂ p.hc₂
  have hs₁_nn : ∀ x : W, 0 ≤ s₁ x := fun x ↦ by
    by_cases hx : x ∈ D.interior <;> [exact (hs₁_pos x hx).le; rw [hs₁_sol.1 x hx]]
  have hs₂_nn : ∀ x : W, 0 ≤ s₂ x := fun x ↦ by
    by_cases hx : x ∈ D.interior <;> [exact (hs₂_pos x hx).le; rw [hs₂_sol.1 x hx]]
  obtain ⟨U_chk, hU_chk, hU_chk_nn, _, _⟩ :=
    existsUnique_dirichletLogisticParabolicSol D 0 p.ha₁ p.hb₁ hu₀_nn hu₀_bc
  obtain ⟨V_chk, hV_chk, hV_chk_nn, _, _⟩ :=
    existsUnique_dirichletLogisticParabolicSol D 1 p.ha₂ p.hc₂ hv₀_nn hv₀_bc
  have hu₀_nt_in : ∃ x ∈ D.interior, u₀ x ≠ 0 := by
    obtain ⟨xw, hxw⟩ := hu₀_nt; refine ⟨xw, ?_, hxw⟩; by_contra h; exact hxw (hu₀_bc xw h)
  have hv₀_nt_in : ∃ x ∈ D.interior, v₀ x ≠ 0 := by
    obtain ⟨xw, hxw⟩ := hv₀_nt; refine ⟨xw, ?_, hxw⟩; by_contra h; exact hxw (hv₀_bc xw h)
  have hU_chk_lim := tendsto_dirichletLogistic_pos_of_gt D 0 heig₁ hφ₁ hgt₁ p.hb₁
    hs₁_sol hs₁_pos hu₀_nn hu₀_bc hu₀_nt_in hU_chk hU_chk_nn
  have hV_chk_lim := tendsto_dirichletLogistic_pos_of_gt D 1 heig₂ hφ₂ hgt₂ p.hc₂
    hs₂_sol hs₂_pos hv₀_nn hv₀_bc hv₀_nt_in hV_chk hV_chk_nn
  have hu_le_chk := lv_dirichlet_le_logistic_u D p hsol hnn hU_chk hU_chk_nn
  have hv_le_chk : ∀ x : W, ∀ t ≥ 0, v x t ≤ V_chk x t := by
    obtain ⟨hV_reg, hV_pde, hV_bc, hV_0⟩ := isDirichletLogisticParabolicSol_iff.mp hV_chk
    have hV' : IsDirichletLogisticParabolicSol (swapBoundaryGraph D) 0
        (swapLVParams p).a₁ (swapLVParams p).b₁ v₀ V_chk :=
      isDirichletLogisticParabolicSol_iff.mpr ⟨hV_reg,
        fun y hy t ht ↦ hV_pde y hy t ht,
        fun y hy t ht ↦ hV_bc y hy t ht, hV_0⟩
    exact lv_dirichlet_le_logistic_u (swapBoundaryGraph D) (swapLVParams p)
      (isLVBoundarySol_swap D p hsol) (fun x t ht ↦ ⟨(hnn x t ht).2, (hnn x t ht).1⟩) hV' hV_chk_nn
  let bnd₁ : ℝ := (p.b₁ / (p.a₁ * p.b₂)) * (p.a₂ - lam₀₂ * D.diff 1) - 1
  let bnd₂ : ℝ := (p.c₂ / (p.a₂ * p.c₁)) * (p.a₁ - lam₀₁ * D.diff 0) - 1
  have hbnd₁_pos : 0 < bnd₁ := by
    have h1 : (p.b₁ / (p.a₁ * p.b₂)) * ((p.b₂ / p.b₁) * p.a₁) <
        (p.b₁ / (p.a₁ * p.b₂)) * (p.a₂ - lam₀₂ * D.diff 1) :=
      mul_lt_mul_of_pos_left hk1₂ (div_pos p.hb₁ (mul_pos p.ha₁ p.hb₂))
    have h2 : (p.b₁ / (p.a₁ * p.b₂)) * ((p.b₂ / p.b₁) * p.a₁) = 1 := by
      field_simp [p.ha₁.ne', p.hb₁.ne', p.hb₂.ne']
    dsimp only [bnd₁]; linarith
  have hbnd₂_pos : 0 < bnd₂ := by
    have h1 : (p.c₂ / (p.a₂ * p.c₁)) * ((p.c₁ / p.c₂) * p.a₂) <
        (p.c₂ / (p.a₂ * p.c₁)) * (p.a₁ - lam₀₁ * D.diff 0) :=
      mul_lt_mul_of_pos_left hk1₁ (div_pos p.hc₂ (mul_pos p.ha₂ p.hc₁))
    have h2 : (p.c₂ / (p.a₂ * p.c₁)) * ((p.c₁ / p.c₂) * p.a₂) = 1 := by
      field_simp [p.ha₂.ne', p.hc₁.ne', p.hc₂.ne']
    dsimp only [bnd₂]; linarith
  let ε : ℝ := min bnd₁ bnd₂ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt₁ : ε < bnd₁ := by have := min_le_left bnd₁ bnd₂; dsimp only [ε]; linarith
  have hε_lt₂ : ε < bnd₂ := by have := min_le_right bnd₁ bnd₂; dsimp only [ε]; linarith
  let E : ℝ := (1 / p.c₂) * (p.a₂ - lam₀₂ * D.diff 1 - (1 + ε) * (p.a₁ / p.b₁) * p.b₂)
  let F : ℝ := (1 / p.b₁) * (p.a₁ - lam₀₁ * D.diff 0 - (1 + ε) * (p.a₂ / p.c₂) * p.c₁)
  have hE_pos : 0 < E := by
    have h1 : 1 + ε < (p.b₁ / (p.a₁ * p.b₂)) * (p.a₂ - lam₀₂ * D.diff 1) := by
      dsimp only [bnd₁] at hε_lt₁; linarith
    have hmul := mul_lt_mul_of_pos_right h1 (div_pos (mul_pos p.ha₁ p.hb₂) p.hb₁)
    have hid : (p.b₁ / (p.a₁ * p.b₂)) * (p.a₂ - lam₀₂ * D.diff 1) * ((p.a₁ * p.b₂) / p.b₁) =
        p.a₂ - lam₀₂ * D.diff 1 := by field_simp [p.ha₁.ne', p.hb₁.ne', p.hb₂.ne']
    have h3 : (1 + ε) * (p.a₁ / p.b₁) * p.b₂ = (1 + ε) * ((p.a₁ * p.b₂) / p.b₁) := by ring
    exact mul_pos (one_div_pos.mpr p.hc₂) (by linarith)
  have hF_pos : 0 < F := by
    have h1 : 1 + ε < (p.c₂ / (p.a₂ * p.c₁)) * (p.a₁ - lam₀₁ * D.diff 0) := by
      dsimp only [bnd₂] at hε_lt₂; linarith
    have hmul := mul_lt_mul_of_pos_right h1 (div_pos (mul_pos p.ha₂ p.hc₁) p.hc₂)
    have hid : (p.c₂ / (p.a₂ * p.c₁)) * (p.a₁ - lam₀₁ * D.diff 0) * ((p.a₂ * p.c₁) / p.c₂) =
        p.a₁ - lam₀₁ * D.diff 0 := by field_simp [p.ha₂.ne', p.hc₁.ne', p.hc₂.ne']
    have h3 : (1 + ε) * (p.a₂ / p.c₂) * p.c₁ = (1 + ε) * ((p.a₂ * p.c₁) / p.c₂) := by ring
    exact mul_pos (one_div_pos.mpr p.hb₁) (by linarith)
  choose Tu hTu using fun x : D.interior ↦ eventually_atTop.mp ((hU_chk_lim x.1).eventually
    (gt_mem_nhds (lt_mul_of_one_lt_left (hs₁_pos x.1 x.2) (by linarith : (1 : ℝ) < 1 + ε))))
  choose Tv hTv using fun x : D.interior ↦ eventually_atTop.mp ((hV_chk_lim x.1).eventually
    (gt_mem_nhds (lt_mul_of_one_lt_left (hs₂_pos x.1 x.2) (by linarith : (1 : ℝ) < 1 + ε))))
  let hΩ_sort : Finset D.interior := D.interior.attach
  have hΩ_sort_ne : hΩ_sort.Nonempty := ⟨⟨x_any, hx_any⟩, Finset.mem_attach _ _⟩
  let T₂ : ℝ := max 1 (max (hΩ_sort.sup' hΩ_sort_ne Tu) (hΩ_sort.sup' hΩ_sort_ne Tv))
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hpos_T₂ := lvBoundarySol_pos_dirichlet D rfl p hsol hu₀_nn hv₀_nn hu₀_nt hv₀_nt
  let m_min : ℝ := D.interior.inf' D.interior_nonempty
    (fun x ↦ min (min (u x T₂) (v x T₂)) (min E F))
  have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff D.interior_nonempty).mpr fun x hx ↦
    lt_min (lt_min (hpos_T₂ x hx T₂ hT₂_pos).1 (hpos_T₂ x hx T₂ hT₂_pos).2) (lt_min hE_pos hF_pos)
  let φ_max : ℝ :=
    max (D.interior.sup' D.interior_nonempty φ₁) (D.interior.sup' D.interior_nonempty φ₂)
  have hφ_max_pos : 0 < φ_max := lt_of_lt_of_le (hφ₁ x_any hx_any)
    ((Finset.le_sup' φ₁ hx_any).trans (le_max_left _ _))
  let δ : ℝ := m_min / φ_max
  have hδ_pos : 0 < δ := div_pos hm_min_pos hφ_max_pos
  have hδ_le : ∀ x ∈ D.interior,
      δ * φ₁ x ≤ min (min (u x T₂) (v x T₂)) (min E F) ∧
      δ * φ₂ x ≤ min (min (u x T₂) (v x T₂)) (min E F) := fun x hx ↦
    ⟨(mul_le_mul_of_nonneg_left ((Finset.le_sup' φ₁ hx).trans (le_max_left _ _)) hδ_pos.le).trans
      ((div_mul_cancel₀ m_min hφ_max_pos.ne').le.trans (Finset.inf'_le _ hx)),
     (mul_le_mul_of_nonneg_left ((Finset.le_sup' φ₂ hx).trans (le_max_right _ _)) hδ_pos.le).trans
      ((div_mul_cancel₀ m_min hφ_max_pos.ne').le.trans (Finset.inf'_le _ hx))⟩
  let uBar₀ : W → ℝ := fun x ↦ (1 + ε) * s₁ x
  let vBar₀ : W → ℝ := fun x ↦ (1 + ε) * s₂ x
  let uUnder₀ : W → ℝ := fun x ↦ δ * φ₁ x
  let vUnder₀ : W → ℝ := fun x ↦ δ * φ₂ x
  have hinit_ord : ∀ x : W,
      uUnder₀ x ≤ u x T₂ ∧ u x T₂ ≤ uBar₀ x ∧ vUnder₀ x ≤ v x T₂ ∧ v x T₂ ≤ vBar₀ x := fun x ↦ by
    by_cases hx : x ∈ D.interior
    · let xi : D.interior := ⟨x, hx⟩
      have hxi : xi ∈ hΩ_sort := Finset.mem_attach _ _
      exact ⟨(hδ_le x hx).1.trans ((min_le_left _ _).trans (min_le_left _ _)),
        (hu_le_chk x T₂ hT₂_pos.le).trans (hTu xi T₂ (((Finset.le_sup' Tu hxi).trans
          (le_max_left _ _)).trans (le_max_right 1 _))).le,
        (hδ_le x hx).2.trans ((min_le_left _ _).trans (min_le_right _ _)),
        (hv_le_chk x T₂ hT₂_pos.le).trans (hTv xi T₂ (((Finset.le_sup' Tv hxi).trans
          (le_max_right _ _)).trans (le_max_right 1 _))).le⟩
    · have hu0 : u x T₂ = 0 := by
        simpa [boundaryOp_dirichlet] using (hsol.2.2.2.1 x hx T₂ hT₂_pos.le).1
      have hv0 : v x T₂ = 0 := by
        simpa [boundaryOp_dirichlet] using (hsol.2.2.2.1 x hx T₂ hT₂_pos.le).2
      simp [uUnder₀, uBar₀, vUnder₀, vBar₀, hu0, hv0, heig₁.2.1 x hx, heig₂.2.1 x hx,
        hs₁_sol.1 x hx, hs₂_sol.1 x hx]
  have hprof_nn : ∀ x : W, 0 ≤ uBar₀ x ∧ 0 ≤ vBar₀ x ∧ 0 ≤ uUnder₀ x ∧ 0 ≤ vUnder₀ x := fun x ↦
    ⟨mul_nonneg (by positivity) (hs₁_nn x), mul_nonneg (by positivity) (hs₂_nn x),
     by by_cases hx : x ∈ D.interior <;>
       [exact mul_nonneg hδ_pos.le (hφ₁ x hx).le; simp [uUnder₀, heig₁.2.1 x hx]],
     by by_cases hx : x ∈ D.interior <;>
       [exact mul_nonneg hδ_pos.le (hφ₂ x hx).le; simp [vUnder₀, heig₂.2.1 x hx]]⟩
  have hprof_bc : ∀ x ∉ D.interior,
      uBar₀ x = 0 ∧ vBar₀ x = 0 ∧ uUnder₀ x = 0 ∧ vUnder₀ x = 0 := fun x hx ↦ by
    simp [uBar₀, vBar₀, uUnder₀, vUnder₀, hs₁_sol.1 x hx, hs₂_sol.1 x hx,
      heig₁.2.1 x hx, heig₂.2.1 x hx]
  have hineq_uBar₀ : ∀ x ∈ D.interior,
      uBar₀ x * (p.a₁ - p.b₁ * uBar₀ x - p.c₁ * vUnder₀ x) ≤
        parabolicBoundaryVal D 0 0 uBar₀ x := fun x hx ↦ by
    rw [parabolicBoundaryVal_apply]
    have hlap : interiorLaplacian D 0 uBar₀ x =
        -((1 + ε) * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) s₁ x) := by
      rw [interiorLaplacian_def]
      change -WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) ((1 + ε) • s₁) x = _
      rw [WeightedGraph.measureLaplacian_smul]
    have heq := hs₁_sol.2 x hx
    have hpar : 0 - D.diff 0 * interiorLaplacian D 0 uBar₀ x =
        (1 + ε) * (s₁ x * (p.a₁ - p.b₁ * s₁ x)) := by
      rw [hlap]; calc 0 - D.diff 0 * -((1 + ε) * _)
        _ = (1 + ε) * (D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) s₁ x) := by
            ring
        _ = (1 + ε) * (s₁ x * (p.a₁ - p.b₁ * s₁ x)) := by rw [heq]
    rw [hpar]; have hs1 := (hs₁_pos x hx).le; have hvu := (hprof_nn x).2.2.2
    dsimp only [uBar₀]
    have h_ineq : p.a₁ - p.b₁ * ((1 + ε) * s₁ x) - p.c₁ * vUnder₀ x ≤ p.a₁ - p.b₁ * s₁ x := by
      have h1 : p.b₁ * s₁ x ≤ p.b₁ * ((1 + ε) * s₁ x) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs1 (by linarith)) p.hb₁.le
      have h2 : 0 ≤ p.c₁ * vUnder₀ x := mul_nonneg p.hc₁.le hvu
      linarith
    exact (mul_le_mul_of_nonneg_left h_ineq (mul_nonneg (by linarith) hs1)).trans_eq (by ring)
  have hineq_vUnder₀ : ∀ x ∈ D.interior,
      parabolicBoundaryVal D 1 0 vUnder₀ x ≤
        vUnder₀ x * (p.a₂ - p.b₂ * uBar₀ x - p.c₂ * vUnder₀ x) := fun x hx ↦ by
    rw [parabolicBoundaryVal_apply]
    have hlap : interiorLaplacian D 1 vUnder₀ x =
        -(δ * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) φ₂ x) := by
      rw [interiorLaplacian_def]
      change -WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) (δ • φ₂) x = _
      rw [WeightedGraph.measureLaplacian_smul]
    have hpar : 0 - D.diff 1 * interiorLaplacian D 1 vUnder₀ x =
        (lam₀₂ * D.diff 1) * vUnder₀ x := by
      rw [hlap]
      calc 0 - D.diff 1 * -(δ * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) φ₂ x)
        _ = D.diff 1 * δ * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) φ₂ x := by ring
        _ = (lam₀₂ * D.diff 1) * (δ * φ₂ x) := by rw [heig₂.2.2 x hx]; ring
    rw [hpar]
    have huB : uBar₀ x ≤ (1 + ε) * (p.a₁ / p.b₁) := mul_le_mul_of_nonneg_left
      (WeightedGraph.isDirichletLogisticSol_le_div (D.isWeight 0) (D.meas_pos 0)
        (D.diff_pos 0).le p.ha₁.le p.hb₁ hs₁_nn hs₁_sol x) (by positivity)
    have hvU : vUnder₀ x ≤ E := (hδ_le x hx).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcE : p.c₂ * E = p.a₂ - lam₀₂ * D.diff 1 - (1 + ε) * (p.a₁ / p.b₁) * p.b₂ := by
      dsimp only [E]; field_simp [p.hc₂.ne']
    have hmul_u : p.b₂ * uBar₀ x ≤ p.b₂ * ((1 + ε) * (p.a₁ / p.b₁)) :=
      mul_le_mul_of_nonneg_left huB p.hb₂.le
    have hmul_v : p.c₂ * vUnder₀ x ≤ p.c₂ * E := mul_le_mul_of_nonneg_left hvU p.hc₂.le
    have h_ineq : lam₀₂ * D.diff 1 ≤ p.a₂ - p.b₂ * uBar₀ x - p.c₂ * vUnder₀ x := by
      linarith [show p.b₂ * ((1 + ε) * (p.a₁ / p.b₁)) = (1 + ε) * (p.a₁ / p.b₁) * p.b₂ by ring]
    exact (mul_le_mul_of_nonneg_right h_ineq (hprof_nn x).2.2.2).trans_eq (mul_comm _ _)
  have hineq_uUnder₀ : ∀ x ∈ D.interior,
      parabolicBoundaryVal D 0 0 uUnder₀ x ≤
        uUnder₀ x * (p.a₁ - p.b₁ * uUnder₀ x - p.c₁ * vBar₀ x) := fun x hx ↦ by
    rw [parabolicBoundaryVal_apply]
    have hlap : interiorLaplacian D 0 uUnder₀ x =
        -(δ * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x) := by
      rw [interiorLaplacian_def]
      change -WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) (δ • φ₁) x = _
      rw [WeightedGraph.measureLaplacian_smul]
    have hpar : 0 - D.diff 0 * interiorLaplacian D 0 uUnder₀ x =
        (lam₀₁ * D.diff 0) * uUnder₀ x := by
      rw [hlap]
      calc 0 - D.diff 0 * -(δ * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x)
        _ = D.diff 0 * δ * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x := by ring
        _ = (lam₀₁ * D.diff 0) * (δ * φ₁ x) := by rw [heig₁.2.2 x hx]; ring
    rw [hpar]
    have hvB : vBar₀ x ≤ (1 + ε) * (p.a₂ / p.c₂) := mul_le_mul_of_nonneg_left
      (WeightedGraph.isDirichletLogisticSol_le_div (D.isWeight 1) (D.meas_pos 1)
        (D.diff_pos 1).le p.ha₂.le p.hc₂ hs₂_nn hs₂_sol x) (by positivity)
    have huU : uUnder₀ x ≤ F := (hδ_le x hx).1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbF : p.b₁ * F = p.a₁ - lam₀₁ * D.diff 0 - (1 + ε) * (p.a₂ / p.c₂) * p.c₁ := by
      dsimp only [F]; field_simp [p.hb₁.ne']
    have hmul_v : p.c₁ * vBar₀ x ≤ p.c₁ * ((1 + ε) * (p.a₂ / p.c₂)) :=
      mul_le_mul_of_nonneg_left hvB p.hc₁.le
    have hmul_u : p.b₁ * uUnder₀ x ≤ p.b₁ * F := mul_le_mul_of_nonneg_left huU p.hb₁.le
    have h_ineq : lam₀₁ * D.diff 0 ≤ p.a₁ - p.b₁ * uUnder₀ x - p.c₁ * vBar₀ x := by
      linarith [show p.c₁ * ((1 + ε) * (p.a₂ / p.c₂)) = (1 + ε) * (p.a₂ / p.c₂) * p.c₁ by ring]
    exact (mul_le_mul_of_nonneg_right h_ineq (hprof_nn x).2.2.1).trans_eq (mul_comm _ _)
  have hineq_vBar₀ : ∀ x ∈ D.interior,
      vBar₀ x * (p.a₂ - p.b₂ * uUnder₀ x - p.c₂ * vBar₀ x) ≤
        parabolicBoundaryVal D 1 0 vBar₀ x := fun x hx ↦ by
    rw [parabolicBoundaryVal_apply]
    have hlap : interiorLaplacian D 1 vBar₀ x =
        -((1 + ε) * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) s₂ x) := by
      rw [interiorLaplacian_def]
      change -WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) ((1 + ε) • s₂) x = _
      rw [WeightedGraph.measureLaplacian_smul]
    have heq := hs₂_sol.2 x hx
    have hpar : 0 - D.diff 1 * interiorLaplacian D 1 vBar₀ x =
        (1 + ε) * (s₂ x * (p.a₂ - p.c₂ * s₂ x)) := by
      rw [hlap]; calc 0 - D.diff 1 * -((1 + ε) * _)
        _ = (1 + ε) * (D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) s₂ x) := by
            ring
        _ = (1 + ε) * (s₂ x * (p.a₂ - p.c₂ * s₂ x)) := by rw [heq]
    rw [hpar]; have hs2 := (hs₂_pos x hx).le; have huu := (hprof_nn x).2.2.1
    dsimp only [vBar₀]
    have h_ineq : p.a₂ - p.b₂ * uUnder₀ x - p.c₂ * ((1 + ε) * s₂ x) ≤ p.a₂ - p.c₂ * s₂ x := by
      have h1 : p.c₂ * s₂ x ≤ p.c₂ * ((1 + ε) * s₂ x) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs2 (by linarith)) p.hc₂.le
      have h2 : 0 ≤ p.b₂ * uUnder₀ x := mul_nonneg p.hb₂.le huu
      linarith
    exact (mul_le_mul_of_nonneg_left h_ineq (mul_nonneg (by linarith) hs2)).trans_eq (by ring)
  obtain ⟨uHat, vUnder, hsol1, hnn1, ⟨_, Mv1, _, _, hbd1⟩, _⟩ :=
    existsUnique_lvBoundarySol D .dirichlet (Or.inr rfl) p
      (fun x ↦ (hprof_nn x).1) (fun x ↦ (hprof_nn x).2.2.2)
      (fun x hx ↦ ⟨by simp [boundaryOp_dirichlet, (hprof_bc x hx).1],
        by simp [boundaryOp_dirichlet, (hprof_bc x hx).2.2.2]⟩)
  obtain ⟨uUnder, vHat, hsol2, hnn2, ⟨Mu2, _, _, _, hbd2⟩, _⟩ :=
    existsUnique_lvBoundarySol D .dirichlet (Or.inr rfl) p
      (fun x ↦ (hprof_nn x).2.2.1) (fun x ↦ (hprof_nn x).2.1)
      (fun x hx ↦ ⟨by simp [boundaryOp_dirichlet, (hprof_bc x hx).2.2.1],
        by simp [boundaryOp_dirichlet, (hprof_bc x hx).2.1]⟩)
  have h1_init : ∀ x : W, ∀ t ≥ 0, uHat x t ≤ uBar₀ x ∧ vUnder₀ x ≤ vUnder x t :=
    lv_dirichlet_coupled_cmp D p
      (fun x t ht ↦ ⟨(hprof_nn x).1, (hnn1 x t ht).1, (hnn1 x t ht).2, (hprof_nn x).2.2.2⟩)
      (isTimeC1Ici_const_fn _ uBar₀) hsol1.1 hsol1.2.1 (isTimeC1Ici_const_fn _ vUnder₀)
      ⟨fun _ _ ↦ 0, fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ uHat z τ) y +
          uHat y τ * (p.a₁ - p.b₁ * uHat y τ - p.c₁ * vUnder y τ),
        fun y hy τ hτ ↦ ⟨hasDerivAt_const _ _, (hsol1.2.2.1 y hy τ (mem_Ioi.mpr hτ)).1,
          hineq_uBar₀ y hy, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
      ⟨fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ vUnder z τ) y +
          vUnder y τ * (p.a₂ - p.b₂ * uHat y τ - p.c₂ * vUnder y τ), fun _ _ ↦ 0,
        fun y hy τ hτ ↦ ⟨(hsol1.2.2.1 y hy τ (mem_Ioi.mpr hτ)).2, hasDerivAt_const _ _,
          by rw [parabolicBoundaryVal_apply]; linarith, hineq_vUnder₀ y hy⟩⟩
      (fun z hz τ hτ ↦ ⟨(by simpa [boundaryOp_dirichlet] using
          (hsol1.2.2.2.1 z hz τ (mem_Ici.mpr hτ)).1 : uHat z τ = 0).le,
        (hprof_nn z).1, (hprof_bc z hz).2.2.2.le,
        (by simpa [boundaryOp_dirichlet] using
          (hsol1.2.2.2.1 z hz τ (mem_Ici.mpr hτ)).2 : vUnder z τ = 0).ge⟩)
      (fun x ↦ ⟨by rw [(hsol1.2.2.2.2 x).1], by rw [(hsol1.2.2.2.2 x).2]⟩)
  have h2_init : ∀ x : W, ∀ t ≥ 0, uUnder₀ x ≤ uUnder x t ∧ vHat x t ≤ vBar₀ x :=
    lv_dirichlet_coupled_cmp D p
      (fun x t ht ↦ ⟨(hnn2 x t ht).1, (hprof_nn x).2.2.1, (hprof_nn x).2.1, (hnn2 x t ht).2⟩)
      hsol2.1 (isTimeC1Ici_const_fn _ uUnder₀) (isTimeC1Ici_const_fn _ vBar₀) hsol2.2.1
      ⟨fun y τ ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ uUnder z τ) y +
          uUnder y τ * (p.a₁ - p.b₁ * uUnder y τ - p.c₁ * vHat y τ), fun _ _ ↦ 0,
        fun y hy τ hτ ↦ ⟨(hsol2.2.2.1 y hy τ (mem_Ioi.mpr hτ)).1, hasDerivAt_const _ _,
          by rw [parabolicBoundaryVal_apply]; linarith, hineq_uUnder₀ y hy⟩⟩
      ⟨fun _ _ ↦ 0, fun y τ ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ vHat z τ) y +
          vHat y τ * (p.a₂ - p.b₂ * uUnder y τ - p.c₂ * vHat y τ),
        fun y hy τ hτ ↦ ⟨hasDerivAt_const _ _, (hsol2.2.2.1 y hy τ (mem_Ioi.mpr hτ)).2,
          hineq_vBar₀ y hy, by rw [parabolicBoundaryVal_apply]; linarith⟩⟩
      (fun z hz τ hτ ↦ ⟨(hprof_bc z hz).2.2.1.le,
        (by simpa [boundaryOp_dirichlet] using
          (hsol2.2.2.2.1 z hz τ (mem_Ici.mpr hτ)).1 : uUnder z τ = 0).ge,
        (by simpa [boundaryOp_dirichlet] using
          (hsol2.2.2.2.1 z hz τ (mem_Ici.mpr hτ)).2 : vHat z τ = 0).le,
        (hprof_nn z).2.1⟩)
      (fun x ↦ ⟨by rw [(hsol2.2.2.2.2 x).1], by rw [(hsol2.2.2.2.2 x).2]⟩)
  have h1_mono : ∀ {h : ℝ}, 0 ≤ h → ∀ x : W, ∀ t ≥ 0,
      uHat x (t + h) ≤ uHat x t ∧ vUnder x t ≤ vUnder x (t + h) := by
    intro h hh
    have hcmp := lv_dirichlet_sol_pair_cmp D p (isLVBoundarySol_shift D p hh hsol1) hsol1
      (fun y τ hτ ↦ hnn1 y (h + τ) (by linarith)) hnn1
      (fun y ↦ ⟨by simpa [(hsol1.2.2.2.2 y).1] using (h1_init y h hh).1,
        by simpa [(hsol1.2.2.2.2 y).2] using (h1_init y h hh).2⟩)
    exact fun x t ht ↦ by simpa [add_comm] using hcmp x t ht
  have h2_mono : ∀ {h : ℝ}, 0 ≤ h → ∀ x : W, ∀ t ≥ 0,
      uUnder x t ≤ uUnder x (t + h) ∧ vHat x (t + h) ≤ vHat x t := by
    intro h hh
    have hcmp := lv_dirichlet_sol_pair_cmp D p hsol2 (isLVBoundarySol_shift D p hh hsol2)
      hnn2 (fun y τ hτ ↦ hnn2 y (h + τ) (by linarith))
      (fun y ↦ ⟨by simpa [(hsol2.2.2.2.2 y).1] using (h2_init y h hh).1,
        by simpa [(hsol2.2.2.2.2 y).2] using (h2_init y h hh).2⟩)
    exact fun x t ht ↦ by simpa [add_comm] using hcmp x t ht
  have htrap_low : ∀ x : W, ∀ τ ≥ 0, uUnder x τ ≤ u x (T₂ + τ) ∧ vUnder x τ ≤ v x (T₂ + τ) := by
    have hsh := isLVBoundarySol_shift D p hT₂_pos.le hsol
    have hcmp := lv_dirichlet_sol_pair_cmp D p hsol2 hsh hnn2
      (fun y τ hτ ↦ hnn y (T₂ + τ) (by linarith))
      (fun y ↦ ⟨(hinit_ord y).1, (hinit_ord y).2.2.2⟩)
    have hcmp' := lv_dirichlet_sol_pair_cmp D p hsh hsol1
      (fun y τ hτ ↦ hnn y (T₂ + τ) (by linarith)) hnn1
      (fun y ↦ ⟨(hinit_ord y).2.1, (hinit_ord y).2.2.1⟩)
    exact fun x τ hτ ↦ ⟨(hcmp x τ hτ).1, (hcmp' x τ hτ).2⟩
  have htrap_high : ∀ x : W, ∀ τ ≥ 0, u x (T₂ + τ) ≤ uHat x τ ∧ v x (T₂ + τ) ≤ vHat x τ := by
    have hsh := isLVBoundarySol_shift D p hT₂_pos.le hsol
    have hcmp1 := lv_dirichlet_sol_pair_cmp D p hsh hsol1
      (fun y τ hτ ↦ hnn y (T₂ + τ) (by linarith)) hnn1
      (fun y ↦ ⟨(hinit_ord y).2.1, (hinit_ord y).2.2.1⟩)
    have hcmp2 := lv_dirichlet_sol_pair_cmp D p hsol2 hsh hnn2
      (fun y τ hτ ↦ hnn y (T₂ + τ) (by linarith))
      (fun y ↦ ⟨(hinit_ord y).1, (hinit_ord y).2.2.2⟩)
    exact fun x τ hτ ↦ ⟨(hcmp1 x τ hτ).1, (hcmp2 x τ hτ).2⟩
  let sBar : W → ℝ := fun x ↦ ⨅ t : Ici (0 : ℝ), uHat x t
  let rUnder : W → ℝ := fun x ↦ ⨆ t : Ici (0 : ℝ), vUnder x t
  let sUnder : W → ℝ := fun x ↦ ⨆ t : Ici (0 : ℝ), uUnder x t
  let rBar : W → ℝ := fun x ↦ ⨅ t : Ici (0 : ℝ), vHat x t
  have hsBar_lim : ∀ x : W, Tendsto (uHat x) atTop (𝓝 (sBar x)) := fun x ↦
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici
      (fun t₁ ht₁ t₂ ht₂ hle ↦ by
        have h := (h1_mono (sub_nonneg.mpr hle) x t₁ (mem_Ici.mp ht₁)).1
        simpa [add_sub_cancel] using h)
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hnn1 x t (mem_Ici.mp ht)).1⟩
  have hrUnder_lim : ∀ x : W, Tendsto (vUnder x) atTop (𝓝 (rUnder x)) := fun x ↦
    TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici
      (fun t₁ ht₁ t₂ ht₂ hle ↦ by
        have h := (h1_mono (sub_nonneg.mpr hle) x t₁ (mem_Ici.mp ht₁)).2
        simpa [add_sub_cancel] using h)
      ⟨Mv1, by rintro _ ⟨t, ht, rfl⟩; exact (hbd1 x t (mem_Ici.mp ht)).2⟩
  have hsUnder_lim : ∀ x : W, Tendsto (uUnder x) atTop (𝓝 (sUnder x)) := fun x ↦
    TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici
      (fun t₁ ht₁ t₂ ht₂ hle ↦ by
        have h := (h2_mono (sub_nonneg.mpr hle) x t₁ (mem_Ici.mp ht₁)).1
        simpa [add_sub_cancel] using h)
      ⟨Mu2, by rintro _ ⟨t, ht, rfl⟩; exact (hbd2 x t (mem_Ici.mp ht)).1⟩
  have hrBar_lim : ∀ x : W, Tendsto (vHat x) atTop (𝓝 (rBar x)) := fun x ↦
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici
      (fun t₁ ht₁ t₂ ht₂ hle ↦ by
        have h := (h2_mono (sub_nonneg.mpr hle) x t₁ (mem_Ici.mp ht₁)).2
        simpa [add_sub_cancel] using h)
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hnn2 x t (mem_Ici.mp ht)).2⟩
  have hss1 := isLVBoundarySteadyState_of_tendsto D p hsol1 hsBar_lim hrUnder_lim
  have hss2 := isLVBoundarySteadyState_of_tendsto D p hsol2 hsUnder_lim hrBar_lim
  refine ⟨sBar, rUnder, sUnder, rBar, hss1, hss2, fun x hx ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun x hx ↦ ⟨(hss2.2 x hx).1, (hss1.2 x hx).1, (hss1.2 x hx).2, (hss2.2 x hx).2⟩, fun x ↦ ?_⟩
  · have h0 : uUnder x 0 ≤ sUnder x := le_of_tendsto_of_tendsto tendsto_const_nhds (hsUnder_lim x)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ by simpa using (h2_mono ht x 0 le_rfl).1⟩)
    rw [(hsol2.2.2.2.2 x).1] at h0; exact lt_of_lt_of_le (mul_pos hδ_pos (hφ₁ x hx)) h0
  · refine le_of_tendsto_of_tendsto (hsUnder_lim x) (hsBar_lim x) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (htrap_low x t ht).1.trans (htrap_high x t ht).1
  · have h0 : vUnder x 0 ≤ rUnder x := le_of_tendsto_of_tendsto tendsto_const_nhds (hrUnder_lim x)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ by simpa using (h1_mono ht x 0 le_rfl).2⟩)
    rw [(hsol1.2.2.2.2 x).2] at h0; exact lt_of_lt_of_le (mul_pos hδ_pos (hφ₂ x hx)) h0
  · refine le_of_tendsto_of_tendsto (hrUnder_lim x) (hrBar_lim x) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (htrap_low x t ht).2.trans (htrap_high x t ht).2
  · obtain ⟨hu_lo, hu_hi⟩ := liminf_limsup_of_sandwich
      (fun τ hτ ↦ (htrap_low x τ hτ).1) (fun τ hτ ↦ (htrap_high x τ hτ).1)
      (hsUnder_lim x) (hsBar_lim x)
    obtain ⟨hv_lo, hv_hi⟩ := liminf_limsup_of_sandwich
      (fun τ hτ ↦ (htrap_low x τ hτ).2) (fun τ hτ ↦ (htrap_high x τ hτ).2)
      (hrUnder_lim x) (hrBar_lim x)
    exact ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩

private lemma dirichlet_coexistence_unique_of_equal_op (D : BoundaryGraphData W 2) (p : LVParams)
    {lam₀₁ lam₀₂ : ℝ} {φ₁ φ₂ : W → ℝ}
    (heig₁ : WeightedGraph.IsDirichletEigenpair (D.weight 0) (D.meas 0) D.interior lam₀₁ φ₁)
    (hφ₁ : ∀ x ∈ D.interior, 0 < φ₁ x)
    (heig₂ : WeightedGraph.IsDirichletEigenpair (D.weight 1) (D.meas 1) D.interior lam₀₂ φ₂)
    (hφ₂ : ∀ x ∈ D.interior, 0 < φ₂ x)
    {sBar rUnder sUnder rBar : W → ℝ}
    (hss1 : IsLVBoundarySteadyState D .dirichlet p sBar rUnder)
    (hss2 : IsLVBoundarySteadyState D .dirichlet p sUnder rBar)
    (hord : ∀ x ∈ D.interior, 0 < sUnder x ∧ sUnder x ≤ sBar x ∧ 0 < rUnder x ∧ rUnder x ≤ rBar x)
    (hout : ∀ x ∉ D.interior, sUnder x = 0 ∧ sBar x = 0 ∧ rUnder x = 0 ∧ rBar x = 0)
    (hw_eq : D.weight 0 = D.weight 1) (hm_eq : D.meas 0 = D.meas 1)
    (htj : ∀ x ∈ D.interior,
      p.a₁ - lam₀₁ * D.diff 0 < 2 * p.b₁ * sUnder x ∧
      p.a₂ - lam₀₂ * D.diff 1 < 2 * p.c₂ * rUnder x) :
    sBar = sUnder ∧ rBar = rUnder := by
  obtain ⟨x_any, hx_any⟩ := D.interior_nonempty
  have hlam_eq : lam₀₁ = lam₀₂ := by
    have hgreen := WeightedGraph.sum_mul_measureLaplacian_eq_symm (D.isWeight 0).symm
      (fun x ↦ (D.meas_pos 0 x).ne') D.interior heig₂.2.1 heig₁.2.1
    have hlhs : ∑ x ∈ D.interior, D.meas 0 x * φ₂ x *
        WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x =
        lam₀₁ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * φ₂ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [heig₁.2.2 x hx]; ring
    have hrhs : ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
        WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₂ x =
        lam₀₂ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * φ₂ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have he2 : WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₂ x = lam₀₂ * φ₂ x := by
        rw [hw_eq, hm_eq]; exact heig₂.2.2 x hx
      rw [he2]; ring
    have hsum_pos : 0 < ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * φ₂ x :=
      Finset.sum_pos' (fun x hx ↦
          mul_nonneg (mul_nonneg (D.meas_pos 0 x).le (hφ₁ x hx).le) (hφ₂ x hx).le)
        ⟨x_any, hx_any,
          mul_pos (mul_pos (D.meas_pos 0 x_any) (hφ₁ x_any hx_any)) (hφ₂ x_any hx_any)⟩
    have hprod : lam₀₁ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * φ₂ x =
        lam₀₂ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * φ₂ x := by
      rw [← hlhs, ← hrhs, hgreen]
    exact mul_right_cancel₀ hsum_pos.ne' hprod
  let S : W → ℝ := fun x ↦ sBar x - sUnder x
  let R : W → ℝ := fun x ↦ rBar x - rUnder x
  have hS_out : ∀ x ∉ D.interior, S x = 0 := fun x hx ↦ by
    simp [S, (hout x hx).1, (hout x hx).2.1]
  have hR_out : ∀ x ∉ D.interior, R x = 0 := fun x hx ↦ by
    simp [R, (hout x hx).2.2.1, (hout x hx).2.2.2]
  have hgreenS := WeightedGraph.sum_mul_measureLaplacian_eq_symm (D.isWeight 0).symm
    (fun x ↦ (D.meas_pos 0 x).ne') D.interior hS_out heig₁.2.1
  have hgreenR := WeightedGraph.sum_mul_measureLaplacian_eq_symm (D.isWeight 0).symm
    (fun x ↦ (D.meas_pos 0 x).ne') D.interior hR_out heig₁.2.1
  have hsumS : ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
      (D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) S x) =
      ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * (lam₀₁ * D.diff 0 * S x) := by
    have hpull : ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
        (D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) S x) =
        D.diff 0 * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
          WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) S x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, ← hgreenS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have he1 := heig₁.2.2 x hx
    calc D.diff 0 * (D.meas 0 x * S x *
          WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x)
      _ = D.diff 0 * D.meas 0 x * S x *
            WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x := by ring
      _ = D.diff 0 * D.meas 0 x * S x * (lam₀₁ * φ₁ x) := by rw [he1]
      _ = D.meas 0 x * φ₁ x * (lam₀₁ * D.diff 0 * S x) := by ring
  have hsumR : ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
      (D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) R x) =
      ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * (lam₀₂ * D.diff 1 * R x) := by
    have hpull : ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
        (D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) R x) =
        D.diff 1 * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
          WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) R x := by
      rw [hw_eq, hm_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, ← hgreenR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have he1 := heig₁.2.2 x hx
    calc D.diff 1 * (D.meas 0 x * R x *
          WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x)
      _ = D.diff 1 * D.meas 0 x * R x *
            WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) φ₁ x := by ring
      _ = D.diff 1 * D.meas 0 x * R x * (lam₀₁ * φ₁ x) := by rw [he1]
      _ = D.meas 0 x * φ₁ x * (lam₀₂ * D.diff 1 * R x) := by rw [← hlam_eq]; ring
  have hlinS : ∀ x ∈ D.interior,
      D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) S x =
        (p.a₁ - p.b₁ * (sBar x + sUnder x) - p.c₁ * rUnder x) * S x + p.c₁ * sUnder x * R x := by
    intro x hx
    have hlap : WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) S x =
        WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sBar x -
        WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sUnder x := by
      change WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) (sBar - sUnder) x = _
      exact WeightedGraph.measureLaplacian_sub_of_finite (D.weight 0) (D.meas 0) sBar sUnder x
    have he1 := (hss1.1 x hx).1; have he2 := (hss2.1 x hx).1
    rw [interiorLaplacian_def] at he1 he2
    rw [hlap]; calc D.diff 0 * (WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sBar x -
          WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sUnder x)
      _ = (D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sBar x) -
            (D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sUnder x) := by ring
      _ = sBar x * (p.a₁ - p.b₁ * sBar x - p.c₁ * rUnder x) -
            sUnder x * (p.a₁ - p.b₁ * sUnder x - p.c₁ * rBar x) := by
          rw [show D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sBar x =
            -D.diff 0 * -WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sBar x by ring,
            show D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sUnder x =
            -D.diff 0 * -WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) sUnder x by ring,
            he1, he2]
      _ = (p.a₁ - p.b₁ * (sBar x + sUnder x) - p.c₁ * rUnder x) * S x +
            p.c₁ * sUnder x * R x := by dsimp only [S, R]; ring
  have hlinR : ∀ x ∈ D.interior,
      D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) R x =
        (p.a₂ - p.c₂ * (rBar x + rUnder x) - p.b₂ * sUnder x) * R x + p.b₂ * rUnder x * S x := by
    intro x hx
    have hlap : WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) R x =
        WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rBar x -
        WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rUnder x := by
      change WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) (rBar - rUnder) x = _
      exact WeightedGraph.measureLaplacian_sub_of_finite (D.weight 1) (D.meas 1) rBar rUnder x
    have he1 := (hss1.1 x hx).2; have he2 := (hss2.1 x hx).2
    rw [interiorLaplacian_def] at he1 he2
    rw [hlap]; calc D.diff 1 * (WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rBar x -
          WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rUnder x)
      _ = (D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rBar x) -
            (D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rUnder x) := by ring
      _ = rBar x * (p.a₂ - p.b₂ * sUnder x - p.c₂ * rBar x) -
            rUnder x * (p.a₂ - p.b₂ * sBar x - p.c₂ * rUnder x) := by
          rw [show D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rBar x =
            -D.diff 1 * -WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rBar x by ring,
            show D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rUnder x =
            -D.diff 1 * -WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) rUnder x by ring,
            he1, he2]
      _ = (p.a₂ - p.c₂ * (rBar x + rUnder x) - p.b₂ * sUnder x) * R x +
            p.b₂ * rUnder x * S x := by dsimp only [S, R]; ring
  have hcomb0 : ∑ x ∈ D.interior,
      (p.b₂ * D.meas 0 x * φ₁ x * (lam₀₁ * D.diff 0 - p.a₁ + p.b₁ * (sBar x + sUnder x)) * S x +
        p.c₁ * D.meas 0 x * φ₁ x * (lam₀₂ * D.diff 1 - p.a₂ + p.c₂ * (rBar x + rUnder x)) * R x) =
      0 := by
    have hsum_eq : ∑ x ∈ D.interior,
        (p.b₂ * D.meas 0 x * φ₁ x * (lam₀₁ * D.diff 0 - p.a₁ + p.b₁ * (sBar x + sUnder x)) * S x +
         p.c₁ * D.meas 0 x * φ₁ x * (lam₀₂ * D.diff 1 - p.a₂ + p.c₂ * (rBar x + rUnder x)) * R x) =
        (p.b₂ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * (lam₀₁ * D.diff 0 * S x) -
         p.b₂ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
           ((p.a₁ - p.b₁ * (sBar x + sUnder x) - p.c₁ * rUnder x) * S x +
             p.c₁ * sUnder x * R x)) +
        (p.c₁ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x * (lam₀₂ * D.diff 1 * R x) -
         p.c₁ * ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
           ((p.a₂ - p.c₂ * (rBar x + rUnder x) - p.b₂ * sUnder x) * R x +
             p.b₂ * rUnder x * S x)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, ← hsumS, ← hsumR]
    have hs1 : ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
        (D.diff 0 * WeightedGraph.measureLaplacian (D.weight 0) (D.meas 0) S x) =
        ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
          ((p.a₁ - p.b₁ * (sBar x + sUnder x) - p.c₁ * rUnder x) * S x +
            p.c₁ * sUnder x * R x) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hlinS x hx]
    have hs2 : ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
        (D.diff 1 * WeightedGraph.measureLaplacian (D.weight 1) (D.meas 1) R x) =
        ∑ x ∈ D.interior, D.meas 0 x * φ₁ x *
          ((p.a₂ - p.c₂ * (rBar x + rUnder x) - p.b₂ * sUnder x) * R x +
            p.b₂ * rUnder x * S x) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hlinR x hx]
    rw [hs1, hs2, sub_self, sub_self, add_zero]
  have hfacS : ∀ x ∈ D.interior,
      0 < p.b₂ * D.meas 0 x * φ₁ x * (lam₀₁ * D.diff 0 - p.a₁ + p.b₁ * (sBar x + sUnder x)) :=
      fun x hx ↦ by
    have := (htj x hx).1; have hμ := D.meas_pos 0 x; have hφ := hφ₁ x hx; have hb₂ := p.hb₂
    have h1 : 0 < lam₀₁ * D.diff 0 - p.a₁ + p.b₁ * (sBar x + sUnder x) := by
      nlinarith [p.hb₁, (hord x hx).2.1]
    positivity
  have hfacR : ∀ x ∈ D.interior,
      0 < p.c₁ * D.meas 0 x * φ₁ x * (lam₀₂ * D.diff 1 - p.a₂ + p.c₂ * (rBar x + rUnder x)) :=
      fun x hx ↦ by
    have := (htj x hx).2; have hμ := D.meas_pos 0 x; have hφ := hφ₁ x hx; have hc₁ := p.hc₁
    have h2 : 0 < lam₀₂ * D.diff 1 - p.a₂ + p.c₂ * (rBar x + rUnder x) := by
      nlinarith [p.hc₂, (hord x hx).2.2.2]
    positivity
  have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    add_nonneg (mul_nonneg (hfacS x hx).le (sub_nonneg.mpr (hord x hx).2.1))
      (mul_nonneg (hfacR x hx).le (sub_nonneg.mpr (hord x hx).2.2.2))).mp hcomb0
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · by_cases hx : x ∈ D.interior
    · have ht1 : p.b₂ * D.meas 0 x * φ₁ x *
          (lam₀₁ * D.diff 0 - p.a₁ + p.b₁ * (sBar x + sUnder x)) * (sBar x - sUnder x) = 0 := by
        linarith [hzero_all x hx,
          mul_nonneg (hfacS x hx).le (sub_nonneg.mpr (hord x hx).2.1),
          mul_nonneg (hfacR x hx).le (sub_nonneg.mpr (hord x hx).2.2.2)]
      linarith [(mul_eq_zero.mp ht1).resolve_left (hfacS x hx).ne']
    · rw [(hout x hx).2.1, (hout x hx).1]
  · by_cases hx : x ∈ D.interior
    · have ht2 : p.c₁ * D.meas 0 x * φ₁ x *
          (lam₀₂ * D.diff 1 - p.a₂ + p.c₂ * (rBar x + rUnder x)) * (rBar x - rUnder x) = 0 := by
        linarith [hzero_all x hx,
          mul_nonneg (hfacS x hx).le (sub_nonneg.mpr (hord x hx).2.1),
          mul_nonneg (hfacR x hx).le (sub_nonneg.mpr (hord x hx).2.2.2)]
      linarith [(mul_eq_zero.mp ht2).resolve_left (hfacR x hx).ne']
    · rw [(hout x hx).2.2.2, (hout x hx).2.2.1]

end Helpers

/-! ### Main Dirichlet Long-Time Asymptotic Theorems (Section 4.3 & Theorem 1.3) -/

section MainTheorems

variable {W : Type*} [Fintype W]

/-- **Global extinction under Dirichlet boundary conditions (`Theorem \ref{Th}`)**:
if `a₁ ≤ λ₀₁ d₁`, then `u(x, t) → 0` as `t → ∞` for every `x ∈ \bar{Ω}`; if `a₂ ≤ λ₀₂ d₂`, then
`v(x, t) → 0` as `t → ∞` for every `x ∈ \bar{Ω}`. -/
theorem theorem_4_5_dirichlet_extinction
    (D : BoundaryGraphData W 2) (p : LVParams)
    {lam₀₁ lam₀₂ : ℝ} {φ₁ φ₂ : W → ℝ}
    (heig₁ : WeightedGraph.IsDirichletEigenpair (D.weight 0) (D.meas 0) D.interior lam₀₁ φ₁)
    (hφ₁ : ∀ x ∈ D.interior, 0 < φ₁ x)
    (heig₂ : WeightedGraph.IsDirichletEigenpair (D.weight 1) (D.meas 1) D.interior lam₀₂ φ₂)
    (hφ₂ : ∀ x ∈ D.interior, 0 < φ₂ x)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0) (hv₀_bc : ∀ x ∉ D.interior, v₀ x = 0) :
    (p.a₁ ≤ lam₀₁ * D.diff 0 → ∀ x : W, Tendsto (u x) atTop (𝓝 0)) ∧
    (p.a₂ ≤ lam₀₂ * D.diff 1 → ∀ x : W, Tendsto (v x) atTop (𝓝 0)) := by
  have hnn := lvBoundarySol_nonneg D .dirichlet p hsol hu₀_nn hv₀_nn
  refine ⟨fun hale₁ x ↦ ?_, fun hale₂ x ↦ ?_⟩
  · obtain ⟨U, hU, hU_nn, _, _⟩ :=
      existsUnique_dirichletLogisticParabolicSol D 0 p.ha₁ p.hb₁ hu₀_nn hu₀_bc
    have hU_lim := tendsto_dirichletLogistic_zero_of_le D 0 heig₁ hφ₁ p.ha₁ hale₁ p.hb₁
      hu₀_nn hu₀_bc hU hU_nn x
    have hu_le := lv_dirichlet_le_logistic_u D p hsol hnn hU hU_nn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hnn x t ht).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hu_le x t ht
  · obtain ⟨V, hV, hV_nn, _, _⟩ :=
      existsUnique_dirichletLogisticParabolicSol D 1 p.ha₂ p.hc₂ hv₀_nn hv₀_bc
    have hV_lim := tendsto_dirichletLogistic_zero_of_le D 1 heig₂ hφ₂ p.ha₂ hale₂ p.hc₂
      hv₀_nn hv₀_bc hV hV_nn x
    have hv_le : ∀ y : W, ∀ t ≥ 0, v y t ≤ V y t := by
      obtain ⟨hV_reg, hV_pde, hV_bc, hV_0⟩ := isDirichletLogisticParabolicSol_iff.mp hV
      have hV' : IsDirichletLogisticParabolicSol (swapBoundaryGraph D) 0
          (swapLVParams p).a₁ (swapLVParams p).b₁ v₀ V :=
        isDirichletLogisticParabolicSol_iff.mpr ⟨hV_reg,
          fun y hy t ht ↦ hV_pde y hy t ht,
          fun y hy t ht ↦ hV_bc y hy t ht, hV_0⟩
      exact lv_dirichlet_le_logistic_u (swapBoundaryGraph D) (swapLVParams p)
        (isLVBoundarySol_swap D p hsol) (fun y t ht ↦ ⟨(hnn y t ht).2, (hnn y t ht).1⟩) hV' hV_nn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hnn x t ht).2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hv_le x t ht

/-- **Semitrivial competitive exclusion under Dirichlet boundary conditions (Section 4.3)**:
if `a₁ > λ₀₁ d₁`, `a₂ ≤ λ₀₂ d₂`, and `u₀ ≢ 0`, then `(u(x, t), v(x, t)) → (s₁(x), 0)` as
`t → ∞`; symmetrically, if `a₁ ≤ λ₀₁ d₁`, `a₂ > λ₀₂ d₂`, and `v₀ ≢ 0`, then
`(u(x, t), v(x, t)) → (0, s₂(x))` as `t → ∞`. -/
theorem theorem_4_6_dirichlet_semitrivial
    (D : BoundaryGraphData W 2) (p : LVParams)
    {lam₀₁ lam₀₂ : ℝ} {φ₁ φ₂ : W → ℝ}
    (heig₁ : WeightedGraph.IsDirichletEigenpair (D.weight 0) (D.meas 0) D.interior lam₀₁ φ₁)
    (hφ₁ : ∀ x ∈ D.interior, 0 < φ₁ x)
    (heig₂ : WeightedGraph.IsDirichletEigenpair (D.weight 1) (D.meas 1) D.interior lam₀₂ φ₂)
    (hφ₂ : ∀ x ∈ D.interior, 0 < φ₂ x)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0) (hv₀_bc : ∀ x ∉ D.interior, v₀ x = 0) :
    (lam₀₁ * D.diff 0 < p.a₁ → p.a₂ ≤ lam₀₂ * D.diff 1 → (∃ x : W, u₀ x ≠ 0) →
      ∃ s₁ : W → ℝ,
        WeightedGraph.IsDirichletLogisticSol (D.weight 0) (D.meas 0) D.interior (D.diff 0)
          p.a₁ p.b₁ s₁ ∧
        (∀ x ∈ D.interior, 0 < s₁ x) ∧
        ∀ x : W, Tendsto (u x) atTop (𝓝 (s₁ x)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    (p.a₁ ≤ lam₀₁ * D.diff 0 → lam₀₂ * D.diff 1 < p.a₂ → (∃ x : W, v₀ x ≠ 0) →
      ∃ s₂ : W → ℝ,
        WeightedGraph.IsDirichletLogisticSol (D.weight 1) (D.meas 1) D.interior (D.diff 1)
          p.a₂ p.c₂ s₂ ∧
        (∀ x ∈ D.interior, 0 < s₂ x) ∧
        ∀ x : W, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (s₂ x))) := by
  have hnn := lvBoundarySol_nonneg D .dirichlet p hsol hu₀_nn hv₀_nn
  refine ⟨dirichlet_semitrivial_u_wins D p heig₁ hφ₁ heig₂ hφ₂ hsol hnn hu₀_nn hv₀_nn hu₀_bc hv₀_bc,
    fun hle₁ hgt₂ hv₀_nt ↦ ?_⟩
  obtain ⟨s₂, hs₂_sol, hs₂_pos, hlim⟩ := dirichlet_semitrivial_u_wins
    (swapBoundaryGraph D) (swapLVParams p) heig₂ hφ₂ heig₁ hφ₁
    (isLVBoundarySol_swap D p hsol)
    (fun x t ht ↦ ⟨(hnn x t ht).2, (hnn x t ht).1⟩)
    hv₀_nn hu₀_nn hv₀_bc hu₀_bc hgt₂ hle₁ hv₀_nt
  exact ⟨s₂, hs₂_sol, hs₂_pos, fun x ↦ ⟨(hlim x).2, (hlim x).1⟩⟩

/-- **Classification of long-time Dirichlet dynamics (`Theorem \ref{m1}`)**:
- **(i)** Competitive exclusion toward `(s₁, 0)` when `a₁ > λ₀₁ d₁`, `a₂ ≤ λ₀₂ d₂`, and `u₀ ≢ 0`.
- **(ii)** Competitive exclusion toward `(0, s₂)` when `a₁ ≤ λ₀₁ d₁`, `a₂ > λ₀₂ d₂`, and `v₀ ≢ 0`.
- **(iii)** Coexistence trapping rectangle `(sUnder, rUnder) ≤ (liminf, limsup) ≤ (sBar, rBar)`
  bounded by positive steady states `(sBar, rUnder)` and `(sUnder, rBar)` when `a₁ > λ₀₁ d₁`,
  `a₂ > λ₀₂ d₂`, `\eqref{k1}` holds, and `u₀, v₀ ≢ 0`; moreover, under `\eqref{d}` and
  `\eqref{tj}`, `(sBar, rUnder) = (sUnder, rBar)` and `(u(x, t), v(x, t))` converges to this
  unique positive coexistence steady state as `t → ∞`. -/
theorem theorem_1_3_dirichlet_dynamics
    (D : BoundaryGraphData W 2) (p : LVParams)
    {lam₀₁ lam₀₂ : ℝ} {φ₁ φ₂ : W → ℝ}
    (heig₁ : WeightedGraph.IsDirichletEigenpair (D.weight 0) (D.meas 0) D.interior lam₀₁ φ₁)
    (hφ₁ : ∀ x ∈ D.interior, 0 < φ₁ x)
    (heig₂ : WeightedGraph.IsDirichletEigenpair (D.weight 1) (D.meas 1) D.interior lam₀₂ φ₂)
    (hφ₂ : ∀ x ∈ D.interior, 0 < φ₂ x)
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .dirichlet p u₀ v₀ u v)
    (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hv₀_nn : ∀ x : W, 0 ≤ v₀ x)
    (hu₀_bc : ∀ x ∉ D.interior, u₀ x = 0) (hv₀_bc : ∀ x ∉ D.interior, v₀ x = 0) :
    (lam₀₁ * D.diff 0 < p.a₁ → p.a₂ ≤ lam₀₂ * D.diff 1 → (∃ x : W, u₀ x ≠ 0) →
      ∃ s₁ : W → ℝ,
        WeightedGraph.IsDirichletLogisticSol (D.weight 0) (D.meas 0) D.interior (D.diff 0)
          p.a₁ p.b₁ s₁ ∧
        (∀ x ∈ D.interior, 0 < s₁ x) ∧
        ∀ x : W, Tendsto (u x) atTop (𝓝 (s₁ x)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    (p.a₁ ≤ lam₀₁ * D.diff 0 → lam₀₂ * D.diff 1 < p.a₂ → (∃ x : W, v₀ x ≠ 0) →
      ∃ s₂ : W → ℝ,
        WeightedGraph.IsDirichletLogisticSol (D.weight 1) (D.meas 1) D.interior (D.diff 1)
          p.a₂ p.c₂ s₂ ∧
        (∀ x ∈ D.interior, 0 < s₂ x) ∧
        ∀ x : W, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (s₂ x))) ∧
    (lam₀₁ * D.diff 0 < p.a₁ → lam₀₂ * D.diff 1 < p.a₂ →
      (p.c₁ / p.c₂) * p.a₂ < p.a₁ - lam₀₁ * D.diff 0 →
      (p.b₂ / p.b₁) * p.a₁ < p.a₂ - lam₀₂ * D.diff 1 →
      (∃ x : W, u₀ x ≠ 0) → (∃ x : W, v₀ x ≠ 0) →
      ∃ sBar rUnder sUnder rBar : W → ℝ,
        IsLVBoundarySteadyState D .dirichlet p sBar rUnder ∧
        IsLVBoundarySteadyState D .dirichlet p sUnder rBar ∧
        (∀ x ∈ D.interior, 0 < sUnder x ∧ sUnder x ≤ sBar x ∧ 0 < rUnder x ∧ rUnder x ≤ rBar x) ∧
        (∀ x ∉ D.interior, sUnder x = 0 ∧ sBar x = 0 ∧ rUnder x = 0 ∧ rBar x = 0) ∧
        (∀ x : W, sUnder x ≤ liminf (u x) atTop ∧ limsup (u x) atTop ≤ sBar x ∧
          rUnder x ≤ liminf (v x) atTop ∧ limsup (v x) atTop ≤ rBar x) ∧
        (D.weight 0 = D.weight 1 → D.meas 0 = D.meas 1 →
          (∀ x ∈ D.interior,
            p.a₁ - lam₀₁ * D.diff 0 < 2 * p.b₁ * sUnder x ∧
            p.a₂ - lam₀₂ * D.diff 1 < 2 * p.c₂ * rUnder x) →
          sBar = sUnder ∧ rBar = rUnder ∧
          ∀ x : W, Tendsto (u x) atTop (𝓝 (sBar x)) ∧ Tendsto (v x) atTop (𝓝 (rBar x)))) := by
  have hnn := lvBoundarySol_nonneg D .dirichlet p hsol hu₀_nn hv₀_nn
  have h46 := theorem_4_6_dirichlet_semitrivial D p heig₁ hφ₁ heig₂ hφ₂
    hsol hu₀_nn hv₀_nn hu₀_bc hv₀_bc
  refine ⟨h46.1, h46.2, fun hgt₁ hgt₂ hk1₁ hk1₂ hu₀_nt hv₀_nt ↦ ?_⟩
  obtain ⟨sBar, rUnder, sUnder, rBar, hss1, hss2, hord, hout, htrap⟩ :=
    dirichlet_coexistence_trap D p heig₁ hφ₁ heig₂ hφ₂ hsol hnn hu₀_nn hv₀_nn hu₀_bc hv₀_bc
      hgt₁ hgt₂ hk1₁ hk1₂ hu₀_nt hv₀_nt
  obtain ⟨u', v', _, _, ⟨M₁, M₂, _, _, hbdd⟩, huniq_lv⟩ :=
    existsUnique_lvBoundarySol D .dirichlet (Or.inr rfl) p hu₀_nn hv₀_nn
      fun x hx ↦ ⟨by simp [boundaryOp_dirichlet, hu₀_bc x hx],
        by simp [boundaryOp_dirichlet, hv₀_bc x hx]⟩
  refine ⟨sBar, rUnder, sUnder, rBar, hss1, hss2, hord, hout, htrap, fun hw_eq hm_eq htj ↦ ?_⟩
  obtain ⟨hs_eq, hr_eq⟩ := dirichlet_coexistence_unique_of_equal_op D p heig₁ hφ₁ heig₂ hφ₂
    hss1 hss2 hord hout hw_eq hm_eq htj
  refine ⟨hs_eq, hr_eq, fun x ↦ ?_⟩
  obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := htrap x
  rw [← hs_eq] at hu_lo
  rw [← hr_eq] at hv_lo
  have hbu_le : IsBoundedUnder (· ≤ ·) atTop (u x) :=
    ⟨M₁, eventually_atTop.mpr ⟨0, fun t ht ↦ (huniq_lv u v hsol x t ht).1 ▸ (hbdd x t ht).1⟩⟩
  have hbu_ge : IsBoundedUnder (· ≥ ·) atTop (u x) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun t ht ↦ (hnn x t ht).1⟩⟩
  have hbv_le : IsBoundedUnder (· ≤ ·) atTop (v x) :=
    ⟨M₂, eventually_atTop.mpr ⟨0, fun t ht ↦ (huniq_lv u v hsol x t ht).2 ▸ (hbdd x t ht).2⟩⟩
  have hbv_ge : IsBoundedUnder (· ≥ ·) atTop (v x) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun t ht ↦ (hnn x t ht).2⟩⟩
  exact ⟨tendsto_of_liminf_eq_limsup (le_antisymm (le_trans liminf_le_limsup hu_hi) hu_lo)
      (le_antisymm hu_hi (le_trans hu_lo liminf_le_limsup)),
    tendsto_of_liminf_eq_limsup (le_antisymm (le_trans liminf_le_limsup hv_hi) hv_lo)
      (le_antisymm hv_hi (le_trans hv_lo liminf_le_limsup))⟩

end MainTheorems

end Papers.arxiv_2209_13327
