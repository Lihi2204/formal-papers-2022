module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weak Maximum Principles for Parabolic and Elliptic Graph Equations (`arxiv-2208.06637`)

Weak maximum and comparison principles for parabolic and elliptic linear differential-difference
inequalities on finite connected weighted graphs $G = (V, E)$ and induced subgraph domains
$\Omega \subseteq V$.

## Main declarations

- **Parabolic initial-boundary value problem**:
  `parabolic_ibv_weak_max_principle_Ioc`, `parabolic_ibv_weak_max_principle`,
  `parabolic_ibv_weak_max_principle_boundary`, `parabolic_ibv_weak_max_principle_boundary_Ioc`,
  `parabolic_ibv_weak_max_principle_boundary_of_initial`, `parabolic_ibv_weak_max_principle_le`,
  `parabolic_ibv_weak_max_principle_boundary_Ioc_le`, `parabolic_ibv_weak_max_principle_robin_le`.
- **Parabolic Cauchy problem**:
  `parabolic_cauchy_weak_max_principle`, `parabolic_cauchy_weak_max_principle_le`.
- **Elliptic boundary value problem**:
  `elliptic_bvp_weak_max_principle_robin`, `elliptic_bvp_weak_max_principle`,
  `elliptic_bvp_weak_max_principle_le`, `elliptic_bvp_weak_max_principle_robin_le`.
- **Elliptic Cauchy problem**:
  `elliptic_cauchy_weak_max_principle`, `elliptic_cauchy_weak_max_principle_le`.

## Source correspondence

Section 3.2 and Section 3.3 of
`sx1f.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph
open scoped Topology

/-! ### Helper Lemmas for Parabolic Extrema and Boundary Signs -/

section Helpers

private lemma exists_min_on_finset_Icc {V : Type*} {S : Finset V} (hS : S.Nonempty)
    {T : ℝ} (hT : 0 < T) {ψ : V → ℝ → ℝ} (hψ : IsParabolicC0 S (Set.Icc 0 T) ψ) :
    ∃ x₀ ∈ S, ∃ t₀ ∈ Set.Icc 0 T, ∀ x ∈ S, ∀ t ∈ Set.Icc 0 T, ψ x₀ t₀ ≤ ψ x t := by
  classical
  have hmin_t : ∀ x ∈ S, ∃ t ∈ Set.Icc 0 T, IsMinOn (ψ x) (Set.Icc 0 T) t :=
    fun x hx ↦ isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT.le⟩ (hψ.continuousOn hx)
  let t_x : V → ℝ := fun x ↦ if hx : x ∈ S then (hmin_t x hx).choose else 0
  obtain ⟨x₀, hx₀, hx₀_min⟩ := S.exists_min_image (fun x ↦ ψ x (t_x x)) hS
  refine ⟨x₀, hx₀, t_x x₀, ?_, fun x hx t ht ↦ ?_⟩
  · simp only [t_x, hx₀, ↓reduceDIte]
    exact (hmin_t x₀ hx₀).choose_spec.1
  · refine (hx₀_min x hx).trans ?_
    simp only [t_x, hx, ↓reduceDIte]
    exact (hmin_t x hx).choose_spec.2 ht

private lemma derivWithin_nonpos_of_isMinOn_Icc {T t₀ f' : ℝ} {f : ℝ → ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hmin : ∀ t ∈ Set.Icc 0 T, f t₀ ≤ f t)
    (hd : HasDerivWithinAt f f' (Set.Ioc 0 T) t₀) : f' ≤ 0 := by
  have hne : (𝓝[Set.Ioo 0 t₀] t₀).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioo ht₀.1.ne]
    exact ⟨ht₀.1.le, le_rfl⟩
  have hsub : Set.Ioo 0 t₀ ⊆ Set.Ioc 0 T \ {t₀} :=
    fun s hs ↦ ⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, hs.2.ne⟩
  have htend : Filter.Tendsto (slope f t₀) (𝓝[Set.Ioo 0 t₀] t₀) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono t₀ hsub)
  refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin s ⟨hs.1.le, hs.2.le.trans ht₀.2⟩)) (sub_neg.mpr hs.2).le

private lemma parabolic_exp_tilt_c0 {V : Type*} {S : Finset V} {T : ℝ} (l : ℝ)
    {v : V → ℝ → ℝ} (hv0 : IsParabolicC0 S (Set.Icc 0 T) v) :
    IsParabolicC0 S (Set.Icc 0 T) (fun x t ↦ v x t * Real.exp (-l * t)) :=
  (isParabolicC0_iff _ _ _).mpr fun _ hx ↦
    (hv0.continuousOn hx).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma parabolic_exp_tilt_c1 {V : Type*} {S : Finset V} {T : ℝ} (l : ℝ)
    {v v' : V → ℝ → ℝ} (hv1 : IsParabolicC1 S (Set.Ioc 0 T) v v')
    (hv0 : IsParabolicC0 S (Set.Icc 0 T) v) :
    IsParabolicC1 S (Set.Ioc 0 T) (fun x t ↦ v x t * Real.exp (-l * t))
      (fun x t ↦ (v' x t - l * v x t) * Real.exp (-l * t)) := by
  refine (isParabolicC1_iff _ _ _ _).mpr ⟨fun x hx t ht ↦ ?_, fun x hx ↦ ?_⟩
  · have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-l * s))
        (Real.exp (-l * t) * -l) (Set.Ioc 0 T) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -l * s) (-l) t := by
        simpa using (hasDerivAt_id t).const_mul (-l)
      exact hlin.exp.hasDerivWithinAt
    convert (hv1.hasDerivWithinAt hx ht).mul hexp using 1
    ring
  · have hv' : ContinuousOn (v' x) (Set.Ioc 0 T) := hv1.continuousOn_deriv hx
    have hv : ContinuousOn (v x) (Set.Ioc 0 T) :=
      (hv0.continuousOn hx).mono Set.Ioc_subset_Icc_self
    have hexp : ContinuousOn (fun s ↦ Real.exp (-l * s)) (Set.Ioc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact (hv'.sub (continuousOn_const.mul hv)).mul hexp

private lemma not_robin_nonneg_of_neg {α β u nd : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : 0 < α + β) (hu : u < 0) (hnd : nd < 0) (hrobin : 0 ≤ α * u + β * nd) :
    False := by
  rcases hα.eq_or_lt with rfl | hα_pos <;> nlinarith

private lemma boundary_nonneg_of_robin {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ} (hG : IsWeightedGraph G ω μ)
    {u : V → ℝ} (hu : ∀ y ∈ Ω, 0 ≤ u y) {z : V} (hz : z ∈ vertexBoundary G Ω)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β)
    (hrobin : 0 ≤ α * u z + β * normalDeriv Ω ω μ u z) : 0 ≤ u z := by
  by_contra! hlt
  exact not_robin_nonneg_of_neg hα hβ hsum hlt
    (normalDeriv_neg_of_lt_min hG hz fun y hy ↦ hlt.trans_le (hu y hy)) hrobin

private def robinAlpha (bc : BoundaryCondition) : ℝ :=
  match bc with | .dirichlet => 1 | .neumann => 0

private def robinBeta (bc : BoundaryCondition) : ℝ :=
  match bc with | .dirichlet => 0 | .neumann => 1

private lemma robin_of_boundaryOp_nonneg {V : Type*} {Ω : Finset V} {ω : V → V → ℝ}
    {μ : V → ℝ} {bc : BoundaryCondition} {u : V → ℝ} {z : V}
    (hbc : 0 ≤ boundaryOp bc Ω ω μ u z) :
    0 ≤ robinAlpha bc ∧ 0 ≤ robinBeta bc ∧ 0 < robinAlpha bc + robinBeta bc ∧
      0 ≤ robinAlpha bc * u z + robinBeta bc * normalDeriv Ω ω μ u z := by
  cases bc
  · simp only [boundaryOp_dirichlet] at hbc
    exact ⟨zero_le_one, le_rfl, by simp only [robinAlpha, robinBeta]; norm_num,
      by simp only [robinAlpha, robinBeta]; linarith⟩
  · simp only [boundaryOp_neumann] at hbc
    exact ⟨le_rfl, zero_le_one, by simp only [robinAlpha, robinBeta]; norm_num,
      by simp only [robinAlpha, robinBeta]; linarith⟩

private lemma parabolic_ibv_sub_pde {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} {u u' v v' k : V → ℝ → ℝ} {x : V} {t : ℝ}
    (h : u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x - k x t * u x t ≤
      v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t) :
    (v' - u') x t - laplacianOmega G Ω ω μ (fun y ↦ (v - u) y t) x - k x t * (v - u) x t ≥ 0 := by
  rw [show (fun y ↦ (v - u) y t) = (fun y ↦ v y t) - (fun y ↦ u y t) from rfl,
    laplacianOmega_sub]
  dsimp only [Pi.sub_apply]
  linarith

private lemma boundaryOp_sub_nonneg {V : Type*} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    {bc : BoundaryCondition} {u v : V → ℝ} {z : V}
    (h : boundaryOp bc Ω ω μ u z ≤ boundaryOp bc Ω ω μ v z) :
    0 ≤ boundaryOp bc Ω ω μ (v - u) z := by
  rw [boundaryOp_sub]; exact sub_nonneg.mpr h

private lemma elliptic_omega_sub_pde {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
    {ω : V → V → ℝ} {μ : V → ℝ} {u v b c : V → ℝ} {x : V}
    (h : -laplacianOmega G Ω ω μ u x - gradDot ω μ b u x + c x * u x ≤
      -laplacianOmega G Ω ω μ v x - gradDot ω μ b v x + c x * v x) :
    -laplacianOmega G Ω ω μ (v - u) x - gradDot ω μ b (v - u) x + c x * (v - u) x ≥ 0 := by
  have hlap := laplacianOmega_sub (G := G) (Ω := Ω) (ω := ω) (μ := μ) v u x
  have hgrad := gradDot_sub_right (ω := ω) (μ := μ) b v u x
  have hineq := sub_nonneg.mpr h
  dsimp only [Pi.sub_apply] at ⊢
  linarith

private lemma robin_sub_nonneg {V : Type*} {Ω : Finset V} {ω : V → V → ℝ} {μ : V → ℝ}
    {u v : V → ℝ} {z : V} {α β : ℝ}
    (h : α * u z + β * normalDeriv Ω ω μ u z ≤ α * v z + β * normalDeriv Ω ω μ v z) :
    0 ≤ α * (v - u) z + β * normalDeriv Ω ω μ (v - u) z := by
  rw [normalDeriv_sub]
  dsimp only [Pi.sub_apply]
  linarith

end Helpers

/-! ### Parabolic Initial-Boundary Value Weak Maximum Principle -/

section ParabolicIBV

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- Weak maximum principle for the parabolic initial-boundary value problem with Robin boundary
condition prescribed on `∂Ω × (0, T]`, yielding nonnegativity on `Ω × [0, T]` and
`∂Ω × (0, T]`. -/
theorem parabolic_ibv_weak_max_principle_Ioc
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {v v' k α β : V → ℝ → ℝ}
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hv0 : IsParabolicC0 Ω (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t ≥ 0)
    (hinit : ∀ x ∈ Ω, 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ α z t ∧ 0 ≤ β z t ∧ 0 < α z t + β z t ∧
        0 ≤ α z t * v z t + β z t * normalDeriv Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    (∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t) ∧
      ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T, 0 ≤ v z t := by
  obtain ⟨K, hK⟩ := hk
  let l : ℝ := max K 0 + 1
  have hk_lt : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t < l :=
    fun x hx t ht ↦ (hK x hx t ht).trans_lt (by linarith [le_max_left K 0])
  let ψ : V → ℝ → ℝ := fun x t ↦ v x t * Real.exp (-l * t)
  let ψ' : V → ℝ → ℝ := fun x t ↦ (v' x t - l * v x t) * Real.exp (-l * t)
  have hψ0 : IsParabolicC0 Ω (Set.Icc 0 T) ψ := parabolic_exp_tilt_c0 l hv0
  have hψ1 : IsParabolicC1 Ω (Set.Ioc 0 T) ψ ψ' := parabolic_exp_tilt_c1 l hv1 hv0
  obtain ⟨x₀, hx₀, t₀, ht₀, hmin⟩ := exists_min_on_finset_Icc hΩ.nonempty hT hψ0
  have hψ_nonneg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ x t := by
    by_contra! hneg
    obtain ⟨x₁, hx₁, t₁, ht₁, hlt⟩ := hneg
    have hx₀_neg : ψ x₀ t₀ < 0 := (hmin x₁ hx₁ t₁ ht₁).trans_lt hlt
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      have h0_le : 0 ≤ ψ x₀ t₀ := by
        simpa [ψ, h0] using hinit x₀ hx₀
      linarith
    have ht₀_ioc : t₀ ∈ Set.Ioc 0 T := ⟨lt_of_le_of_ne ht₀.1 ht₀_ne.symm, ht₀.2⟩
    have hderiv_le : ψ' x₀ t₀ ≤ 0 :=
      derivWithin_nonpos_of_isMinOn_Icc ht₀_ioc (fun t ht ↦ hmin x₀ hx₀ t ht)
        (hψ1.hasDerivWithinAt hx₀ ht₀_ioc)
    have hmin_cl : ∀ y ∈ subgraphClosure G Ω, ψ x₀ t₀ ≤ ψ y t₀ := by
      intro y hy
      rcases (mem_subgraphClosure_iff G Ω y).mp hy with hyΩ | hyB
      · exact hmin y hyΩ t₀ ht₀
      · by_contra! hy_lt
        obtain ⟨hα, hβ, hsum, hrobin⟩ := hbdry y hyB t₀ ht₀_ioc
        have hnd : normalDeriv Ω ω μ (fun w ↦ ψ w t₀) y < 0 :=
          normalDeriv_neg_of_lt_min hG hyB fun w hw ↦ hy_lt.trans_le (hmin w hw t₀ ht₀)
        have hsmul : normalDeriv Ω ω μ (fun w ↦ ψ w t₀) y =
            Real.exp (-l * t₀) * normalDeriv Ω ω μ (fun w ↦ v w t₀) y := by
          rw [show (fun w ↦ ψ w t₀) = Real.exp (-l * t₀) • (fun w ↦ v w t₀) from
            funext fun _ ↦ mul_comm _ _, normalDeriv_smul]
        have hrobin_ψ : 0 ≤ α y t₀ * ψ y t₀ +
            β y t₀ * normalDeriv Ω ω μ (fun w ↦ ψ w t₀) y := by
          have hexp : 0 < Real.exp (-l * t₀) := Real.exp_pos _
          calc 0 ≤ Real.exp (-l * t₀) *
                (α y t₀ * v y t₀ + β y t₀ * normalDeriv Ω ω μ (fun w ↦ v w t₀) y) :=
              mul_nonneg hexp.le hrobin
            _ = α y t₀ * ψ y t₀ + β y t₀ * normalDeriv Ω ω μ (fun w ↦ ψ w t₀) y := by
              rw [hsmul]; dsimp [ψ]; ring
        exact not_robin_nonneg_of_neg hα hβ hsum (hy_lt.trans hx₀_neg) hnd hrobin_ψ
    have hlap : 0 ≤ laplacianOmega G Ω ω μ (fun w ↦ ψ w t₀) x₀ :=
      laplacianOmega_nonneg_of_isMin hG hmin_cl
    have hlap_smul : laplacianOmega G Ω ω μ (fun w ↦ ψ w t₀) x₀ =
        Real.exp (-l * t₀) * laplacianOmega G Ω ω μ (fun w ↦ v w t₀) x₀ := by
      rw [show (fun w ↦ ψ w t₀) = Real.exp (-l * t₀) • (fun w ↦ v w t₀) from
        funext fun _ ↦ mul_comm _ _, laplacianOmega_smul]
    have hpde_ψ : 0 ≤ ψ' x₀ t₀ - laplacianOmega G Ω ω μ (fun w ↦ ψ w t₀) x₀ -
        (k x₀ t₀ - l) * ψ x₀ t₀ := by
      have hexp : 0 < Real.exp (-l * t₀) := Real.exp_pos _
      calc 0 ≤ Real.exp (-l * t₀) *
            (v' x₀ t₀ - laplacianOmega G Ω ω μ (fun w ↦ v w t₀) x₀ - k x₀ t₀ * v x₀ t₀) :=
          mul_nonneg hexp.le (hpde x₀ hx₀ t₀ ht₀_ioc)
        _ = ψ' x₀ t₀ - laplacianOmega G Ω ω μ (fun w ↦ ψ w t₀) x₀ -
            (k x₀ t₀ - l) * ψ x₀ t₀ := by
          rw [hlap_smul]; dsimp [ψ, ψ']; ring
    have hkl : (k x₀ t₀ - l) * ψ x₀ t₀ > 0 :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (hk_lt x₀ hx₀ t₀ ht₀_ioc)) hx₀_neg
    linarith
  have hv_Ω : ∀ x ∈ Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t := by
    intro x hx t ht
    exact nonneg_of_mul_nonneg_left (hψ_nonneg x hx t ht) (Real.exp_pos _)
  refine ⟨hv_Ω, fun z hz t ht ↦ ?_⟩
  obtain ⟨hα, hβ, hsum, hrobin⟩ := hbdry z hz t ht
  exact boundary_nonneg_of_robin hG (fun y hy ↦ hv_Ω y hy t (Set.Ioc_subset_Icc_self ht))
    hz hα hβ hsum hrobin

/-- Weak maximum principle for the parabolic initial-boundary value problem with Robin boundary
condition on `∂Ω × [0, T]`: a supersolution nonnegative at `t = 0` is nonnegative on
`subgraphClosure G Ω × [0, T]`. -/
theorem parabolic_ibv_weak_max_principle
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {v v' k α β : V → ℝ → ℝ}
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hv0 : IsParabolicC0 Ω (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t ≥ 0)
    (hinit : ∀ x ∈ Ω, 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Icc 0 T,
      0 ≤ α z t ∧ 0 ≤ β z t ∧ 0 < α z t + β z t ∧
        0 ≤ α z t * v z t + β z t * normalDeriv Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t := by
  obtain ⟨hv_Ω, hv_bdry⟩ := parabolic_ibv_weak_max_principle_Ioc hG hΩ hT hv1 hv0 hpde hinit
    (fun z hz t ht ↦ hbdry z hz t (Set.Ioc_subset_Icc_self ht)) hk
  intro x hx t ht
  rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hxB
  · exact hv_Ω x hxΩ t ht
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · obtain ⟨hα, hβ, hsum, hrobin⟩ := hbdry x hxB 0 ⟨le_rfl, hT.le⟩
      exact boundary_nonneg_of_robin hG hinit hxB hα hβ hsum hrobin
    · exact hv_bdry x hxB t ⟨ht_pos, ht.2⟩

/-- Weak maximum principle for the parabolic initial-boundary value problem with Dirichlet or
Neumann boundary operator `boundaryOp bc` on `∂Ω × [0, T]`. -/
theorem parabolic_ibv_weak_max_principle_boundary
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition} {v v' k : V → ℝ → ℝ}
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hv0 : IsParabolicC0 Ω (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t ≥ 0)
    (hinit : ∀ x ∈ Ω, 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Icc 0 T,
      0 ≤ boundaryOp bc Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t :=
  parabolic_ibv_weak_max_principle hG hΩ hT (α := fun _ _ ↦ robinAlpha bc)
    (β := fun _ _ ↦ robinBeta bc) hv1 hv0 hpde hinit
    (fun z hz t ht ↦ robin_of_boundaryOp_nonneg (hbdry z hz t ht)) hk

/-- Weak maximum principle for the parabolic initial-boundary value problem when `v` is continuous
on `subgraphClosure G Ω × [0, T]` and the boundary operator `boundaryOp bc` is nonnegative on
`∂Ω × (0, T]`. -/
theorem parabolic_ibv_weak_max_principle_boundary_Ioc
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition} {v v' k : V → ℝ → ℝ}
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hv0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t ≥ 0)
    (hinit : ∀ x ∈ Ω, 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ boundaryOp bc Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t := by
  obtain ⟨hv_Ω, hv_bdry⟩ := parabolic_ibv_weak_max_principle_Ioc hG hΩ hT
    (α := fun _ _ ↦ robinAlpha bc) (β := fun _ _ ↦ robinBeta bc) hv1
    (hv0.mono (subset_subgraphClosure G Ω) Set.Subset.rfl) hpde hinit
    (fun z hz t ht ↦ robin_of_boundaryOp_nonneg (hbdry z hz t ht)) hk
  intro x hx t ht
  rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hxB
  · exact hv_Ω x hxΩ t ht
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · have hne : (𝓝[Set.Ioc 0 T] (0 : ℝ)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.mp ?_
        rw [closure_Ioc hT.ne]
        exact ⟨le_rfl, hT.le⟩
      have hcont : Filter.Tendsto (v x) (𝓝[Set.Ioc 0 T] 0) (𝓝 (v x 0)) :=
        ((hv0.continuousOn (vertexBoundary_subset_subgraphClosure G Ω hxB)) 0
          ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
      exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hv_bdry x hxB s hs)
    · exact hv_bdry x hxB t ⟨ht_pos, ht.2⟩

/-- Weak maximum principle for the parabolic initial-boundary value problem when `0 ≤ v` at
`t = 0` on all of `subgraphClosure G Ω` and `0 ≤ boundaryOp bc` on `∂Ω × (0, T]`. -/
theorem parabolic_ibv_weak_max_principle_boundary_of_initial
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition} {v v' k : V → ℝ → ℝ}
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hv0 : IsParabolicC0 Ω (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t ≥ 0)
    (hinit : ∀ x ∈ subgraphClosure G Ω, 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ boundaryOp bc Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t := by
  obtain ⟨hv_Ω, hv_bdry⟩ := parabolic_ibv_weak_max_principle_Ioc hG hΩ hT
    (α := fun _ _ ↦ robinAlpha bc) (β := fun _ _ ↦ robinBeta bc) hv1 hv0 hpde
    (fun x hx ↦ hinit x (subset_subgraphClosure G Ω hx))
    (fun z hz t ht ↦ robin_of_boundaryOp_nonneg (hbdry z hz t ht)) hk
  intro x hx t ht
  rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hxB
  · exact hv_Ω x hxΩ t ht
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · exact hinit x hx
    · exact hv_bdry x hxB t ⟨ht_pos, ht.2⟩

/-- Comparison principle `u ≤ v` for the parabolic initial-boundary value problem with boundary
operator `boundaryOp bc` on `∂Ω × [0, T]`. -/
theorem parabolic_ibv_weak_max_principle_le
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition} {u u' v v' k : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Ω (Set.Ioc 0 T) u u')
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hu0 : IsParabolicC0 Ω (Set.Icc 0 T) u)
    (hv0 : IsParabolicC0 Ω (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x - k x t * u x t ≤
        v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t)
    (hinit : ∀ x ∈ Ω, u x 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Icc 0 T,
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ boundaryOp bc Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u x t ≤ v x t := by
  have hnonneg := parabolic_ibv_weak_max_principle_boundary hG hΩ hT (hv1.sub hu1) (hv0.sub hu0)
    (fun _ _ _ _ ↦ parabolic_ibv_sub_pde (hpde _ ‹_› _ ‹_›))
    (fun x hx ↦ sub_nonneg.mpr (hinit x hx))
    (fun z hz t ht ↦ boundaryOp_sub_nonneg (hbdry z hz t ht))
    hk
  intro x hx t ht
  exact sub_nonneg.mp (hnonneg x hx t ht)

/-- Comparison principle `u ≤ v` for the parabolic initial-boundary value problem with
`u, v ∈ C^0(subgraphClosure G Ω × [0, T])` and `boundaryOp bc` ordered on `∂Ω × (0, T]`. -/
theorem parabolic_ibv_weak_max_principle_boundary_Ioc_le
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {bc : BoundaryCondition} {u u' v v' k : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Ω (Set.Ioc 0 T) u u')
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hu0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) u)
    (hv0 : IsParabolicC0 (subgraphClosure G Ω) (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x - k x t * u x t ≤
        v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t)
    (hinit : ∀ x ∈ Ω, u x 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Ioc 0 T,
      boundaryOp bc Ω ω μ (fun y ↦ u y t) z ≤ boundaryOp bc Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u x t ≤ v x t := by
  have hnonneg := parabolic_ibv_weak_max_principle_boundary_Ioc hG hΩ hT (hv1.sub hu1)
    (hv0.sub hu0)
    (fun _ _ _ _ ↦ parabolic_ibv_sub_pde (hpde _ ‹_› _ ‹_›))
    (fun x hx ↦ sub_nonneg.mpr (hinit x hx))
    (fun z hz t ht ↦ boundaryOp_sub_nonneg (hbdry z hz t ht))
    hk
  intro x hx t ht
  exact sub_nonneg.mp (hnonneg x hx t ht)

/-- Comparison principle `u ≤ v` for the parabolic initial-boundary value problem with Robin
boundary condition on `∂Ω × [0, T]`. -/
theorem parabolic_ibv_weak_max_principle_robin_le
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {T : ℝ} (hT : 0 < T) {u u' v v' k α β : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Ω (Set.Ioc 0 T) u u')
    (hv1 : IsParabolicC1 Ω (Set.Ioc 0 T) v v')
    (hu0 : IsParabolicC0 Ω (Set.Icc 0 T) u)
    (hv0 : IsParabolicC0 Ω (Set.Icc 0 T) v)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianOmega G Ω ω μ (fun y ↦ u y t) x - k x t * u x t ≤
        v' x t - laplacianOmega G Ω ω μ (fun y ↦ v y t) x - k x t * v x t)
    (hinit : ∀ x ∈ Ω, u x 0 ≤ v x 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, ∀ t ∈ Set.Icc 0 T,
      0 ≤ α z t ∧ 0 ≤ β z t ∧ 0 < α z t + β z t ∧
        α z t * u z t + β z t * normalDeriv Ω ω μ (fun y ↦ u y t) z ≤
          α z t * v z t + β z t * normalDeriv Ω ω μ (fun y ↦ v y t) z)
    (hk : ∃ K : ℝ, ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Icc 0 T, u x t ≤ v x t := by
  have hnonneg := parabolic_ibv_weak_max_principle hG hΩ hT (hv1.sub hu1) (hv0.sub hu0)
    (fun _ _ _ _ ↦ parabolic_ibv_sub_pde (hpde _ ‹_› _ ‹_›))
    (fun x hx ↦ sub_nonneg.mpr (hinit x hx))
    (fun z hz t ht ↦ by
      obtain ⟨hα, hβ, hsum, hrobin⟩ := hbdry z hz t ht
      refine ⟨hα, hβ, hsum, ?_⟩
      rw [show (fun y ↦ (v - u) y t) = (fun y ↦ v y t) - (fun y ↦ u y t) from rfl]
      exact robin_sub_nonneg (u := fun y ↦ u y t) (v := fun y ↦ v y t) hrobin)
    hk
  intro x hx t ht
  exact sub_nonneg.mp (hnonneg x hx t ht)

end ParabolicIBV

/-! ### Parabolic Cauchy Weak Maximum Principle -/

section ParabolicCauchy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Weak maximum principle for the parabolic Cauchy problem on `V × [0, T]`. -/
theorem parabolic_cauchy_weak_max_principle
    (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T) {v v' k : V → ℝ → ℝ}
    (hv1 : IsParabolicC1 Finset.univ (Set.Ioc 0 T) v v')
    (hv0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) v)
    (hpde : ∀ x, ∀ t ∈ Set.Ioc 0 T,
      v' x t - laplacianV ω μ (fun y ↦ v y t) x - k x t * v x t ≥ 0)
    (hinit : ∀ x, 0 ≤ v x 0)
    (hk : ∃ K : ℝ, ∀ x, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ v x t := by
  obtain ⟨K, hK⟩ := hk
  let l : ℝ := max K 0 + 1
  have hk_lt : ∀ x, ∀ t ∈ Set.Ioc 0 T, k x t < l :=
    fun x t ht ↦ (hK x t ht).trans_lt (by linarith [le_max_left K 0])
  let ψ : V → ℝ → ℝ := fun x t ↦ v x t * Real.exp (-l * t)
  let ψ' : V → ℝ → ℝ := fun x t ↦ (v' x t - l * v x t) * Real.exp (-l * t)
  have hψ0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) ψ := parabolic_exp_tilt_c0 l hv0
  have hψ1 : IsParabolicC1 Finset.univ (Set.Ioc 0 T) ψ ψ' := parabolic_exp_tilt_c1 l hv1 hv0
  have hne : Nonempty V := hG.connected.nonempty
  have huniv : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨x₀, _, t₀, ht₀, hmin⟩ := exists_min_on_finset_Icc huniv hT hψ0
  have hψ_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ x t := by
    by_contra! hneg
    obtain ⟨x₁, t₁, ht₁, hlt⟩ := hneg
    have hx₀_neg : ψ x₀ t₀ < 0 := (hmin x₁ (Finset.mem_univ x₁) t₁ ht₁).trans_lt hlt
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      have h0_le : 0 ≤ ψ x₀ t₀ := by
        simpa [ψ, h0] using hinit x₀
      linarith
    have ht₀_ioc : t₀ ∈ Set.Ioc 0 T := ⟨lt_of_le_of_ne ht₀.1 ht₀_ne.symm, ht₀.2⟩
    have hderiv_le : ψ' x₀ t₀ ≤ 0 :=
      derivWithin_nonpos_of_isMinOn_Icc ht₀_ioc
        (fun t ht ↦ hmin x₀ (Finset.mem_univ x₀) t ht)
        (hψ1.hasDerivWithinAt (Finset.mem_univ x₀) ht₀_ioc)
    have hlap : 0 ≤ laplacianV ω μ (fun w ↦ ψ w t₀) x₀ :=
      laplacianV_nonneg_of_isMin hG fun y ↦ hmin y (Finset.mem_univ y) t₀ ht₀
    have hlap_smul : laplacianV ω μ (fun w ↦ ψ w t₀) x₀ =
        Real.exp (-l * t₀) * laplacianV ω μ (fun w ↦ v w t₀) x₀ := by
      rw [show (fun w ↦ ψ w t₀) = Real.exp (-l * t₀) • (fun w ↦ v w t₀) from
        funext fun _ ↦ mul_comm _ _, laplacianV_smul]
    have hpde_ψ : 0 ≤ ψ' x₀ t₀ - laplacianV ω μ (fun w ↦ ψ w t₀) x₀ -
        (k x₀ t₀ - l) * ψ x₀ t₀ := by
      have hexp : 0 < Real.exp (-l * t₀) := Real.exp_pos _
      calc 0 ≤ Real.exp (-l * t₀) *
            (v' x₀ t₀ - laplacianV ω μ (fun w ↦ v w t₀) x₀ - k x₀ t₀ * v x₀ t₀) :=
          mul_nonneg hexp.le (hpde x₀ t₀ ht₀_ioc)
        _ = ψ' x₀ t₀ - laplacianV ω μ (fun w ↦ ψ w t₀) x₀ -
            (k x₀ t₀ - l) * ψ x₀ t₀ := by
          rw [hlap_smul]; dsimp [ψ, ψ']; ring
    have hkl : (k x₀ t₀ - l) * ψ x₀ t₀ > 0 :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (hk_lt x₀ t₀ ht₀_ioc)) hx₀_neg
    linarith
  intro x t ht
  exact nonneg_of_mul_nonneg_left (hψ_nonneg x t ht) (Real.exp_pos _)

/-- Comparison principle `u ≤ v` for the parabolic Cauchy problem on `V × [0, T]`. -/
theorem parabolic_cauchy_weak_max_principle_le
    (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T) {u u' v v' k : V → ℝ → ℝ}
    (hu1 : IsParabolicC1 Finset.univ (Set.Ioc 0 T) u u')
    (hv1 : IsParabolicC1 Finset.univ (Set.Ioc 0 T) v v')
    (hu0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) u)
    (hv0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) v)
    (hpde : ∀ x, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianV ω μ (fun y ↦ u y t) x - k x t * u x t ≤
        v' x t - laplacianV ω μ (fun y ↦ v y t) x - k x t * v x t)
    (hinit : ∀ x, u x 0 ≤ v x 0)
    (hk : ∃ K : ℝ, ∀ x, ∀ t ∈ Set.Ioc 0 T, k x t ≤ K) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u x t ≤ v x t := by
  have hnonneg := parabolic_cauchy_weak_max_principle hG hT (hv1.sub hu1) (hv0.sub hu0)
    (fun x t ht ↦ by
      rw [show (fun y ↦ (v - u) y t) = (fun y ↦ v y t) - (fun y ↦ u y t) from rfl, laplacianV_sub]
      dsimp only [Pi.sub_apply]
      linarith [hpde x t ht])
    (fun x ↦ sub_nonneg.mpr (hinit x))
    hk
  intro x t ht
  exact sub_nonneg.mp (hnonneg x t ht)

end ParabolicCauchy

/-! ### Elliptic Boundary Value Weak Maximum Principle -/

section EllipticBVP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- Weak maximum principle for the elliptic boundary value problem with Robin boundary
condition on `∂Ω`. -/
theorem elliptic_bvp_weak_max_principle_robin
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {u b c α β : V → ℝ}
    (hb : ∀ y ∈ subgraphClosure G Ω, 0 ≤ b y)
    (hc : ∀ x ∈ Ω, 0 < c x)
    (hpde : ∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x - gradDot ω μ b u x + c x * u x ≥ 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω,
      0 ≤ α z ∧ 0 ≤ β z ∧ 0 < α z + β z ∧
        0 ≤ α z * u z + β z * normalDeriv Ω ω μ u z) :
    ∀ x ∈ subgraphClosure G Ω, 0 ≤ u x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (subgraphClosure G Ω).exists_min_image u hΩ.closure_nonempty
  suffices h0 : 0 ≤ u x₀ from fun x hx ↦ h0.trans (hmin x hx)
  by_contra! hlt
  have hcontrad_int : ∀ x ∈ Ω, u x < 0 → (∀ y ∈ subgraphClosure G Ω, u x ≤ u y) → False := by
    intro x hx hux_neg hmin_x
    have hlap := laplacianOmega_nonneg_of_isMin hG hmin_x
    have hgrad := gradDot_nonneg_of_isMin_closure hG hx hb hmin_x
    have hcu : c x * u x < 0 := mul_neg_of_pos_of_neg (hc x hx) hux_neg
    linarith [hpde x hx]
  rcases (mem_subgraphClosure_iff G Ω x₀).mp hx₀ with hx₀Ω | hx₀B
  · exact hcontrad_int x₀ hx₀Ω hlt hmin
  · obtain ⟨hα, hβ, hsum, hrobin⟩ := hbdry x₀ hx₀B
    have hle_Ω : ∀ y ∈ Ω, u x₀ ≤ u y := fun y hy ↦ hmin y (subset_subgraphClosure G Ω hy)
    have hnd_le : normalDeriv Ω ω μ u x₀ ≤ 0 := normalDeriv_nonpos_of_le_min hG hle_Ω
    have hnd_ge : 0 ≤ normalDeriv Ω ω μ u x₀ := by
      by_contra! hnd_lt
      exact not_robin_nonneg_of_neg hα hβ hsum hlt hnd_lt hrobin
    obtain ⟨_, y₀, hy₀, hadj⟩ := (mem_vertexBoundary_iff G Ω x₀).mp hx₀B
    have hy₀_eq : u y₀ = u x₀ :=
      eq_of_adj_of_normalDeriv_nonneg_of_le hG hle_Ω hnd_ge hy₀ hadj
    exact hcontrad_int y₀ hy₀ (hy₀_eq ▸ hlt) fun w hw ↦ hy₀_eq ▸ hmin w hw

/-- Weak maximum principle for the elliptic boundary value problem with Dirichlet or Neumann
boundary operator `boundaryOp bc` on `∂Ω`. -/
theorem elliptic_bvp_weak_max_principle
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {u b c : V → ℝ}
    (hb : ∀ y ∈ subgraphClosure G Ω, 0 ≤ b y)
    (hc : ∀ x ∈ Ω, 0 < c x)
    (hpde : ∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x - gradDot ω μ b u x + c x * u x ≥ 0)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, 0 ≤ boundaryOp bc Ω ω μ u z) :
    ∀ x ∈ subgraphClosure G Ω, 0 ≤ u x :=
  elliptic_bvp_weak_max_principle_robin hG hΩ (α := fun _ ↦ robinAlpha bc)
    (β := fun _ ↦ robinBeta bc) hb hc hpde
    (fun z hz ↦ robin_of_boundaryOp_nonneg (hbdry z hz))

/-- Comparison principle `u ≤ v` for the elliptic boundary value problem with boundary operator
`boundaryOp bc` on `∂Ω`. -/
theorem elliptic_bvp_weak_max_principle_le
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {u v b c : V → ℝ}
    (hb : ∀ y ∈ subgraphClosure G Ω, 0 ≤ b y)
    (hc : ∀ x ∈ Ω, 0 < c x)
    (hpde : ∀ x ∈ Ω,
      -laplacianOmega G Ω ω μ u x - gradDot ω μ b u x + c x * u x ≤
        -laplacianOmega G Ω ω μ v x - gradDot ω μ b v x + c x * v x)
    (hbdry : ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z ≤ boundaryOp bc Ω ω μ v z) :
    ∀ x ∈ subgraphClosure G Ω, u x ≤ v x := by
  have hnonneg := elliptic_bvp_weak_max_principle hG hΩ (bc := bc) (u := v - u) hb hc
    (fun _ _ ↦ elliptic_omega_sub_pde (hpde _ ‹_›))
    (fun z hz ↦ boundaryOp_sub_nonneg (hbdry z hz))
  intro x hx
  exact sub_nonneg.mp (hnonneg x hx)

/-- Comparison principle `u ≤ v` for the elliptic boundary value problem with Robin boundary
condition on `∂Ω`. -/
theorem elliptic_bvp_weak_max_principle_robin_le
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {u v b c α β : V → ℝ}
    (hb : ∀ y ∈ subgraphClosure G Ω, 0 ≤ b y)
    (hc : ∀ x ∈ Ω, 0 < c x)
    (hpde : ∀ x ∈ Ω,
      -laplacianOmega G Ω ω μ u x - gradDot ω μ b u x + c x * u x ≤
        -laplacianOmega G Ω ω μ v x - gradDot ω μ b v x + c x * v x)
    (hbdry : ∀ z ∈ vertexBoundary G Ω,
      0 ≤ α z ∧ 0 ≤ β z ∧ 0 < α z + β z ∧
        α z * u z + β z * normalDeriv Ω ω μ u z ≤
          α z * v z + β z * normalDeriv Ω ω μ v z) :
    ∀ x ∈ subgraphClosure G Ω, u x ≤ v x := by
  have hnonneg := elliptic_bvp_weak_max_principle_robin hG hΩ (u := v - u) hb hc
    (fun _ _ ↦ elliptic_omega_sub_pde (hpde _ ‹_›))
    (fun z hz ↦ by
      obtain ⟨hα, hβ, hsum, hrobin⟩ := hbdry z hz
      exact ⟨hα, hβ, hsum, robin_sub_nonneg hrobin⟩)
  intro x hx
  exact sub_nonneg.mp (hnonneg x hx)

end EllipticBVP

/-! ### Elliptic Cauchy Weak Maximum Principle -/

section EllipticCauchy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Weak maximum principle for the elliptic equation without boundary on a finite connected
weighted graph. -/
theorem elliptic_cauchy_weak_max_principle
    (hG : IsWeightedGraph G ω μ) {u b c : V → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 < c x)
    (hpde : ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x ≥ 0) :
    ∀ x, 0 ≤ u x := by
  have hne : Nonempty V := hG.connected.nonempty
  have huniv : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨x₀, _, hmin⟩ := (Finset.univ : Finset V).exists_min_image u huniv
  suffices h0 : 0 ≤ u x₀ from fun x ↦ h0.trans (hmin x (Finset.mem_univ x))
  by_contra! hlt
  have hmin' : ∀ y, u x₀ ≤ u y := fun y ↦ hmin y (Finset.mem_univ y)
  have hlap := laplacianV_nonneg_of_isMin hG hmin'
  have hgrad := gradDot_nonneg_of_isMin (ω := ω) (μ := μ) hb hmin'
  have hcu : c x₀ * u x₀ < 0 := mul_neg_of_pos_of_neg (hc x₀) hlt
  linarith [hpde x₀]

/-- Comparison principle `u ≤ v` for the elliptic equation without boundary on a finite connected
weighted graph. -/
theorem elliptic_cauchy_weak_max_principle_le
    (hG : IsWeightedGraph G ω μ) {u v b c : V → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 < c x)
    (hpde : ∀ x,
      -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x ≤
        -laplacianV ω μ v x - gradDot ω μ b v x + c x * v x) :
    ∀ x, u x ≤ v x := by
  have hnonneg := elliptic_cauchy_weak_max_principle hG (u := v - u) hb hc fun x ↦ by
    have hlap := laplacianV_sub (ω := ω) (μ := μ) v u x
    have hgrad := gradDot_sub_right (ω := ω) (μ := μ) b v u x
    have hineq := sub_nonneg.mpr (hpde x)
    dsimp only [Pi.sub_apply] at ⊢
    linarith
  intro x
  exact sub_nonneg.mp (hnonneg x)

end EllipticCauchy

end Papers.arxiv_2208_06637
