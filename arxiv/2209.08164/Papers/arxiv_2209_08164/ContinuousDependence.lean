module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08164.CompanionFlow

import PaperLib.Analysis.ODE.NonautonomousFlow
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous Dependence on Boundary Conditions (, `main.tex:177-190`)

Brouwer Invariance of Domain proof of Theorem `\ref{contdep}` (`main.tex:177-190`) for the
`n`-th order nonlocal multipoint-integral boundary value problem `(\ref{eq1})`–`(\ref{eq2})`:
- `boundaryEval`: evaluation map `BoundaryVec k m` of the multipoint-integral boundary operator.
- `boundaryPackCLE`: continuous linear equivalence `BoundaryVec k m ≃L[ℝ] (Fin n → ℝ)` when
  `∑ j : Fin k, m j = n`.
- `continuousOn_jetVec_ivpSol` & `tendstoUniformlyOn_jetVec_ivpSol`: joint continuity of
  `(s, γ) ↦ jetVec n (ivpSol n f a b x₀ γ) s` and uniform convergence on compact subintervals
  `[α, β] ⊆ (a, b)`.
- `continuous_dependence`: Theorem `\ref{contdep}` (`main.tex:177-190`), establishing local
  existence, uniqueness on `(a, b)`, and uniform convergence of derivatives `0 ≤ i ≤ n - 1` on
  any `[α, β] ⊂ (a, b)` under perturbations `(t_j, ξ, Δ, ρ, y_{ij})` of `(x_j, c, d, p, y_bc)`.
- `continuous_dependence_fixed_nodes`: fixed-node version requiring Condition `(iv)` only at the
  single tuple `(x, c, d, p)`.

## Main declarations

- `Papers.arxiv_2209_08164.boundaryEval`, `Papers.arxiv_2209_08164.boundaryPackCLE`
- `Papers.arxiv_2209_08164.continuousOn_jetVec_ivpSol`
- `Papers.arxiv_2209_08164.tendstoUniformlyOn_jetVec_ivpSol`
- `Papers.arxiv_2209_08164.continuous_dependence`
- `Papers.arxiv_2209_08164.continuous_dependence_fixed_nodes`

## Source correspondence

- `main.tex` (`arXiv:2209.08164`):
  - Theorem (, `main.tex:177-190`): `continuous_dependence` (with local
    uniqueness `(iv)` around `(x, c, d, p)`, matching Henderson–Karna–Tisdell 2005) and
    `continuous_dependence_fixed_nodes` (fixed `(x, c, d, p)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. Boundary Operator Evaluation and Coordinate Packing -/

section BoundaryOperator

/-- Evaluation of the multipoint-integral boundary functional (`(\ref{eq2})`, `main.tex:88-93`) on
a function `u : ℝ → ℝ` at nodes `t : Fin k → ℝ` and integral data `(ξ, Δ, ρ)`. -/
noncomputable def boundaryEval (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ)
    (t : Fin k → ℝ) (ξ Δ ρ : ℝ) (u : ℝ → ℝ) : BoundaryVec k m :=
  fun j i ↦
    if (j : ℕ) < k - 1 then
      iteratedDeriv (i : ℕ) u (t j)
    else
      iteratedDeriv (i : ℕ) u (t ⟨k - 1, by omega⟩) + ∫ s in ξ..Δ, ρ * u s

/-- Defining equality for `boundaryEval`. -/
theorem boundaryEval_def (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ)
    (t : Fin k → ℝ) (ξ Δ ρ : ℝ) (u : ℝ → ℝ) :
    boundaryEval k hk m t ξ Δ ρ u =
      fun (j : Fin k) (i : Fin (m j)) ↦
        if (j : ℕ) < k - 1 then
          iteratedDeriv (i : ℕ) u (t j)
        else
          iteratedDeriv (i : ℕ) u (t ⟨k - 1, by omega⟩) + ∫ s in ξ..Δ, ρ * u s := by
  unfold boundaryEval; rfl

@[simp, grind =]
theorem boundaryEval_apply (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ)
    (t : Fin k → ℝ) (ξ Δ ρ : ℝ) (u : ℝ → ℝ) (j : Fin k) (i : Fin (m j)) :
    boundaryEval k hk m t ξ Δ ρ u j i =
      if (j : ℕ) < k - 1 then
        iteratedDeriv (i : ℕ) u (t j)
      else
        iteratedDeriv (i : ℕ) u (t ⟨k - 1, by omega⟩) + ∫ s in ξ..Δ, ρ * u s := by
  unfold boundaryEval; rfl

/-- `SatisfiesBoundaryConds` holds iff `boundaryEval` equals the prescribed boundary vector. -/
theorem satisfiesBoundaryConds_iff_boundaryEval_eq (k : ℕ) (hk : 2 ≤ k) (m : Fin k → ℕ)
    (t : Fin k → ℝ) (ξ Δ ρ : ℝ) (y_bc : BoundaryVec k m) (u : ℝ → ℝ) :
    SatisfiesBoundaryConds k hk m t ξ Δ ρ y_bc u ↔
      boundaryEval k hk m t ξ Δ ρ u = y_bc := by
  rw [satisfiesBoundaryConds_iff]
  constructor
  · intro ⟨h1, h2⟩
    ext j i
    simp only [boundaryEval]
    split_ifs with hlt
    · exact h1 j hlt i
    · have hj : j = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; have := j.isLt; omega)
      have hgoal : ∀ (r : Fin k) (_ : r = ⟨k - 1, by omega⟩) (i' : Fin (m r)),
          iteratedDeriv (i' : ℕ) u (t ⟨k - 1, by omega⟩) + ∫ s in ξ..Δ, ρ * u s = y_bc r i' := by
        rintro _ rfl i'
        exact h2 i'
      exact hgoal j hj i
  · intro heq
    refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
    · have h := congrFun (congrFun heq j) i
      simpa only [boundaryEval, hlt, ↓reduceIte] using h
    · have h := congrFun (congrFun heq ⟨k - 1, by omega⟩) i
      have hnot : ¬ (k - 1 < k - 1) := lt_irrefl _
      simpa only [boundaryEval, hnot, ↓reduceIte] using h

/-- Continuous linear equivalence identifying `BoundaryVec k m` with `Fin n → ℝ` when
`∑ j : Fin k, m j = n`. -/
noncomputable def boundaryPackCLE {k n : ℕ} (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n) :
    BoundaryVec k m ≃L[ℝ] (Fin n → ℝ) :=
  ((LinearEquiv.piCurry ℝ (fun (j : Fin k) (_ : Fin (m j)) ↦ ℝ)).symm.trans
    (LinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ)
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        exact hm)))).toContinuousLinearEquiv

end BoundaryOperator

/-! ### 2. Joint Continuity and Uniform Convergence of IVP Jets -/

section JointContinuity

private lemma subinterval_mem_Ioo {a b x₀ s₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hs₀ : s₀ ∈ Ioo a b) :
    let α := (a + min x₀ s₀) / 2
    let β := (max x₀ s₀ + b) / 2
    Icc α β ⊆ Ioo a b ∧ x₀ ∈ Ioo α β ∧ s₀ ∈ Ioo α β := by
  dsimp only
  have hmin : a < min x₀ s₀ := lt_min hx₀.1 hs₀.1
  have hmax : max x₀ s₀ < b := max_lt hx₀.2 hs₀.2
  refine ⟨fun t ⟨ht1, ht2⟩ ↦ ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · exact ⟨by linarith [min_le_left x₀ s₀], by linarith [le_max_left x₀ s₀]⟩
  · exact ⟨by linarith [min_le_right x₀ s₀], by linarith [le_max_right x₀ s₀]⟩

/-- Joint continuity of `(s, γ) ↦ jetVec n (ivpSol n f a b x₀ γ) s` on `Ioo a b ×ˢ univ`. -/
theorem continuousOn_jetVec_ivpSol {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ jetVec n (ivpSol n f a b x₀ p.2) p.1)
      (Ioo a b ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨⟨s₀, γ₀⟩, ⟨hs₀, _⟩⟩ ↦ ?_
  let α : ℝ := (a + min x₀ s₀) / 2
  let β : ℝ := (max x₀ s₀ + b) / 2
  obtain ⟨hαβ, hx₀_oo, hs₀_oo⟩ := subinterval_mem_Ioo hx₀ hs₀
  have hab_le : α ≤ β := (hx₀_oo.1.trans hx₀_oo.2).le
  obtain ⟨R, _, _, hev⟩ :=
    jetVec_ivpSol_eventually_eq_nonautFlow hn hI hII hIII hαβ hx₀_oo γ₀
  obtain ⟨hF_cont, hF_smooth, hF_iter, _, hF_lip⟩ := cutoffCompanionField_regular hI hII hαβ
  let F_cut := cutoffCompanionField n f R
  have hpath : ContDiff ℝ (0 + 1 : ℕ) (fun γ : Fin n → ℝ ↦
      (⟨fun t : Icc α β ↦ ODE.nonautFlow F_cut α β x₀ γ t,
        ContinuousOn.comp_continuous
          (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip γ)
          continuous_subtype_val fun t ↦ t.2⟩ : C(Icc α β, Fin n → ℝ))) :=
    ODE.contDiff_nonautFlow_path (n := 0) (Ioo_subset_Icc_self hx₀_oo)
      hF_cont (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
      (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip
  let D := ↥(Ioo a b ×ˢ (univ : Set (Fin n → ℝ)))
  have hflow_cont : Continuous (fun q : D ↦
      ODE.nonautFlow F_cut α β x₀ q.1.2 (projIcc α β hab_le q.1.1)) := by
    have hcomp : Continuous (fun r : (Fin n → ℝ) × Icc α β ↦
        (⟨fun t : Icc α β ↦ ODE.nonautFlow F_cut α β x₀ r.1 t,
          ContinuousOn.comp_continuous
            (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip r.1)
            continuous_subtype_val fun t ↦ t.2⟩ : C(Icc α β, Fin n → ℝ)) r.2) :=
      continuous_eval.comp ((hpath.continuous.comp continuous_fst).prodMk continuous_snd)
    exact hcomp.comp ((continuous_snd.comp continuous_subtype_val).prodMk
      ((continuous_projIcc (h := hab_le)).comp (continuous_fst.comp continuous_subtype_val)))
  have hslice : Tendsto (fun q : D ↦ (x₀, q.1.2))
      (𝓝 ⟨(s₀, γ₀), ⟨hs₀, mem_univ _⟩⟩) (𝓝 (x₀, γ₀)) :=
    tendsto_const_nhds.prodMk_nhds
      ((continuous_snd.comp continuous_subtype_val).continuousAt)
  have hev_prod : (fun q : D ↦ jetVec n (ivpSol n f a b x₀ q.1.2) q.1.1) =ᶠ[
      𝓝 ⟨(s₀, γ₀), ⟨hs₀, mem_univ _⟩⟩]
      fun q : D ↦ ODE.nonautFlow F_cut α β x₀ q.1.2 (projIcc α β hab_le q.1.1) := by
    have hs_nhds : ∀ᶠ q : D in 𝓝 ⟨(s₀, γ₀), ⟨hs₀, mem_univ _⟩⟩, q.1.1 ∈ Icc α β :=
      ((continuous_fst.comp continuous_subtype_val).continuousAt).eventually
        (Icc_mem_nhds hs₀_oo.1 hs₀_oo.2)
    filter_upwards [hs_nhds, hslice.eventually hev] with q hq1 hq2
    rw [hq2.2 q.1.1 hq1, projIcc_of_mem hab_le hq1]
  exact hflow_cont.continuousAt.congr_of_eventuallyEq hev_prod

/-- Uniform convergence of `jetVec n (ivpSol n f a b x₀ γ)` to `jetVec n (ivpSol n f a b x₀ γ₀)`
on any compact subinterval `Icc α β ⊆ Ioo a b` as `γ → γ₀`. -/
theorem tendstoUniformlyOn_jetVec_ivpSol {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ α β : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hαβ : Icc α β ⊆ Ioo a b) (γ₀ : Fin n → ℝ) :
    TendstoUniformlyOn (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ))
      (jetVec n (ivpSol n f a b x₀ γ₀)) (𝓝 γ₀) (Icc α β) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hle : α ≤ β
  · let α' : ℝ := (a + min x₀ α) / 2
    let β' : ℝ := (max x₀ β + b) / 2
    have hmin : a < min x₀ α := lt_min hx₀.1 (hαβ ⟨le_rfl, hle⟩).1
    have hmax : max x₀ β < b := max_lt hx₀.2 (hαβ ⟨hle, le_rfl⟩).2
    have hαβ' : Icc α' β' ⊆ Ioo a b := by
      rintro t ⟨ht1, ht2⟩
      dsimp only [α', β'] at ht1 ht2
      exact ⟨by linarith, by linarith⟩
    have hx₀_oo : x₀ ∈ Ioo α' β' := by
      dsimp only [α', β']
      exact ⟨by linarith [min_le_left x₀ α], by linarith [le_max_left x₀ β]⟩
    have hsub : Icc α β ⊆ Icc α' β' := by
      rintro t ⟨ht1, ht2⟩
      dsimp only [α', β']
      exact ⟨by linarith [min_le_right x₀ α], by linarith [le_max_right x₀ β]⟩
    obtain ⟨R, _, _, hev⟩ :=
      jetVec_ivpSol_eventually_eq_nonautFlow hn hI hII hIII hαβ' hx₀_oo γ₀
    obtain ⟨hF_cont, hF_smooth, hF_iter, _, hF_lip⟩ := cutoffCompanionField_regular hI hII hαβ'
    let F_cut := cutoffCompanionField n f R
    let path : (Fin n → ℝ) → C(Icc α' β', Fin n → ℝ) := fun γ ↦
      ⟨fun t : Icc α' β' ↦ ODE.nonautFlow F_cut α' β' x₀ γ t,
        ContinuousOn.comp_continuous
          (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip γ)
          continuous_subtype_val fun t ↦ t.2⟩
    have hpath : ContDiff ℝ (0 + 1 : ℕ) path :=
      ODE.contDiff_nonautFlow_path (n := 0) (Ioo_subset_Icc_self hx₀_oo)
        hF_cont (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
        (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip
    have hslice : Tendsto (fun γ : Fin n → ℝ ↦ (x₀, γ)) (𝓝 γ₀) (𝓝 (x₀, γ₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hγ₀_mem := mem_of_mem_nhds hev
    filter_upwards [hslice.eventually hev,
      Metric.tendsto_nhds.mp hpath.continuous.continuousAt ε hε] with γ hγ hdist s hs
    have hs' := hsub hs
    have hp0 : path γ₀ ⟨s, hs'⟩ = ODE.nonautFlow F_cut α' β' x₀ γ₀ s := rfl
    have hp1 : path γ ⟨s, hs'⟩ = ODE.nonautFlow F_cut α' β' x₀ γ s := rfl
    rw [hγ₀_mem.2 s hs', hγ.2 s hs', ← hp0, ← hp1, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist ⟨s, hs'⟩).trans_lt hdist
  · push Not at hle
    filter_upwards with γ s hs
    exfalso
    linarith [hs.1, hs.2]

private lemma continuousOn_ivpSol_primitive {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ ∫ s in x₀..q.1, ivpSol n f a b x₀ q.2 s)
      (Ioo a b ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨⟨ξ₀, γ₀⟩, ⟨hξ₀, _⟩⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let α : ℝ := (a + min x₀ ξ₀) / 2
  let β : ℝ := (max x₀ ξ₀ + b) / 2
  obtain ⟨hαβ, hx₀_oo, hξ₀_oo⟩ := subinterval_mem_Ioo hx₀ hξ₀
  have hcont₀ : ContinuousOn (ivpSol n f a b x₀ γ₀) (Icc α β) :=
    ((isNthOrderODESol_ivpSol hIII hx₀ γ₀).1.continuousOn).mono hαβ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀
  set M₀ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM₀_bound : ∀ t ∈ Icc α β, ‖ivpSol n f a b x₀ γ₀ t‖ ≤ M₀ := fun t ht ↦
    (hM t ht).trans (le_max_left M 0)
  have hL_pos : 0 < |β - α| + 1 := by positivity
  have hη_pos : 0 < ε / (2 * (|β - α| + 1)) := by positivity
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_jetVec_ivpSol hn hI hII hIII hx₀ hαβ γ₀)
    (ε / (2 * (|β - α| + 1))) hη_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds hξ₀_oo.1 hξ₀_oo.2)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_unif⟩ := Metric.mem_nhds_iff.mp hunif
  set δ := min (min δ₁ δ₂) (ε / (2 * (M₀ + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
  refine ⟨δ, hδ_pos, fun ⟨⟨ξ, γ⟩, ⟨hξ, _⟩⟩ hdist ↦ ?_⟩
  have hξ_dist : dist ξ ξ₀ < δ := (le_max_left _ _).trans_lt hdist
  have hγ_dist : dist γ γ₀ < δ := (le_max_right _ _).trans_lt hdist
  have hξ_cc : ξ ∈ Icc α β := hδ₁_sub (hξ_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hγ_unif := hδ₂_unif (hγ_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h_int_eq : (∫ s in x₀..ξ, ivpSol n f a b x₀ γ s) - ∫ s in x₀..ξ₀, ivpSol n f a b x₀ γ₀ s =
      (∫ s in x₀..ξ, (ivpSol n f a b x₀ γ s - ivpSol n f a b x₀ γ₀ s)) +
        ∫ s in ξ₀..ξ, ivpSol n f a b x₀ γ₀ s := by
    have hi1 : IntervalIntegrable (ivpSol n f a b x₀ γ) volume x₀ ξ :=
      ((((isNthOrderODESol_ivpSol hIII hx₀ γ).1.continuousOn).mono hαβ).mono
        (ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hx₀_oo) hξ_cc)).intervalIntegrable
    have hi2 : IntervalIntegrable (ivpSol n f a b x₀ γ₀) volume x₀ ξ :=
      (hcont₀.mono
        (ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hx₀_oo) hξ_cc)).intervalIntegrable
    have hi3 : IntervalIntegrable (ivpSol n f a b x₀ γ₀) volume x₀ ξ₀ :=
      (hcont₀.mono (ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hx₀_oo)
        (Ioo_subset_Icc_self hξ₀_oo))).intervalIntegrable
    have hi4 : IntervalIntegrable (ivpSol n f a b x₀ γ₀) volume ξ₀ ξ :=
      (hcont₀.mono
        (ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hξ₀_oo) hξ_cc)).intervalIntegrable
    have hsplit : (∫ s in x₀..ξ, ivpSol n f a b x₀ γ₀ s) =
        (∫ s in x₀..ξ₀, ivpSol n f a b x₀ γ₀ s) + ∫ s in ξ₀..ξ, ivpSol n f a b x₀ γ₀ s :=
      (intervalIntegral.integral_add_adjacent_intervals hi3 hi4).symm
    rw [intervalIntegral.integral_sub hi1 hi2, hsplit]
    ring
  change ‖(∫ s in x₀..ξ, ivpSol n f a b x₀ γ s) - ∫ s in x₀..ξ₀, ivpSol n f a b x₀ γ₀ s‖ < ε
  rw [h_int_eq]
  have h_b1 : ‖∫ s in x₀..ξ, (ivpSol n f a b x₀ γ s - ivpSol n f a b x₀ γ₀ s)‖ ≤
      (ε / (2 * (|β - α| + 1))) * |ξ - x₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s (hs : s ∈ uIoc x₀ ξ) ↦ ?_
    have hs_cc : s ∈ Icc α β := uIcc_subset_Icc (Ioo_subset_Icc_self hx₀_oo) hξ_cc
      (uIoc_subset_uIcc hs)
    have hcomp : ‖(jetVec n (ivpSol n f a b x₀ γ₀) s -
        jetVec n (ivpSol n f a b x₀ γ) s) ⟨0, hn⟩‖ ≤ ε / (2 * (|β - α| + 1)) :=
      (norm_le_pi_norm (jetVec n (ivpSol n f a b x₀ γ₀) s -
        jetVec n (ivpSol n f a b x₀ γ) s) ⟨0, hn⟩).trans (by
        simpa only [dist_eq_norm] using (hγ_unif s hs_cc).le)
    simpa only [Pi.sub_apply, jetVec_apply, Fin.val_zero, iteratedDeriv_zero,
      Real.norm_eq_abs, abs_sub_comm] using hcomp
  have h_b2 : ‖∫ s in ξ₀..ξ, ivpSol n f a b x₀ γ₀ s‖ ≤ M₀ * |ξ - ξ₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s (hs : s ∈ uIoc ξ₀ ξ) ↦ ?_
    exact hM₀_bound s (uIcc_subset_Icc (Ioo_subset_Icc_self hξ₀_oo) hξ_cc (uIoc_subset_uIcc hs))
  have h_len : |ξ - x₀| ≤ |β - α| + 1 := by
    have h1 : α ≤ ξ := hξ_cc.1
    have h2 : ξ ≤ β := hξ_cc.2
    have h3 : α ≤ x₀ := hx₀_oo.1.le
    have h4 : x₀ ≤ β := hx₀_oo.2.le
    have h5 : |ξ - x₀| ≤ β - α := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [le_abs_self (β - α)]
  have h_t1 : (ε / (2 * (|β - α| + 1))) * |ξ - x₀| ≤ ε / 2 := by
    calc (ε / (2 * (|β - α| + 1))) * |ξ - x₀|
        ≤ (ε / (2 * (|β - α| + 1))) * (|β - α| + 1) := by gcongr
      _ = ε / 2 := by field_simp [hL_pos.ne']
  have h_t2 : M₀ * |ξ - ξ₀| < ε / 2 := by
    have hξ_lt : |ξ - ξ₀| < ε / (2 * (M₀ + 1)) := by
      rw [← Real.dist_eq]
      exact hξ_dist.trans_le (min_le_right _ _)
    calc M₀ * |ξ - ξ₀|
        < (M₀ + 1) * (ε / (2 * (M₀ + 1))) := by
          nlinarith [abs_nonneg (ξ - ξ₀), show 0 < ε / (2 * (M₀ + 1)) by positivity]
      _ = ε / 2 := by field_simp [show M₀ + 1 ≠ 0 by linarith]
  linarith [norm_add_le (∫ s in x₀..ξ, (ivpSol n f a b x₀ γ s - ivpSol n f a b x₀ γ₀ s))
    (∫ s in ξ₀..ξ, ivpSol n f a b x₀ γ₀ s)]

/-- Joint continuity of `(ξ, Δ, ρ, γ) ↦ ∫ s in ξ..Δ, ρ * ivpSol n f a b x₀ γ s` on
`Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ`. -/
theorem continuousOn_ivpSol_integral {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ ∫ s in q.1..q.2.1, q.2.2.1 * ivpSol n f a b x₀ q.2.2.2 s)
      (Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ) := by
  have hprim := continuousOn_ivpSol_primitive hn hI hII hIII hx₀
  have h_eq : EqOn
      (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ ∫ s in q.1..q.2.1, q.2.2.1 * ivpSol n f a b x₀ q.2.2.2 s)
      (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦
        q.2.2.1 * ((∫ s in x₀..q.2.1, ivpSol n f a b x₀ q.2.2.2 s) -
          (∫ s in x₀..q.1, ivpSol n f a b x₀ q.2.2.2 s)))
      (Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ) := by
    rintro ⟨ξ, Δ, ρ, γ⟩ ⟨hξ, hΔ, _, _⟩
    dsimp only
    have hcont_γ := (isNthOrderODESol_ivpSol hIII hx₀ γ).1.continuousOn
    have hi1 : IntervalIntegrable (ivpSol n f a b x₀ γ) volume ξ x₀ :=
      (hcont_γ.mono (ordConnected_Ioo.uIcc_subset hξ hx₀)).intervalIntegrable
    have hi2 : IntervalIntegrable (ivpSol n f a b x₀ γ) volume x₀ Δ :=
      (hcont_γ.mono (ordConnected_Ioo.uIcc_subset hx₀ hΔ)).intervalIntegrable
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_symm x₀ ξ]
    ring
  refine ContinuousOn.congr ?_ h_eq
  have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ q.2.2.1)
      (Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
  have h2 : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ ∫ s in x₀..q.2.1, ivpSol n f a b x₀ q.2.2.2 s)
      (Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ) :=
    hprim.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
      fun _ hq ↦ ⟨hq.2.1, mem_univ _⟩
  have h3 : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × (Fin n → ℝ) ↦ ∫ s in x₀..q.1, ivpSol n f a b x₀ q.2.2.2 s)
      (Ioo a b ×ˢ Ioo a b ×ˢ univ ×ˢ univ) :=
    hprim.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
      fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  exact h1.mul (h2.sub h3)

end JointContinuity

/-! ### 3. Continuous Dependence on Boundary Conditions (, `main.tex:177-190`) -/

section ContinuousDependenceTheorem

/-- **Theorem `\ref{contdep}`** (`main.tex:177-190`): assuming `(i)–(iii)` on `(a, b)`, a solution
`y` of `(\ref{eq1})` on `(a, b)`, and local uniqueness `(iv)` around `(x, c, d, p)` (as in
Henderson–Karna–Tisdell 2005), there exists `δ > 0` such that for all perturbed boundary data
`(t, ξ, Δ, ρ, y_bc)` within `δ` of `(x, c, d, p, boundaryEval k hk m x c d p y)`:
1. there exists a solution `y_δ` of `(\ref{eq1})` on `(a, b)` satisfying
   `SatisfiesBoundaryConds k hk m t ξ Δ ρ y_bc y_δ`;
2. `y_δ` is unique on `(a, b)` among solutions of `(\ref{eq1})` satisfying those boundary
   conditions; and
3. for every compact subinterval `[α, β] ⊂ (a, b)` and every `0 ≤ i ≤ n - 1`,
   `iteratedDeriv i y_δ` converges uniformly to `iteratedDeriv i y` on `[α, β]` as
   `(t, ξ, Δ, ρ, y_bc) → (x, c, d, p, boundaryEval k hk m x c d p y)`. -/
theorem continuous_dependence {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hIV_nhds : ∀ᶠ q : (Fin k → ℝ) × ℝ × ℝ × ℝ in 𝓝 (x, c, d, p),
      SatisfiesCondIV n f a b k hk m q.1 q.2.1 q.2.2.1 q.2.2.2)
    {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y) :
    ∃ δ > 0,
      (∀ (t : Fin k → ℝ) (ξ Δ ρ : ℝ) (y_bc : BoundaryVec k m),
        dist t x < δ → dist ξ c < δ → dist Δ d < δ → dist ρ p < δ →
        (∀ (j : Fin k) (i : Fin (m j)),
          dist (y_bc j i) (boundaryEval k hk m x c d p y j i) < δ) →
        ∃ y_δ : ℝ → ℝ,
          IsNthOrderODESol n f a b y_δ ∧
          SatisfiesBoundaryConds k hk m t ξ Δ ρ y_bc y_δ ∧
          ∀ z : ℝ → ℝ, IsNthOrderODESol n f a b z →
            SatisfiesBoundaryConds k hk m t ξ Δ ρ y_bc z → EqOn z y_δ (Ioo a b)) ∧
      ∀ {α β : ℝ}, Icc α β ⊆ Ioo a b → ∀ i : Fin n, ∀ ε > 0,
        ∃ δ' > 0, δ' ≤ δ ∧
          ∀ (t : Fin k → ℝ) (ξ Δ ρ : ℝ) (y_bc : BoundaryVec k m) (y_δ : ℝ → ℝ),
            dist t x < δ' → dist ξ c < δ' → dist Δ d < δ' → dist ρ p < δ' →
            (∀ (j : Fin k) (i : Fin (m j)),
              dist (y_bc j i) (boundaryEval k hk m x c d p y j i) < δ') →
            IsNthOrderODESol n f a b y_δ →
            SatisfiesBoundaryConds k hk m t ξ Δ ρ y_bc y_δ →
            ∀ s ∈ Icc α β, dist (iteratedDeriv (i : ℕ) y_δ s) (iteratedDeriv (i : ℕ) y s) < ε := by
  let j₀ : Fin k := ⟨0, by omega⟩
  let x₀ : ℝ := x j₀
  have hx₀ : x₀ ∈ Ioo a b := hx j₀
  let γ₀ : Fin n → ℝ := jetVec n y x₀
  have hy_eq_ivp : EqOn y (ivpSol n f a b x₀ γ₀) (Ioo a b) :=
    eqOn_ivpSol_of_isNthOrderODESol hI hII hIII hx₀ hy
  have hy_bc_eq : boundaryEval k hk m x c d p y =
      boundaryEval k hk m x c d p (ivpSol n f a b x₀ γ₀) := by
    ext j i
    simp only [boundaryEval]
    split_ifs with hlt
    · exact ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hx j).1 (hx j).2) hy_eq_ivp).iteratedDeriv
        (i : ℕ)).eq_of_nhds
    · have h1 := ((Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds (hx ⟨k - 1, by omega⟩).1 (hx ⟨k - 1, by omega⟩).2)
        hy_eq_ivp).iteratedDeriv (i : ℕ)).eq_of_nhds
      have h2 : ∫ s in c..d, p * y s = ∫ s in c..d, p * ivpSol n f a b x₀ γ₀ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [hy_eq_ivp (ordConnected_Ioo.uIcc_subset hc hd hs)]
      rw [h1, h2]
  let pack := boundaryPackCLE m hm
  let E := (Fin k → ℝ) × ℝ × ℝ × ℝ × (Fin n → ℝ)
  let shoot : E → E := fun q ↦
    (q.1, q.2.1, q.2.2.1, q.2.2.2.1,
      pack (boundaryEval k hk m q.1 q.2.1 q.2.2.1 q.2.2.2.1 (ivpSol n f a b x₀ q.2.2.2.2)))
  let W_dom : Set ((Fin k → ℝ) × ℝ × ℝ × ℝ) :=
    {r | (∀ j : Fin k, r.1 j ∈ Ioo a b) ∧ r.2.1 ∈ Ioo a b ∧ r.2.2.1 ∈ Ioo a b}
  have hW_open : IsOpen W_dom := by
    have h1 : IsOpen {r : (Fin k → ℝ) × ℝ × ℝ × ℝ | ∀ j : Fin k, r.1 j ∈ Ioo a b} := by
      have hset : {r : (Fin k → ℝ) × ℝ × ℝ × ℝ | ∀ j : Fin k, r.1 j ∈ Ioo a b} =
          ⋂ j ∈ (Finset.univ : Finset (Fin k)),
            {r : (Fin k → ℝ) × ℝ × ℝ × ℝ | r.1 j ∈ Ioo a b} := by
        ext r; simp
      rw [hset]
      exact isOpen_biInter_finset fun j _ ↦
        isOpen_Ioo.preimage ((continuous_apply j).comp continuous_fst)
    have h2 : IsOpen {r : (Fin k → ℝ) × ℝ × ℝ × ℝ | r.2.1 ∈ Ioo a b} :=
      isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsOpen {r : (Fin k → ℝ) × ℝ × ℝ × ℝ | r.2.2.1 ∈ Ioo a b} :=
      isOpen_Ioo.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
    exact h1.inter (h2.inter h3)
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ :=
    _root_.mem_nhds_iff.mp (hIV_nhds.and (hW_open.mem_nhds ⟨hx, hc, hd⟩))
  let projParam : E → (Fin k → ℝ) × ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1)
  have hproj_cont : Continuous projParam :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd.fst))
  let U : Set E := projParam ⁻¹' V
  have hU_open : IsOpen U := hV_open.preimage hproj_cont
  let q₀ : E := (x, c, d, p, γ₀)
  have hq₀_U : q₀ ∈ U := hV_mem
  have hjet_cont := continuousOn_jetVec_ivpSol hn hI hII hIII hx₀
  have hint_cont := continuousOn_ivpSol_integral hn hI hII hIII hx₀
  have hshoot_cont : ContinuousOn shoot U := by
    refine continuousOn_fst.prodMk (continuousOn_snd.fst.prodMk
      (continuousOn_snd.snd.fst.prodMk (continuousOn_snd.snd.snd.fst.prodMk ?_)))
    refine pack.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]
    intro j
    rw [continuousOn_pi]
    intro i
    simp only [boundaryEval]
    split_ifs with hlt
    · have hlt_n : (i : ℕ) < n := by
        have hle_sum : m j ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      have h_eq : EqOn
          (fun q : E ↦ iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ q.2.2.2.2) (q.1 j))
          (fun q : E ↦ jetVec n (ivpSol n f a b x₀ q.2.2.2.2) (q.1 j) ⟨i, hlt_n⟩) U := by
        intro q _; simp [jetVec_apply]
      refine ContinuousOn.congr ?_ h_eq
      have hmap1 : Continuous (fun q : E ↦ (q.1 j, q.2.2.2.2)) :=
        ((continuous_apply j).comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      exact (continuous_apply ⟨i, hlt_n⟩).comp_continuousOn
        (hjet_cont.comp hmap1.continuousOn
          (fun (q : E) (hq : q ∈ U) ↦ ⟨(hV_sub hq).2.1 j, mem_univ _⟩))
    · have hlt_n : (i : ℕ) < n := by
        have hle_sum : m ⟨k - 1, by omega⟩ ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        have hj : j = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; have := j.isLt; omega)
        have hi : (i : ℕ) < m ⟨k - 1, by omega⟩ := hj ▸ i.isLt
        omega
      have h_eq : EqOn
          (fun q : E ↦ iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ q.2.2.2.2) (q.1 ⟨k - 1, by omega⟩) +
            ∫ s in q.2.1..q.2.2.1, q.2.2.2.1 * ivpSol n f a b x₀ q.2.2.2.2 s)
          (fun q : E ↦ jetVec n (ivpSol n f a b x₀ q.2.2.2.2) (q.1 ⟨k - 1, by omega⟩) ⟨i, hlt_n⟩ +
            ∫ s in q.2.1..q.2.2.1, q.2.2.2.1 * ivpSol n f a b x₀ q.2.2.2.2 s) U := by
        intro q _; simp [jetVec_apply]
      refine ContinuousOn.congr ?_ h_eq
      have hmap2 : Continuous (fun q : E ↦ (q.1 ⟨k - 1, by omega⟩, q.2.2.2.2)) :=
        ((continuous_apply (⟨k - 1, by omega⟩ : Fin k)).comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have hterm1 : ContinuousOn
          (fun q : E ↦
            jetVec n (ivpSol n f a b x₀ q.2.2.2.2) (q.1 ⟨k - 1, by omega⟩) ⟨i, hlt_n⟩) U :=
        (continuous_apply ⟨i, hlt_n⟩).comp_continuousOn
          (hjet_cont.comp hmap2.continuousOn
            (fun (q : E) (hq : q ∈ U) ↦ ⟨(hV_sub hq).2.1 ⟨k - 1, by omega⟩, mem_univ _⟩))
      have hterm2 : ContinuousOn
          (fun q : E ↦ ∫ s in q.2.1..q.2.2.1, q.2.2.2.1 * ivpSol n f a b x₀ q.2.2.2.2 s) U :=
        hint_cont.comp (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
          (continuous_snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd))).continuousOn
          (fun (q : E) (hq : q ∈ U) ↦
            ⟨(hV_sub hq).2.2.1, (hV_sub hq).2.2.2, mem_univ _, mem_univ _⟩)
      exact hterm1.add hterm2
  have hshoot_inj : InjOn shoot U := by
    rintro ⟨t₁, ξ₁, Δ₁, ρ₁, γ₁⟩ hq₁ ⟨t₂, ξ₂, Δ₂, ρ₂, γ₂⟩ hq₂ heq
    have ht : t₁ = t₂ := congrArg Prod.fst heq
    have hξ : ξ₁ = ξ₂ := congrArg (fun z : E ↦ z.2.1) heq
    have hΔ : Δ₁ = Δ₂ := congrArg (fun z : E ↦ z.2.2.1) heq
    have hρ : ρ₁ = ρ₂ := congrArg (fun z : E ↦ z.2.2.2.1) heq
    subst ht hξ hΔ hρ
    have hbc_pack : pack (boundaryEval k hk m t₁ ξ₁ Δ₁ ρ₁ (ivpSol n f a b x₀ γ₁)) =
        pack (boundaryEval k hk m t₁ ξ₁ Δ₁ ρ₁ (ivpSol n f a b x₀ γ₂)) :=
      congrArg (fun z : E ↦ z.2.2.2.2) heq
    have hbc : boundaryEval k hk m t₁ ξ₁ Δ₁ ρ₁ (ivpSol n f a b x₀ γ₁) =
        boundaryEval k hk m t₁ ξ₁ Δ₁ ρ₁ (ivpSol n f a b x₀ γ₂) :=
      pack.injective hbc_pack
    have hIV₁ := (hV_sub hq₁).1
    have hsol₁ := isNthOrderODESol_ivpSol hIII hx₀ γ₁
    have hsol₂ := isNthOrderODESol_ivpSol hIII hx₀ γ₂
    have heq_sol : EqOn (ivpSol n f a b x₀ γ₁) (ivpSol n f a b x₀ γ₂) (Ioo a b) := by
      refine hIV₁ _ _ hsol₁ hsol₂ (fun j hlt i ↦ ?_) (fun i ↦ ?_)
      · have h := congrFun (congrFun hbc j) i
        simpa only [boundaryEval, hlt, ↓reduceIte] using h
      · have h := congrFun (congrFun hbc ⟨k - 1, by omega⟩) i
        have hnot : ¬ (k - 1 < k - 1) := lt_irrefl _
        simpa only [boundaryEval, hnot, ↓reduceIte] using h
    have hγ : γ₁ = γ₂ := by
      have hev_x₀ : ivpSol n f a b x₀ γ₁ =ᶠ[𝓝 x₀] ivpSol n f a b x₀ γ₂ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) heq_sol
      rw [← jetVec_ivpSol_self hIII hx₀ γ₁, ← jetVec_ivpSol_self hIII hx₀ γ₂]
      ext i
      simp only [jetVec_apply]
      exact (hev_x₀.iteratedDeriv (i : ℕ)).eq_of_nhds
    subst hγ
    rfl
  -- Helper: for any open ball `Metric.ball q₀ r ⊆ U` (`r > 0`), `shoot '' Metric.ball q₀ r` is open
  -- and contains `shoot q₀`, so there is `δ_r > 0` such that any perturbed `(t, ξ, Δ, ρ, y_bc)`
  -- within `δ_r` yields a unique solution `y_δ = ivpSol n f a b x₀ γ` with `dist γ γ₀ < r`.
  have h_ball_lemma : ∀ r > 0, Metric.ball q₀ r ⊆ U →
      ∃ δ_r > 0,
        ∀ (t : Fin k → ℝ) (ξ Δ ρ : ℝ) (y_bc : BoundaryVec k m),
          dist t x < δ_r → dist ξ c < δ_r → dist Δ d < δ_r → dist ρ p < δ_r →
          (∀ (j : Fin k) (i : Fin (m j)),
            dist (y_bc j i) (boundaryEval k hk m x c d p y j i) < δ_r) →
          ∃ γ : Fin n → ℝ,
            dist γ γ₀ < r ∧
            SatisfiesBoundaryConds k hk m t ξ Δ ρ y_bc (ivpSol n f a b x₀ γ) ∧
            ∀ z : ℝ → ℝ, IsNthOrderODESol n f a b z →
              SatisfiesBoundaryConds k hk m t ξ Δ ρ y_bc z →
              EqOn z (ivpSol n f a b x₀ γ) (Ioo a b) := by
    intro r hr hsub_U
    have himg_open : IsOpen (shoot '' Metric.ball q₀ r) :=
      IsOpen.image_of_continuousOn_of_injOn (E := E)
        (Metric.isOpen_ball (x := q₀) (ε := r))
        (hshoot_cont.mono hsub_U) (hshoot_inj.mono hsub_U) rfl
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp
      (himg_open.mem_nhds ⟨q₀, Metric.mem_ball_self hr, rfl⟩)
    have hpack_cont : Continuous (fun z : BoundaryVec k m ↦ pack z) := pack.continuous
    obtain ⟨η_bc, hη_bc_pos, hη_bc_bound⟩ := Metric.continuousAt_iff.mp
      (hpack_cont.continuousAt (x := boundaryEval k hk m x c d p y)) η hη_pos
    set δ_r := min η η_bc
    have hδ_r_pos : 0 < δ_r := lt_min hη_pos hη_bc_pos
    refine ⟨δ_r, hδ_r_pos, fun t ξ Δ ρ y_bc ht hξ hΔ hρ hy_bc ↦ ?_⟩
    have hbc_dist : dist y_bc (boundaryEval k hk m x c d p y) < η_bc := by
      rw [dist_pi_lt_iff (lt_of_lt_of_le hδ_r_pos (min_le_right _ _))]
      intro j
      rw [dist_pi_lt_iff (lt_of_lt_of_le hδ_r_pos (min_le_right _ _))]
      intro i
      exact (hy_bc j i).trans_le (min_le_right _ _)
    have htarget_ball : (t, ξ, Δ, ρ, pack y_bc) ∈ Metric.ball (shoot q₀) η := by
      rw [Metric.mem_ball]
      simp only [shoot, q₀, ← hy_bc_eq, Prod.dist_eq, max_lt_iff]
      exact ⟨ht.trans_le (min_le_left _ _), hξ.trans_le (min_le_left _ _),
        hΔ.trans_le (min_le_left _ _), hρ.trans_le (min_le_left _ _), hη_bc_bound hbc_dist⟩
    obtain ⟨⟨t', ξ', Δ', ρ', γ⟩, hmem_ball, hshoot_eq⟩ := hη_sub htarget_ball
    have ht' : t' = t := congrArg Prod.fst hshoot_eq
    have hξ' : ξ' = ξ := congrArg (fun z : E ↦ z.2.1) hshoot_eq
    have hΔ' : Δ' = Δ := congrArg (fun z : E ↦ z.2.2.1) hshoot_eq
    have hρ' : ρ' = ρ := congrArg (fun z : E ↦ z.2.2.2.1) hshoot_eq
    subst t' ξ' Δ' ρ'
    have hpack_eq : pack (boundaryEval k hk m t ξ Δ ρ (ivpSol n f a b x₀ γ)) = pack y_bc :=
      congrArg (fun z : E ↦ z.2.2.2.2) hshoot_eq
    have hbc_eq : boundaryEval k hk m t ξ Δ ρ (ivpSol n f a b x₀ γ) = y_bc :=
      pack.injective hpack_eq
    have hγ_dist : dist γ γ₀ < r := by
      rw [Metric.mem_ball] at hmem_ball
      exact (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt
        ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hmem_ball)))
    have hIV_t : SatisfiesCondIV n f a b k hk m t ξ Δ ρ := (hV_sub (hsub_U hmem_ball)).1
    refine ⟨γ, hγ_dist,
      (satisfiesBoundaryConds_iff_boundaryEval_eq k hk m t ξ Δ ρ y_bc _).mpr hbc_eq,
      fun z hz hbc_z ↦ ?_⟩
    rw [satisfiesBoundaryConds_iff] at hbc_z
    refine hIV_t z (ivpSol n f a b x₀ γ) hz (isNthOrderODESol_ivpSol hIII hx₀ γ)
      (fun j hlt i ↦ ?_) (fun i ↦ ?_)
    · rw [hbc_z.1 j hlt i]
      have h := congrFun (congrFun hbc_eq j) i
      simpa only [boundaryEval, hlt, ↓reduceIte] using h.symm
    · rw [hbc_z.2 i]
      have h := congrFun (congrFun hbc_eq ⟨k - 1, by omega⟩) i
      have hnot : ¬ (k - 1 < k - 1) := lt_irrefl _
      simpa only [boundaryEval, hnot, ↓reduceIte] using h.symm
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hq₀_U)
  obtain ⟨δ, hδ_pos, hδ_main⟩ := h_ball_lemma r₀ hr₀_pos hr₀_sub
  refine ⟨δ, hδ_pos, fun t ξ Δ ρ y_bc ht hξ hΔ hρ hy_bc ↦ ?_, ?_⟩
  · obtain ⟨γ, _, hbc_γ, huniq_γ⟩ := hδ_main t ξ Δ ρ y_bc ht hξ hΔ hρ hy_bc
    exact ⟨ivpSol n f a b x₀ γ, isNthOrderODESol_ivpSol hIII hx₀ γ, hbc_γ, huniq_γ⟩
  · intro α β hαβ i ε hε
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_jetVec_ivpSol hn hI hII hIII hx₀ hαβ γ₀) ε hε
    obtain ⟨r₁, hr₁_pos, hr₁_unif⟩ := Metric.mem_nhds_iff.mp hunif
    set r' := min r₀ r₁
    have hr'_pos : 0 < r' := lt_min hr₀_pos hr₁_pos
    have hr'_sub : Metric.ball q₀ r' ⊆ U :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
    obtain ⟨δ₁, hδ₁_pos, hδ₁_main⟩ := h_ball_lemma r' hr'_pos hr'_sub
    set δ' := min δ δ₁
    refine ⟨δ', lt_min hδ_pos hδ₁_pos, min_le_left _ _,
      fun t ξ Δ ρ y_bc y_δ ht hξ hΔ hρ hy_bc hy_δ hbc_δ s hs ↦ ?_⟩
    obtain ⟨γ, hγ_dist, _, huniq_γ⟩ := hδ₁_main t ξ Δ ρ y_bc
      (ht.trans_le (min_le_right _ _)) (hξ.trans_le (min_le_right _ _))
      (hΔ.trans_le (min_le_right _ _)) (hρ.trans_le (min_le_right _ _))
      (fun j r ↦ (hy_bc j r).trans_le (min_le_right _ _))
    have hy_δ_eq : EqOn y_δ (ivpSol n f a b x₀ γ) (Ioo a b) := huniq_γ y_δ hy_δ hbc_δ
    have h_deriv_δ : iteratedDeriv (i : ℕ) y_δ s = iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ γ) s :=
      ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hαβ hs).1 (hαβ hs).2) hy_δ_eq).iteratedDeriv
        (i : ℕ)).eq_of_nhds
    have h_deriv_y : iteratedDeriv (i : ℕ) y s = iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ γ₀) s :=
      ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hαβ hs).1 (hαβ hs).2) hy_eq_ivp).iteratedDeriv
        (i : ℕ)).eq_of_nhds
    rw [h_deriv_δ, h_deriv_y]
    have hcomp : ‖(jetVec n (ivpSol n f a b x₀ γ₀) s -
        jetVec n (ivpSol n f a b x₀ γ) s) i‖ < ε :=
      (norm_le_pi_norm (jetVec n (ivpSol n f a b x₀ γ₀) s -
        jetVec n (ivpSol n f a b x₀ γ) s) i).trans_lt (by
        simpa only [dist_eq_norm] using hr₁_unif (hγ_dist.trans_le (min_le_right _ _)) s hs)
    simpa only [Pi.sub_apply, jetVec_apply, Real.norm_eq_abs, dist_eq_norm,
      norm_sub_rev] using hcomp

/-- Fixed-node version of Theorem `\ref{contdep}`: assuming Condition `(iv)` only at the single
tuple `(x, c, d, p)`, small perturbations of the boundary values `y_{ij}` alone yield unique
solutions converging uniformly with derivatives `0 ≤ i ≤ n - 1` on every `[α, β] ⊂ (a, b)`. -/
theorem continuous_dependence_fixed_nodes {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (m : Fin k → ℕ) (hm : ∑ j : Fin k, m j = n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Ioo a b)
    {c d p : ℝ} (hc : c ∈ Ioo a b) (hd : d ∈ Ioo a b)
    (hIV : SatisfiesCondIV n f a b k hk m x c d p)
    {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y) :
    ∃ δ > 0,
      (∀ y_bc : BoundaryVec k m,
        (∀ (j : Fin k) (i : Fin (m j)),
          dist (y_bc j i) (boundaryEval k hk m x c d p y j i) < δ) →
        ∃ y_δ : ℝ → ℝ,
          IsNthOrderODESol n f a b y_δ ∧
          SatisfiesBoundaryConds k hk m x c d p y_bc y_δ ∧
          ∀ z : ℝ → ℝ, IsNthOrderODESol n f a b z →
            SatisfiesBoundaryConds k hk m x c d p y_bc z → EqOn z y_δ (Ioo a b)) ∧
      ∀ {α β : ℝ}, Icc α β ⊆ Ioo a b → ∀ i : Fin n, ∀ ε > 0,
        ∃ δ' > 0, δ' ≤ δ ∧
          ∀ (y_bc : BoundaryVec k m) (y_δ : ℝ → ℝ),
            (∀ (j : Fin k) (i : Fin (m j)),
              dist (y_bc j i) (boundaryEval k hk m x c d p y j i) < δ') →
            IsNthOrderODESol n f a b y_δ →
            SatisfiesBoundaryConds k hk m x c d p y_bc y_δ →
            ∀ s ∈ Icc α β, dist (iteratedDeriv (i : ℕ) y_δ s) (iteratedDeriv (i : ℕ) y s) < ε := by
  let j₀ : Fin k := ⟨0, by omega⟩
  let x₀ : ℝ := x j₀
  have hx₀ : x₀ ∈ Ioo a b := hx j₀
  let γ₀ : Fin n → ℝ := jetVec n y x₀
  have hy_eq_ivp : EqOn y (ivpSol n f a b x₀ γ₀) (Ioo a b) :=
    eqOn_ivpSol_of_isNthOrderODESol hI hII hIII hx₀ hy
  have hy_bc_eq : boundaryEval k hk m x c d p y =
      boundaryEval k hk m x c d p (ivpSol n f a b x₀ γ₀) := by
    ext j i
    simp only [boundaryEval]
    split_ifs with hlt
    · exact ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hx j).1 (hx j).2) hy_eq_ivp).iteratedDeriv
        (i : ℕ)).eq_of_nhds
    · have h1 := ((Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds (hx ⟨k - 1, by omega⟩).1 (hx ⟨k - 1, by omega⟩).2)
        hy_eq_ivp).iteratedDeriv (i : ℕ)).eq_of_nhds
      have h2 : ∫ s in c..d, p * y s = ∫ s in c..d, p * ivpSol n f a b x₀ γ₀ s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [hy_eq_ivp (ordConnected_Ioo.uIcc_subset hc hd hs)]
      rw [h1, h2]
  let pack := boundaryPackCLE m hm
  let shoot : (Fin n → ℝ) → (Fin n → ℝ) := fun γ ↦
    pack (boundaryEval k hk m x c d p (ivpSol n f a b x₀ γ))
  have hjet_cont := continuousOn_jetVec_ivpSol hn hI hII hIII hx₀
  have hint_cont := continuousOn_ivpSol_integral hn hI hII hIII hx₀
  have hshoot_cont : Continuous shoot := by
    refine pack.continuous.comp (continuous_pi fun j ↦ continuous_pi fun i ↦ ?_)
    simp only [boundaryEval]
    split_ifs with hlt
    · have hlt_n : (i : ℕ) < n := by
        have hle_sum : m j ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      have h_eq : (fun γ : Fin n → ℝ ↦ iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ γ) (x j)) =
          fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) (x j) ⟨i, hlt_n⟩ := by
        ext γ; simp [jetVec_apply]
      rw [h_eq]
      exact (continuous_apply ⟨i, hlt_n⟩).comp
        (hjet_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun γ ↦ ⟨hx j, mem_univ γ⟩)
    · have hlt_n : (i : ℕ) < n := by
        have hle_sum : m ⟨k - 1, by omega⟩ ≤ ∑ r : Fin k, m r :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        have hj : j = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; have := j.isLt; omega)
        have hi : (i : ℕ) < m ⟨k - 1, by omega⟩ := hj ▸ i.isLt
        omega
      have h_eq : (fun γ : Fin n → ℝ ↦
          iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ γ) (x ⟨k - 1, by omega⟩) +
            ∫ s in c..d, p * ivpSol n f a b x₀ γ s) =
          fun γ : Fin n → ℝ ↦
            jetVec n (ivpSol n f a b x₀ γ) (x ⟨k - 1, by omega⟩) ⟨i, hlt_n⟩ +
              ∫ s in c..d, p * ivpSol n f a b x₀ γ s := by
        ext γ; simp [jetVec_apply]
      rw [h_eq]
      have ht1 : Continuous (fun γ : Fin n → ℝ ↦
          jetVec n (ivpSol n f a b x₀ γ) (x ⟨k - 1, by omega⟩) ⟨i, hlt_n⟩) :=
        (continuous_apply ⟨i, hlt_n⟩).comp
          (hjet_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun γ ↦ ⟨hx ⟨k - 1, by omega⟩, mem_univ γ⟩)
      have ht2 : Continuous (fun γ : Fin n → ℝ ↦ ∫ s in c..d, p * ivpSol n f a b x₀ γ s) :=
        hint_cont.comp_continuous
          (continuous_const.prodMk
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          fun γ ↦ ⟨hc, hd, mem_univ p, mem_univ γ⟩
      exact ht1.add ht2
  have hshoot_inj : Injective shoot := by
    intro γ₁ γ₂ heq
    have hbc := pack.injective heq
    have heq_sol : EqOn (ivpSol n f a b x₀ γ₁) (ivpSol n f a b x₀ γ₂) (Ioo a b) := by
      refine hIV _ _ (isNthOrderODESol_ivpSol hIII hx₀ γ₁)
        (isNthOrderODESol_ivpSol hIII hx₀ γ₂) (fun j hlt i ↦ ?_) (fun i ↦ ?_)
      · have h := congrFun (congrFun hbc j) i
        simpa only [boundaryEval, hlt, ↓reduceIte] using h
      · have h := congrFun (congrFun hbc ⟨k - 1, by omega⟩) i
        have hnot : ¬ (k - 1 < k - 1) := lt_irrefl _
        simpa only [boundaryEval, hnot, ↓reduceIte] using h
    have hev_x₀ : ivpSol n f a b x₀ γ₁ =ᶠ[𝓝 x₀] ivpSol n f a b x₀ γ₂ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) heq_sol
    rw [← jetVec_ivpSol_self hIII hx₀ γ₁, ← jetVec_ivpSol_self hIII hx₀ γ₂]
    ext i
    simp only [jetVec_apply]
    exact (hev_x₀.iteratedDeriv (i : ℕ)).eq_of_nhds
  have h_ball : ∀ r > 0,
      ∃ δ_r > 0,
        ∀ y_bc : BoundaryVec k m,
          (∀ (j : Fin k) (i : Fin (m j)),
            dist (y_bc j i) (boundaryEval k hk m x c d p y j i) < δ_r) →
          ∃ γ : Fin n → ℝ,
            dist γ γ₀ < r ∧
            SatisfiesBoundaryConds k hk m x c d p y_bc (ivpSol n f a b x₀ γ) ∧
            ∀ z : ℝ → ℝ, IsNthOrderODESol n f a b z →
              SatisfiesBoundaryConds k hk m x c d p y_bc z →
              EqOn z (ivpSol n f a b x₀ γ) (Ioo a b) := by
    intro r hr
    have himg_open : IsOpen (shoot '' Metric.ball γ₀ r) :=
      IsOpen.image_of_continuousOn_of_injOn (E := Fin n → ℝ)
        (Metric.isOpen_ball (x := γ₀) (ε := r))
        hshoot_cont.continuousOn hshoot_inj.injOn rfl
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp
      (himg_open.mem_nhds ⟨γ₀, Metric.mem_ball_self hr, rfl⟩)
    obtain ⟨δ_r, hδ_r_pos, hδ_r_bound⟩ := Metric.continuousAt_iff.mp
      (pack.continuous.continuousAt (x := boundaryEval k hk m x c d p y)) η hη_pos
    refine ⟨δ_r, hδ_r_pos, fun y_bc hy_bc ↦ ?_⟩
    have hbc_dist : dist y_bc (boundaryEval k hk m x c d p y) < δ_r := by
      rw [dist_pi_lt_iff hδ_r_pos]
      intro j
      rw [dist_pi_lt_iff hδ_r_pos]
      exact hy_bc j
    have hmem : pack y_bc ∈ Metric.ball (shoot γ₀) η := by
      rw [Metric.mem_ball]
      simpa only [shoot, ← hy_bc_eq] using hδ_r_bound hbc_dist
    obtain ⟨γ, hγ_ball, hγ_eq⟩ := hη_sub hmem
    have hbc_eq := pack.injective hγ_eq
    refine ⟨γ, Metric.mem_ball.mp hγ_ball,
      (satisfiesBoundaryConds_iff_boundaryEval_eq k hk m x c d p y_bc _).mpr hbc_eq,
      fun z hz hbc_z ↦ ?_⟩
    rw [satisfiesBoundaryConds_iff] at hbc_z
    refine hIV z (ivpSol n f a b x₀ γ) hz (isNthOrderODESol_ivpSol hIII hx₀ γ)
      (fun j hlt i ↦ ?_) (fun i ↦ ?_)
    · rw [hbc_z.1 j hlt i]
      have h := congrFun (congrFun hbc_eq j) i
      simpa only [boundaryEval, hlt, ↓reduceIte] using h.symm
    · rw [hbc_z.2 i]
      have h := congrFun (congrFun hbc_eq ⟨k - 1, by omega⟩) i
      have hnot : ¬ (k - 1 < k - 1) := lt_irrefl _
      simpa only [boundaryEval, hnot, ↓reduceIte] using h.symm
  obtain ⟨δ, hδ_pos, hδ_main⟩ := h_ball 1 zero_lt_one
  refine ⟨δ, hδ_pos, fun y_bc hy_bc ↦ ?_, ?_⟩
  · obtain ⟨γ, _, hbc_γ, huniq_γ⟩ := hδ_main y_bc hy_bc
    exact ⟨ivpSol n f a b x₀ γ, isNthOrderODESol_ivpSol hIII hx₀ γ, hbc_γ, huniq_γ⟩
  · intro α β hαβ i ε hε
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_jetVec_ivpSol hn hI hII hIII hx₀ hαβ γ₀) ε hε
    obtain ⟨r₁, hr₁_pos, hr₁_unif⟩ := Metric.mem_nhds_iff.mp hunif
    obtain ⟨δ₁, hδ₁_pos, hδ₁_main⟩ := h_ball r₁ hr₁_pos
    set δ' := min δ δ₁
    refine ⟨δ', lt_min hδ_pos hδ₁_pos, min_le_left _ _,
      fun y_bc y_δ hy_bc hy_δ hbc_δ s hs ↦ ?_⟩
    obtain ⟨γ, hγ_dist, _, huniq_γ⟩ := hδ₁_main y_bc
      (fun j r ↦ (hy_bc j r).trans_le (min_le_right _ _))
    have hy_δ_eq : EqOn y_δ (ivpSol n f a b x₀ γ) (Ioo a b) := huniq_γ y_δ hy_δ hbc_δ
    have h_deriv_δ : iteratedDeriv (i : ℕ) y_δ s = iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ γ) s :=
      ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hαβ hs).1 (hαβ hs).2) hy_δ_eq).iteratedDeriv
        (i : ℕ)).eq_of_nhds
    have h_deriv_y : iteratedDeriv (i : ℕ) y s = iteratedDeriv (i : ℕ) (ivpSol n f a b x₀ γ₀) s :=
      ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds (hαβ hs).1 (hαβ hs).2) hy_eq_ivp).iteratedDeriv
        (i : ℕ)).eq_of_nhds
    rw [h_deriv_δ, h_deriv_y]
    have hcomp : ‖(jetVec n (ivpSol n f a b x₀ γ₀) s -
        jetVec n (ivpSol n f a b x₀ γ) s) i‖ < ε :=
      (norm_le_pi_norm (jetVec n (ivpSol n f a b x₀ γ₀) s -
        jetVec n (ivpSol n f a b x₀ γ) s) i).trans_lt (by
        simpa only [dist_eq_norm] using hr₁_unif hγ_dist s hs)
    simpa only [Pi.sub_apply, jetVec_apply, Real.norm_eq_abs, dist_eq_norm,
      norm_sub_rev] using hcomp

end ContinuousDependenceTheorem

end Papers.arxiv_2209_08164
