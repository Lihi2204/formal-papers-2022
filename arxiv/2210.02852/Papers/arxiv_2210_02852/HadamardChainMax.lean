module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Surat Chauhan, Debdas Ghosh, Qamrul
   Hasan Ansari, "Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
   Applications to Interval Optimization", arXiv:2210.02852, https://arxiv.org/abs/2210.02852.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02852.HadamardCalculus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path Characterization, Chain Rule, and Comparable-Maximum Calculus (`arXiv:2210.02852`)

This module formalizes the second half of Section 3 ("`gH`-Hadamard Derivative of Interval-valued
Functions", lines 624–804) of Ram Surat Chauhan, Debdas Ghosh, and Qamrul Hasan
Ansari, *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its Applications
to Interval Optimization* (`arXiv:2210.02852v1`).

## Main declarations

* Path characterization of Hadamard limits and differentiability:
  `hasGHHadamardLimAt_iff_forall_path`, `ghHadamardDifferentiableAt_iff_exists_linear_path`,
  `erratum_thm_th4444ed_fixed_direction`.
* Chain rules and failure of the Gâteaux chain rule:
  `HasGHHadamardLimAt.comp_hasRightDirDerivAt`, `HasGHHadamardLimAt.comp_hasVectorHadamardLimAt`,
  `IsLinearIVF.comp_linearMap`, `HasGHHadamardDerivAt.comp_hasVectorHadamardDerivAt`,
  `hasGHHadamardDerivAt_comp_euclidean`, `example31IVF`, `example31Curve`,
  `example_ex31_gateaux_chain_fails`.
* Hadamard calculus of finite maxima of comparable interval-valued functions:
  `maxActiveFinset`, `maxActiveFinset_nonempty`, `eventually_maxActiveFinset_subset`,
  `intervalsComparable_deriv_of_mem_maxActiveFinset`, `hasGHHadamardLimAt_finsetIntervalMax`,
  `hasGHHadamardDerivAt_finsetIntervalMax_of_eq`,
  `hasGHHadamardDerivAt_finsetIntervalMax_of_singleton`, `erratum_thm_th33dd_not_linearIVF`.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Section 3 (lines 624–804):
  * `\label{th4444ed}` (`\label{th321ed}`, lines 624–668) ->
    `hasGHHadamardLimAt_iff_forall_path`, `ghHadamardDifferentiableAt_iff_exists_linear_path`,
    `erratum_thm_th4444ed_fixed_direction`
  * `\label{th34edd}` (`\label{th341eedd}`, lines 671–723) ->
    `HasGHHadamardLimAt.comp_hasRightDirDerivAt`, `HasGHHadamardLimAt.comp_hasVectorHadamardLimAt`,
    `IsLinearIVF.comp_linearMap`, `HasGHHadamardDerivAt.comp_hasVectorHadamardDerivAt`,
    `hasGHHadamardDerivAt_comp_euclidean`
  * `\label{ex31}` (lines 727–755) -> `example31IVF`, `example31Curve`,
    `example_ex31_gateaux_chain_fails`
  * `\label{th33dd}` (`\label{00dd}`, lines 757–803) -> `maxActiveFinset`,
    `maxActiveFinset_nonempty`, `eventually_maxActiveFinset_subset`,
    `intervalsComparable_deriv_of_mem_maxActiveFinset`, `hasGHHadamardLimAt_finsetIntervalMax`,
    `hasGHHadamardDerivAt_finsetIntervalMax_of_eq`, `erratum_thm_th33dd_not_linearIVF`

## Formalization Notes

* Path characterization (`\label{th4444ed}`, lines 624–633): the statement quantifies "for a given
  direction `v ∈ ℝ^n`" outside the equivalence between `gH`-Hadamard differentiability at `x₀` and
  existence of a linear IVF `L` matching `(F ∘ f)_D(0)(1) = L(v)` along paths tangent to `v`. For a
  single fixed direction (`v = 0`), `F(x) = pure |x_0|` on `ℝ^1` at `x₀ = 0` satisfies the path
  condition with `L = 0` yet is not `gH`-Hadamard differentiable at `0`
  (`erratum_thm_th4444ed_fixed_direction`). Quantifying over all directions `v` inside condition
  (ii) yields the exact equivalence (`ghHadamardDifferentiableAt_iff_exists_linear_path`), while for
  a fixed `v` the path condition characterizes `HasGHHadamardLimAt F L x₀ v`
  (`hasGHHadamardLimAt_iff_forall_path`).
* Comparable-maximum derivative (`\label{th33dd}`, lines 757–762): under `\label{derivative}`,
  `gH`-Hadamard differentiability requires the directional limit operator `h ↦ F_H(x₀)(h)` to be a
  linear IVF (`IsLinearIVF`). For `F_0(x) = pure x` and `F_1(x) = pure (-x)` on `ℝ` at `x₀ = 0`,
  all hypotheses hold and `max_i F_i(x) = pure |x|` has directional Hadamard limit
  `max_{i ∈ A(0)} F_{i,H}(0)(h) = pure |h|` in every direction
  (`hasGHHadamardLimAt_finsetIntervalMax`), which is not a linear IVF
  (`erratum_thm_th33dd_not_linearIVF`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

/-! ### Chain rules for Hadamard limits and derivatives -/

/-- Directional chain rule (part (i) of `\label{th34edd}`): if `H : E₁ → E₂` has one-sided
directional derivative `z` at `x₀` in direction `v` and `F : E₂ → NonemptyInterval ℝ` has
directional `gH`-Hadamard limit `L` at `H x₀` in direction `z`, then `F ∘ H` has one-sided
`gH`-directional derivative `L` at `x₀` in direction `v`. -/
theorem HasGHHadamardLimAt.comp_hasRightDirDerivAt {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ → E₂} {F : E₂ → NonemptyInterval ℝ} {x₀ v : E₁} {z : E₂}
    {L : NonemptyInterval ℝ}
    (hH : HasRightDirDerivAt H z x₀ v) (hF : HasGHHadamardLimAt F L (H x₀) z) :
    HasGHDirDerivAt (F ∘ H) L x₀ v := by
  rw [hasGHDirDerivAt_def]
  set θ : ℝ → E₂ := fun t ↦ t⁻¹ • (H (x₀ + t • v) - H x₀)
  have hθ : Tendsto θ (𝓝[>] 0) (𝓝 z) := (hasRightDirDerivAt_def H z x₀ v).mp hH
  have hpair : Tendsto (fun t : ℝ ↦ (t, θ t)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 z) :=
    tendsto_id.prodMk hθ
  have hcomp := ((hasGHHadamardLimAt_def F L (H x₀) z).mp hF).comp hpair
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Function.comp_apply, θ]
  rw [smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- Hadamard directional chain rule (part (ii) of `\label{th34edd}`): if `H : E₁ → E₂` has vector
Hadamard directional limit `z` at `x₀` in direction `v` and `F : E₂ → NonemptyInterval ℝ` has
directional `gH`-Hadamard limit `L` at `H x₀` in direction `z`, then `F ∘ H` has directional
`gH`-Hadamard limit `L` at `x₀` in direction `v`. -/
theorem HasGHHadamardLimAt.comp_hasVectorHadamardLimAt {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ → E₂} {F : E₂ → NonemptyInterval ℝ} {x₀ v : E₁} {z : E₂}
    {L : NonemptyInterval ℝ}
    (hH : HasVectorHadamardLimAt H z x₀ v) (hF : HasGHHadamardLimAt F L (H x₀) z) :
    HasGHHadamardLimAt (F ∘ H) L x₀ v := by
  rw [hasGHHadamardLimAt_def]
  set Φ : ℝ × E₁ → E₂ := fun p ↦ p.1⁻¹ • (H (x₀ + p.1 • p.2) - H x₀)
  have hΦ : Tendsto Φ (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 z) := (hasVectorHadamardLimAt_def H z x₀ v).mp hH
  have hpair : Tendsto (fun p : ℝ × E₁ ↦ (p.1, Φ p)) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝[>] 0 ×ˢ 𝓝 z) :=
    tendsto_fst.prodMk hΦ
  have hcomp := ((hasGHHadamardLimAt_def F L (H x₀) z).mp hF).comp hpair
  refine hcomp.congr' ?_
  have hev : ∀ᶠ p : ℝ × E₁ in 𝓝[>] 0 ×ˢ 𝓝 v, (0 : ℝ) < p.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [hev] with ⟨t, h⟩ (ht : 0 < t)
  dsimp only [Function.comp_apply, Φ]
  rw [smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- Precomposing a linear interval-valued function with a real linear map preserves
`IsLinearIVF`. -/
theorem IsLinearIVF.comp_linearMap {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {G : E₂ → NonemptyInterval ℝ} (hG : IsLinearIVF G) (A : E₁ →ₗ[ℝ] E₂) :
    IsLinearIVF (G ∘ A) := by
  rcases (isLinearIVF_def G).mp hG with ⟨hsmul, hadd⟩
  rw [isLinearIVF_def]
  refine ⟨fun x c ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only [Function.comp_apply]
    rw [A.map_smul c x, hsmul (A x) c]
  · dsimp only [Function.comp_apply]
    rw [map_add]
    exact hadd (A x) (A y)

/-- Full operator chain rule for `gH`-Hadamard derivatives: if `H : E₁ → E₂` has vector Hadamard
derivative `A : E₁ →L[ℝ] E₂` at `x₀` and `F : E₂ → NonemptyInterval ℝ` has `gH`-Hadamard derivative
`G` at `H x₀`, then `F ∘ H` has `gH`-Hadamard derivative `G ∘ A` at `x₀`. -/
theorem HasGHHadamardDerivAt.comp_hasVectorHadamardDerivAt {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ → E₂} {A : E₁ →L[ℝ] E₂} {F G : E₂ → NonemptyInterval ℝ} {x₀ : E₁}
    (hH : HasVectorHadamardDerivAt H A x₀) (hF : HasGHHadamardDerivAt F G (H x₀)) :
    HasGHHadamardDerivAt (F ∘ H) (G ∘ A) x₀ := by
  rcases (hasGHHadamardDerivAt_def F G (H x₀)).mp hF with ⟨hGlin, hFlim⟩
  have hHlim := (hasVectorHadamardDerivAt_def H A x₀).mp hH
  exact (hasGHHadamardDerivAt_def (F ∘ H) (G ∘ A) x₀).mpr
    ⟨hGlin.comp_linearMap A.toLinearMap,
      fun v ↦ (hFlim (A v)).comp_hasVectorHadamardLimAt (hHlim v)⟩

/-- Specialization of the full `gH`-Hadamard chain rule to Euclidean spaces
`EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`. -/
theorem hasGHHadamardDerivAt_comp_euclidean {m n : ℕ}
    {H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {F G : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hH : HasVectorHadamardDerivAt H A x₀) (hF : HasGHHadamardDerivAt F G (H x₀)) :
    HasGHHadamardDerivAt (F ∘ H) (G ∘ A) x₀ :=
  hF.comp_hasVectorHadamardDerivAt hH

/-! ### Path characterization of Hadamard limits and differentiability -/

/-- Directional path characterization of the `gH`-Hadamard limit: `HasGHHadamardLimAt F L x₀ v`
holds if and only if every path `f : ℝ → E` with `f 0 = x₀` and right derivative `v` at `0`
satisfies `HasGHDirDerivAt (F ∘ f) L 0 1`. -/
theorem hasGHHadamardLimAt_iff_forall_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x₀ v : E) :
    HasGHHadamardLimAt F L x₀ v ↔
      ∀ f : ℝ → E, f 0 = x₀ → HasRightDirDerivAt f v 0 (1 : ℝ) →
        HasGHDirDerivAt (F ∘ f) L 0 (1 : ℝ) := by
  constructor
  · intro hF f hf0 hf'
    have hF' : HasGHHadamardLimAt F L (f 0) v := hf0.symm ▸ hF
    exact hF'.comp_hasRightDirDerivAt hf'
  · intro hpath
    by_contra hnot
    rw [hasGHHadamardLimAt_def, Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hex : ∀ r : ℝ, 0 < r → ∃ p : ℝ × E,
        0 < p.1 ∧ p.1 < r ∧ dist p.2 v < r ∧
          ε ≤ dist (p.1⁻¹ • markovSub (F (x₀ + p.1 • p.2)) (F x₀)) L := by
      intro r hr
      by_contra hno
      push Not at hno
      have hev : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 v,
          ¬ ε ≤ dist (p.1⁻¹ • markovSub (F (x₀ + p.1 • p.2)) (F x₀)) L :=
        Filter.eventually_prod_iff.mpr
          ⟨fun t : ℝ ↦ 0 < t ∧ t < r, Ioo_mem_nhdsGT hr, fun w : E ↦ dist w v < r,
            Metric.ball_mem_nhds v hr, fun {t} ht {w} hw ↦ not_le.mpr (hno (t, w) ht.1 ht.2 hw)⟩
      exact hbad hev
    choose nextPair hnext using hex
    let step : ℕ → {p : ℝ × E // 0 < p.1} :=
      Nat.rec ⟨nextPair 1 zero_lt_one, (hnext 1 zero_lt_one).1⟩ fun k ih ↦
        let r : ℝ := min ih.val.1 (1 / (k + 1 : ℝ))
        have hr : 0 < r := lt_min ih.prop (by positivity)
        ⟨nextPair r hr, (hnext r hr).1⟩
    set δ : ℕ → ℝ := fun k ↦ (step k).val.1
    set h : ℕ → E := fun k ↦ (step k).val.2
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ (step k).prop
    have hstep_succ : ∀ k : ℕ,
        let r : ℝ := min (δ k) (1 / (k + 1 : ℝ))
        δ (k + 1) < r ∧ dist (h (k + 1)) v < r ∧
          ε ≤ dist ((δ (k + 1))⁻¹ • markovSub (F (x₀ + δ (k + 1) • h (k + 1))) (F x₀)) L := by
      intro k
      have hr : 0 < min (δ k) (1 / (k + 1 : ℝ)) := lt_min (hδ_pos k) (by positivity)
      exact (hnext _ hr).2
    have hδ_anti : StrictAnti δ :=
      strictAnti_nat_of_succ_lt fun k ↦ lt_of_lt_of_le (hstep_succ k).1 (min_le_left _ _)
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero (fun k ↦ (hδ_pos (k + 1)).le)
        (fun k ↦ le_trans (hstep_succ k).1.le (min_le_right _ _)) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hh_lim : Tendsto h atTop (𝓝 v) := by
      rw [← tendsto_add_atTop_iff_nat 1, Metric.tendsto_nhds]
      intro η hη
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hη)] with k hk
      exact lt_of_lt_of_le (hstep_succ k).2.1 (le_trans (min_le_right _ _) hk.le)
    have hex_le : ∀ t : ℝ, 0 < t → ∃ k : ℕ, δ k ≤ t := by
      intro t ht
      obtain ⟨k, hk⟩ := (hδ_lim.eventually (gt_mem_nhds ht)).exists
      exact ⟨k, hk.le⟩
    classical
    let f : ℝ → E := fun t ↦
      if ht0 : t ≤ 0 then x₀ + t • v
      else if _ : δ 0 ≤ t then x₀ + t • h 0
      else x₀ + t • h (Nat.find (hex_le t (not_le.mp ht0)))
    have hf0 : f 0 = x₀ := by simp [f]
    have hf_at_δ : ∀ k : ℕ, 1 ≤ k → f (δ k) = x₀ + δ k • h k := by
      intro k hk1
      have hnle0 : ¬ δ k ≤ 0 := not_le.mpr (hδ_pos k)
      have hnle_δ0 : ¬ δ 0 ≤ δ k := not_le.mpr (hδ_anti (Nat.pos_of_ne_zero (by omega)))
      have hfind : Nat.find (hex_le (δ k) (not_le.mp hnle0)) = k :=
        (Nat.find_eq_iff (hex_le (δ k) (not_le.mp hnle0))).mpr
          ⟨le_rfl, fun j hj ↦ not_le.mpr (hδ_anti hj)⟩
      simp only [f, hnle0, hnle_δ0, ↓reduceDIte, hfind]
    have hf_deriv : HasRightDirDerivAt f v 0 (1 : ℝ) := by
      rw [hasRightDirDerivAt_def, Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      rw [Metric.tendsto_atTop] at hh_lim
      obtain ⟨N, hN⟩ := hh_lim η hη
      refine ⟨δ N, hδ_pos N, fun {t} (ht : 0 < t) ht_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos ht] at ht_dist
      have ht_lt_δ0 : t < δ 0 :=
        lt_of_lt_of_le ht_dist (hδ_anti.antitone (Nat.zero_le N))
      have hnle0 : ¬ t ≤ 0 := not_le.mpr ht
      have hnle_δ0 : ¬ δ 0 ≤ t := not_le.mpr ht_lt_δ0
      have hft : f (0 + t • (1 : ℝ)) = x₀ + t • h (Nat.find (hex_le t (not_le.mp hnle0))) := by
        have harg : (0 : ℝ) + t • (1 : ℝ) = t := by simp
        rw [harg]
        simp only [f, hnle0, hnle_δ0, ↓reduceDIte]
      rw [hft, hf0, add_sub_cancel_left, inv_smul_smul₀ ht.ne']
      set m := Nat.find (hex_le t (not_le.mp hnle0))
      have hδm : δ m ≤ t := Nat.find_spec (hex_le t (not_le.mp hnle0))
      have hm_gt : N < m := by
        by_contra hle
        exact not_lt_of_ge (le_trans (hδ_anti.antitone (not_lt.mp hle)) hδm) ht_dist
      exact hN m (Nat.le_of_lt hm_gt)
    have hcomp_deriv := (hasGHDirDerivAt_def (F ∘ f) L 0 1).mp (hpath f hf0 hf_deriv)
    have hδ_nhds : Tendsto (fun k : ℕ ↦ δ (k + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_add_atTop_iff_nat 1).mpr hδ_lim, Eventually.of_forall fun k ↦ hδ_pos (k + 1)⟩
    have hseq := hcomp_deriv.comp hδ_nhds
    have hseq' : Tendsto
        (fun k : ℕ ↦ (δ (k + 1))⁻¹ • markovSub (F (x₀ + δ (k + 1) • h (k + 1))) (F x₀))
        atTop (𝓝 L) := by
      refine hseq.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      have harg : (0 : ℝ) + δ (k + 1) • (1 : ℝ) = δ (k + 1) := by simp
      rw [harg, hf_at_δ (k + 1) (Nat.le_add_left 1 k), hf0]
    rw [Metric.tendsto_atTop] at hseq'
    obtain ⟨K, hK⟩ := hseq' ε hε
    linarith [hK K le_rfl, (hstep_succ K).2.2]

/-- Path characterization of `gH`-Hadamard differentiability: `F` is
`gH`-Hadamard differentiable at `x₀` if and only if there exists a linear IVF `L` such that for
every direction `v` and every path `f : ℝ → E` with `f 0 = x₀` and right derivative `v` at `0`,
`F ∘ f` has right `gH`-directional derivative `L v` at `0`. -/
theorem ghHadamardDifferentiableAt_iff_exists_linear_path {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → NonemptyInterval ℝ) (x₀ : E) :
    GHHadamardDifferentiableAt F x₀ ↔
      ∃ L : E → NonemptyInterval ℝ, IsLinearIVF L ∧
        ∀ (f : ℝ → E) (v : E), f 0 = x₀ → HasRightDirDerivAt f v 0 (1 : ℝ) →
          HasGHDirDerivAt (F ∘ f) (L v) 0 (1 : ℝ) := by
  rw [ghHadamardDifferentiableAt_def]
  refine exists_congr fun L ↦ ?_
  rw [hasGHHadamardDerivAt_def]
  constructor
  · rintro ⟨hL, hall⟩
    exact ⟨hL, fun f v hf0 hfv ↦
      (hasGHHadamardLimAt_iff_forall_path F (L v) x₀ v).mp (hall v) f hf0 hfv⟩
  · rintro ⟨hL, hall⟩
    exact ⟨hL, fun v ↦
      (hasGHHadamardLimAt_iff_forall_path F (L v) x₀ v).mpr fun f hf0 hfv ↦ hall f v hf0 hfv⟩

/-- Discrepancy counterexample for fixing `v` outside `(ii)` in `\label{th4444ed}`: for
`F(x) = pure |x_0|` on `EuclideanSpace ℝ (Fin 1)` at `x₀ = 0` and fixed `v = 0`, `L = 0` is a
linear IVF matching `(F ∘ f)_D(0)(1) = L(0)` along every path with right derivative `0` at `0`, yet
`F` is not `gH`-Hadamard differentiable at `0`. -/
theorem erratum_thm_th4444ed_fixed_direction :
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
      fun x ↦ NonemptyInterval.pure |x 0|
    let L : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun _ ↦ 0
    IsLinearIVF L ∧
      (∀ f : ℝ → EuclideanSpace ℝ (Fin 1), f 0 = 0 → HasRightDirDerivAt f 0 0 (1 : ℝ) →
        HasGHDirDerivAt (F ∘ f) (L 0) 0 (1 : ℝ)) ∧
      ¬ GHHadamardDifferentiableAt F 0 := by
  intro F L
  have hFeq : F = exampleNormIVF (E := EuclideanSpace ℝ (Fin 1)) (NonemptyInterval.pure 1) := by
    ext x
    · have hnorm : ‖x‖ = |x 0| := by
        have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℝ) x
        rw [Fin.sum_univ_one, Real.norm_eq_abs] at hsq
        have h1 : ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        rw [h1, hsq, Real.sqrt_sq_eq_abs, abs_abs]
      simp [F, exampleNormIVF_apply, hnorm]
    · have hnorm : ‖x‖ = |x 0| := by
        have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℝ) x
        rw [Fin.sum_univ_one, Real.norm_eq_abs] at hsq
        have h1 : ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        rw [h1, hsq, Real.sqrt_sq_eq_abs, abs_abs]
      simp [F, exampleNormIVF_apply, hnorm]
  have hL : IsLinearIVF L := by
    simpa [L] using isLinearIVF_linearMap_smul (0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) 0
  have hlim0 : HasGHHadamardLimAt F (L 0) 0 0 := by
    rw [hFeq]
    simpa [L] using
      (hasGHHadamardLimAt_exampleNormIVF_zero
        (E := EuclideanSpace ℝ (Fin 1)) (NonemptyInterval.pure 1)).2 0
  have hpath : ∀ f : ℝ → EuclideanSpace ℝ (Fin 1), f 0 = 0 →
      HasRightDirDerivAt f 0 0 (1 : ℝ) → HasGHDirDerivAt (F ∘ f) (L 0) 0 (1 : ℝ) :=
    (hasGHHadamardLimAt_iff_forall_path F (L 0) 0 0).mp hlim0
  have hnotdiff : ¬ GHHadamardDifferentiableAt F 0 := by
    rw [hFeq]
    refine not_ghHadamardDifferentiableAt_exampleNormIVF ?_
    change (1 : ℝ) + 1 ≠ 0
    norm_num
  exact ⟨hL, hpath, hnotdiff⟩

/-! ### Failure of the Gâteaux chain rule -/

/-- Planar interval-valued function `((x₀ ^ 6) / ((x₁ - x₀ ^ 2) ^ 2 + x₀ ^ 8)) • [2, 6]` off `0`
and `0` at `0`. -/
noncomputable def example31IVF (x : EuclideanSpace ℝ (Fin 2)) : NonemptyInterval ℝ :=
  gateauxCounterexampleIVF ⟨(2, 6), by norm_num⟩ x

/-- Parabolic curve `x ↦ (x, x^2)` in `ℝ²`. -/
noncomputable def example31Curve (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, x ^ 2]

/-- Failure of the chain rule under mere Gâteaux differentiability:
`example31Curve` is directionally (and Gâteaux) differentiable at `0` with derivative `v ↦ (v, 0)`
and `example31IVF` is `gH`-Gâteaux differentiable at `example31Curve 0 = 0` with derivative `0`,
yet `(example31IVF ∘ example31Curve) x = (1 / x^2) • [2, 6]` for `x ≠ 0` and has no one-sided
`gH`-directional derivative at `0` in any nonzero direction `h ≠ 0`. -/
theorem example_ex31_gateaux_chain_fails :
    example31Curve 0 = 0 ∧
      (∀ v : ℝ, HasRightDirDerivAt example31Curve (WithLp.toLp 2 ![v, 0]) 0 v) ∧
      HasGHGateauxDerivAt example31IVF (fun _ ↦ 0) (example31Curve 0) ∧
      (∀ x : ℝ, x ≠ 0 →
        (example31IVF ∘ example31Curve) x = (1 / x ^ 2) • ⟨(2, 6), by norm_num⟩) ∧
      (∀ h : ℝ, h ≠ 0 →
        ¬ ∃ L : NonemptyInterval ℝ,
          HasGHDirDerivAt (example31IVF ∘ example31Curve) L 0 h) := by
  have hG0 : example31Curve 0 = 0 := by
    ext i
    fin_cases i <;> simp [example31Curve]
  have hGderiv : ∀ v : ℝ, HasRightDirDerivAt example31Curve (WithLp.toLp 2 ![v, 0]) 0 v := by
    intro v
    rw [hasRightDirDerivAt_def]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have htend : Tendsto (fun t : ℝ ↦ v • e₀ + (t * v ^ 2) • e₁) (𝓝[>] 0)
        (𝓝 (WithLp.toLp 2 ![v, 0])) := by
      have hc : Continuous (fun t : ℝ ↦ v • e₀ + (t * v ^ 2) • e₁) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have h0 : v • e₀ + ((0 : ℝ) * v ^ 2) • e₁ = WithLp.toLp 2 ![v, 0] := by
        ext i
        fin_cases i <;> simp [e₀, e₁]
      have ht0 := hc.tendsto 0
      rw [h0] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext i
    fin_cases i
    · simp [example31Curve, e₀, e₁, inv_mul_cancel_left₀ ht.ne']
    · simp [example31Curve, e₀, e₁]
      field_simp [ht.ne']
  have hFgateaux : HasGHGateauxDerivAt example31IVF (fun _ ↦ 0) (example31Curve 0) := by
    rw [hG0]
    exact hasGHGateauxDerivAt_gateauxCounterexampleIVF ⟨(2, 6), by norm_num⟩
  have hcomp_eq : ∀ x : ℝ, x ≠ 0 →
      (example31IVF ∘ example31Curve) x = (1 / x ^ 2) • ⟨(2, 6), by norm_num⟩ := by
    intro x hx
    have hcurve_ne : example31Curve x ≠ 0 := by
      intro h0
      exact hx
        (by simpa [example31Curve] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0)
    dsimp only [Function.comp_apply, example31IVF]
    rw [gateauxCounterexampleIVF_of_ne_zero _ hcurve_ne]
    congr 1
    simp only [example31Curve, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    field_simp [hx]
    ring
  have hnodir : ∀ h : ℝ, h ≠ 0 →
      ¬ ∃ L : NonemptyInterval ℝ, HasGHDirDerivAt (example31IVF ∘ example31Curve) L 0 h := by
    intro h hh ⟨L, hL⟩
    have ht_seq : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n : ℕ ↦ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))⟩
    have hseq : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))⁻¹ •
        markovSub ((example31IVF ∘ example31Curve) (0 + (1 / (n + 1 : ℝ)) • h))
          ((example31IVF ∘ example31Curve) 0)) atTop (𝓝 L) :=
      ((hasGHDirDerivAt_def _ L 0 h).mp hL).comp ht_seq
    have hsnd := (tendsto_iff_endpoints.mp hseq).2
    have hsnd_eq : (fun n : ℕ ↦ (((1 / (n + 1 : ℝ))⁻¹ •
        markovSub ((example31IVF ∘ example31Curve) (0 + (1 / (n + 1 : ℝ)) • h))
          ((example31IVF ∘ example31Curve) 0))).snd) =
        fun n : ℕ ↦ (6 / h ^ 2) * (n + 1 : ℝ) ^ 3 := by
      ext n
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hth_ne : (0 : ℝ) + (1 / (n + 1 : ℝ)) • h ≠ 0 := by
        rw [zero_add, smul_eq_mul]
        exact mul_ne_zero (by positivity) hh
      have hc0 : (example31IVF ∘ example31Curve) 0 = 0 := by
        simp [Function.comp_apply, hG0, example31IVF, gateauxCounterexampleIVF_zero]
      rw [hc0, markovSub_zero, hcomp_eq _ hth_ne, ← mul_smul_real]
      dsimp only [smul_eq_mul]
      have hpos_sc : 0 ≤ (1 / (n + 1 : ℝ))⁻¹ * (1 / ((0 : ℝ) + 1 / (n + 1 : ℝ) * h) ^ 2) := by
        positivity
      rw [smul_of_nonneg hpos_sc]
      dsimp only
      field_simp [hn.ne', hh]
      ring
    rw [hsnd_eq, Metric.tendsto_atTop] at hsnd
    obtain ⟨N, hN⟩ := hsnd 1 zero_lt_one
    have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    have hcpos : 0 < 6 / h ^ 2 := div_pos (by norm_num) hh2
    obtain ⟨M, hM⟩ := exists_nat_gt (max (N : ℝ) ((|L.snd| + 1) / (6 / h ^ 2)))
    have hMN : N ≤ M := by exact_mod_cast le_trans (le_max_left (N : ℝ) _) hM.le
    have hdist := hN M hMN
    rw [Real.dist_eq] at hdist
    have hub : (6 / h ^ 2) * (M + 1 : ℝ) ^ 3 < |L.snd| + 1 := by
      linarith [abs_lt.mp hdist, le_abs_self L.snd]
    have hge1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hpow : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 3 := le_self_pow₀ hge1 (by decide)
    have hgtM : (|L.snd| + 1) / (6 / h ^ 2) < (M : ℝ) + 1 := by
      linarith [lt_of_le_of_lt (le_max_right (N : ℝ) _) hM]
    have hlb : |L.snd| + 1 < (6 / h ^ 2) * ((M : ℝ) + 1) := by
      have hmul := mul_lt_mul_of_pos_left hgtM hcpos
      rwa [mul_div_cancel₀ _ hcpos.ne'] at hmul
    nlinarith
  exact ⟨hG0, hGderiv, hFgateaux, hcomp_eq, hnodir⟩

/-! ### Hadamard derivative of the maximum of comparable interval-valued functions -/

private lemma tendsto_finset_sup' {α ι : Type*} {l : Filter α} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → α → ℝ} {a : ι → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ s.sup' hs (fun i ↦ g i x)) l (𝓝 (s.sup' hs a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert i t hit ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hg i (Finset.mem_singleton_self i)
    · simp only [Finset.sup'_insert ht]
      exact (hg i (Finset.mem_insert_self i t)).max
        (ih ht fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finsetIntervalMax {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hs : s.Nonempty) {g : ι → α → NonemptyInterval ℝ} {a : ι → NonemptyInterval ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ finsetIntervalMax s hs (fun i ↦ g i x)) l (𝓝 (finsetIntervalMax s hs a)) := by
  rw [tendsto_iff_endpoints]
  simp only [fst_finsetIntervalMax, snd_finsetIntervalMax]
  exact ⟨tendsto_finset_sup' hs fun i hi ↦ (tendsto_iff_endpoints.mp (hg i hi)).1,
    tendsto_finset_sup' hs fun i hi ↦ (tendsto_iff_endpoints.mp (hg i hi)).2⟩

/-- Active index set `A(x) = {i ∈ I | F i x = max_{j ∈ I} F j x}` of a nonempty finite family of
interval-valued functions. -/
noncomputable def maxActiveFinset {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (F : ι → E → NonemptyInterval ℝ) (x : E) : Finset ι := by
  classical
  exact I.filter fun i ↦ F i x = finsetIntervalMax I hI (fun j ↦ F j x)

@[simp]
theorem mem_maxActiveFinset_iff {ι E : Type*} (I : Finset ι) (hI : I.Nonempty)
    (F : ι → E → NonemptyInterval ℝ) (x : E) (i : ι) :
    i ∈ maxActiveFinset I hI F x ↔
      i ∈ I ∧ F i x = finsetIntervalMax I hI (fun j ↦ F j x) := by
  classical
  change i ∈ I.filter _ ↔ _
  exact Finset.mem_filter

/-- When `{F i x : i ∈ I}` are pairwise comparable, `maxActiveFinset I hI F x` is nonempty. -/
theorem maxActiveFinset_nonempty {ι E : Type*} {I : Finset ι} (hI : I.Nonempty)
    {F : ι → E → NonemptyInterval ℝ} {x : E}
    (hcomp : ∀ i ∈ I, ∀ j ∈ I, IntervalsComparable (F i x) (F j x)) :
    (maxActiveFinset I hI F x).Nonempty := by
  obtain ⟨i₀, hi₀, heq, _⟩ := exists_mem_eq_finsetIntervalMax hI hcomp
  exact ⟨i₀, (mem_maxActiveFinset_iff I hI F x i₀).mpr ⟨hi₀, heq.symm⟩⟩

/-- Upper semicontinuity of the active index set: if every `F i` (`i ∈ I`) is `gH`-Hadamard
differentiable at `x₀`, then `maxActiveFinset I hI F x ⊆ maxActiveFinset I hI F x₀` for all `x` in
a neighborhood of `x₀`. -/
theorem eventually_maxActiveFinset_subset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Finset ι} (hI : I.Nonempty) {F G : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hderiv : ∀ i ∈ I, HasGHHadamardDerivAt (F i) (G i) x₀) :
    ∀ᶠ x in 𝓝 x₀, maxActiveFinset I hI F x ⊆ maxActiveFinset I hI F x₀ := by
  have hcont : ∀ i ∈ I, ContinuousAt (F i) x₀ := fun i hi ↦
    (isGHContinuousAt_iff_continuousAt (F i) x₀).mp (hderiv i hi).isGHContinuousAt
  have hmax_cont : ContinuousAt (fun x ↦ finsetIntervalMax I hI (fun j ↦ F j x)) x₀ :=
    tendsto_finsetIntervalMax hI hcont
  have hall : ∀ i ∈ I, ∀ᶠ x in 𝓝 x₀,
      i ∈ maxActiveFinset I hI F x → i ∈ maxActiveFinset I hI F x₀ := by
    intro i hi
    by_cases hmem : i ∈ maxActiveFinset I hI F x₀
    · exact Eventually.of_forall fun _ _ ↦ hmem
    · have hne : F i x₀ ≠ finsetIntervalMax I hI (fun j ↦ F j x₀) := fun heq ↦
        hmem ((mem_maxActiveFinset_iff I hI F x₀ i).mpr ⟨hi, heq⟩)
      have hdist_pos : 0 < dist (F i x₀) (finsetIntervalMax I hI (fun j ↦ F j x₀)) :=
        dist_pos.mpr hne
      have hd_cont : Tendsto (fun x ↦ dist (F i x) (finsetIntervalMax I hI (fun j ↦ F j x)))
          (𝓝 x₀) (𝓝 (dist (F i x₀) (finsetIntervalMax I hI (fun j ↦ F j x₀)))) :=
        Filter.Tendsto.dist (hcont i hi) hmax_cont
      filter_upwards [hd_cont.eventually (lt_mem_nhds hdist_pos)] with x hx hmem_x
      have heq_x := ((mem_maxActiveFinset_iff I hI F x i).mp hmem_x).2
      rw [heq_x, dist_self] at hx
      exact absurd hx (lt_irrefl 0)
  filter_upwards [(Filter.eventually_all_finset I).mpr hall] with x hx i hi
  exact hx i ((mem_maxActiveFinset_iff I hI F x i).mp hi).1 hi

/-- Active derivatives at `x₀` remain pairwise comparable in every direction `h : E`. -/
theorem intervalsComparable_deriv_of_mem_maxActiveFinset {ι E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Finset ι} (hI : I.Nonempty) {F G : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hcomp : ∀ x : E, ∀ i ∈ I, ∀ j ∈ I, IntervalsComparable (F i x) (F j x))
    (hderiv : ∀ i ∈ I, HasGHHadamardDerivAt (F i) (G i) x₀)
    {i j : ι} (hi : i ∈ maxActiveFinset I hI F x₀) (hj : j ∈ maxActiveFinset I hI F x₀)
    (h : E) :
    IntervalsComparable (G i h) (G j h) := by
  rcases (mem_maxActiveFinset_iff I hI F x₀ i).mp hi with ⟨hiI, hFi⟩
  rcases (mem_maxActiveFinset_iff I hI F x₀ j).mp hj with ⟨hjI, hFj⟩
  have hFij : F i x₀ = F j x₀ := hFi.trans hFj.symm
  have hdi := ((hasGHDirDerivAt_def (F i) (G i h) x₀ h).mp ((hderiv i hiI).hasGHDirDerivAt h))
  have hdj := ((hasGHDirDerivAt_def (F j) (G j h) x₀ h).mp ((hderiv j hjI).hasGHDirDerivAt h))
  by_contra hnot
  rw [not_intervalsComparable_iff, intervalsIncomparable_iff_endpoints] at hnot
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rcases tendsto_iff_endpoints.mp hdi with ⟨hdi_f, hdi_s⟩
  rcases tendsto_iff_endpoints.mp hdj with ⟨hdj_f, hdj_s⟩
  have hev_inc : ∀ᶠ t : ℝ in 𝓝[>] 0,
      IntervalsIncomparable
        (t⁻¹ • markovSub (F i (x₀ + t • h)) (F i x₀))
        (t⁻¹ • markovSub (F j (x₀ + t • h)) (F j x₀)) := by
    rcases hnot with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [Filter.Tendsto.eventually_lt hdi_f hdj_f h1,
        Filter.Tendsto.eventually_lt hdj_s hdi_s h2] with t hf hs
      exact (intervalsIncomparable_iff_endpoints _ _).mpr (.inl ⟨hf, hs⟩)
    · filter_upwards [Filter.Tendsto.eventually_lt hdj_f hdi_f h1,
        Filter.Tendsto.eventually_lt hdi_s hdj_s h2] with t hf hs
      exact (intervalsIncomparable_iff_endpoints _ _).mpr (.inr ⟨hf, hs⟩)
  have ht_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hinc⟩ := (ht_pos_ev.and hev_inc).exists
  have hcmp : IntervalsComparable
      (t⁻¹ • markovSub (F i (x₀ + t • h)) (F i x₀))
      (t⁻¹ • markovSub (F j (x₀ + t • h)) (F j x₀)) := by
    rw [intervalsComparable_iff]
    rcases (intervalsComparable_iff _ _).mp (hcomp (x₀ + t • h) i hiI j hjI) with hij | hji
    · left
      rw [hFij]
      exact compLe_smul_of_nonneg (inv_nonneg.mpr ht.le)
        (markovSub_compLe_markovSub_right (F j x₀) hij)
    · right
      rw [← hFij]
      exact compLe_smul_of_nonneg (inv_nonneg.mpr ht.le)
        (markovSub_compLe_markovSub_right (F i x₀) hji)
  exact ((not_intervalsComparable_iff _ _).mpr hinc) hcmp

/-- Directional `gH`-Hadamard derivative formula for the maximum of a finite comparable family of
interval-valued functions: in every direction `h : E`,
`x ↦ finsetIntervalMax I hI (fun i ↦ F i x)` has directional `gH`-Hadamard limit
`finsetIntervalMax (maxActiveFinset I hI F x₀) hA (fun i ↦ G i h)` at `x₀`. -/
theorem hasGHHadamardLimAt_finsetIntervalMax {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Finset ι} (hI : I.Nonempty) {F G : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hcomp : ∀ x : E, ∀ i ∈ I, ∀ j ∈ I, IntervalsComparable (F i x) (F j x))
    (hderiv : ∀ i ∈ I, HasGHHadamardDerivAt (F i) (G i) x₀)
    (hA : (maxActiveFinset I hI F x₀).Nonempty) (h : E) :
    HasGHHadamardLimAt (fun x ↦ finsetIntervalMax I hI (fun i ↦ F i x))
      (finsetIntervalMax (maxActiveFinset I hI F x₀) hA (fun i ↦ G i h)) x₀ h := by
  set A := maxActiveFinset I hI F x₀
  set Fmax : E → NonemptyInterval ℝ := fun x ↦ finsetIntervalMax I hI (fun i ↦ F i x)
  rw [hasGHHadamardLimAt_def]
  have htendA : Tendsto
      (fun p : ℝ × E ↦ finsetIntervalMax A hA
        (fun i ↦ p.1⁻¹ • markovSub (F i (x₀ + p.1 • p.2)) (F i x₀)))
      (𝓝[>] 0 ×ˢ 𝓝 h) (𝓝 (finsetIntervalMax A hA (fun i ↦ G i h))) := by
    refine tendsto_finsetIntervalMax hA fun i hi ↦ ?_
    have hiI := ((mem_maxActiveFinset_iff I hI F x₀ i).mp hi).1
    exact (hasGHHadamardLimAt_def (F i) (G i h) x₀ h).mp
      (((hasGHHadamardDerivAt_def (F i) (G i) x₀).mp (hderiv i hiI)).2 h)
  refine htendA.congr' ?_
  have hadd_cont : Continuous (fun p : ℝ × E ↦ x₀ + p.1 • p.2) :=
    continuous_const.add (_root_.continuous_fst.smul _root_.continuous_snd)
  have hadd_tend : Tendsto (fun p : ℝ × E ↦ x₀ + p.1 • p.2) (𝓝[>] 0 ×ˢ 𝓝 h) (𝓝 x₀) := by
    have hbase : Tendsto (id : ℝ × E → ℝ × E) (𝓝[>] 0 ×ˢ 𝓝 h) (𝓝 (0, h)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
    simpa using (hadd_cont.tendsto (0, h)).comp hbase
  have hev_sub : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 h,
      maxActiveFinset I hI F (x₀ + p.1 • p.2) ⊆ A :=
    hadd_tend.eventually (eventually_maxActiveFinset_subset hI hderiv)
  have hev_pos : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 h, (0 : ℝ) < p.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [hev_pos, hev_sub] with ⟨t, d⟩ (ht : 0 < t) hsub
  dsimp only
  apply compLe_antisymm
  · refine (finsetIntervalMax_compLe_iff hA).mpr fun i hi ↦ ?_
    rcases (mem_maxActiveFinset_iff I hI F x₀ i).mp hi with ⟨hiI, hFi₀⟩
    rw [hFi₀]
    exact compLe_smul_of_nonneg (inv_nonneg.mpr ht.le)
      (markovSub_compLe_markovSub_right (Fmax x₀)
        (compLe_finsetIntervalMax hI (fun j ↦ F j (x₀ + t • d)) hiI))
  · obtain ⟨i₀, hi₀⟩ := maxActiveFinset_nonempty hI (hcomp (x₀ + t • d))
    have hi₀A : i₀ ∈ A := hsub hi₀
    have hFi₀_y : F i₀ (x₀ + t • d) = Fmax (x₀ + t • d) :=
      ((mem_maxActiveFinset_iff I hI F (x₀ + t • d) i₀).mp hi₀).2
    have hFi₀_x₀ : F i₀ x₀ = Fmax x₀ :=
      ((mem_maxActiveFinset_iff I hI F x₀ i₀).mp hi₀A).2
    rw [← hFi₀_y, ← hFi₀_x₀]
    exact compLe_finsetIntervalMax hA
      (fun i ↦ t⁻¹ • markovSub (F i (x₀ + t • d)) (F i x₀)) hi₀A

/-- When all active indices `i ∈ maxActiveFinset I hI F x₀` share the same derivative operator `G₀`
(for example when the active set is a singleton), `Fmax` has full `gH`-Hadamard derivative `G₀` at
`x₀`. -/
theorem hasGHHadamardDerivAt_finsetIntervalMax_of_eq {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Finset ι} (hI : I.Nonempty) {F G : ι → E → NonemptyInterval ℝ}
    {G₀ : E → NonemptyInterval ℝ} {x₀ : E}
    (hcomp : ∀ x : E, ∀ i ∈ I, ∀ j ∈ I, IntervalsComparable (F i x) (F j x))
    (hderiv : ∀ i ∈ I, HasGHHadamardDerivAt (F i) (G i) x₀)
    (hG₀ : IsLinearIVF G₀)
    (heq : ∀ i ∈ maxActiveFinset I hI F x₀, G i = G₀) :
    HasGHHadamardDerivAt (fun x ↦ finsetIntervalMax I hI (fun i ↦ F i x)) G₀ x₀ := by
  have hA : (maxActiveFinset I hI F x₀).Nonempty := maxActiveFinset_nonempty hI (hcomp x₀)
  refine (hasGHHadamardDerivAt_def _ G₀ x₀).mpr ⟨hG₀, fun h ↦ ?_⟩
  have hlim := hasGHHadamardLimAt_finsetIntervalMax hI hcomp hderiv hA h
  have hmax_eq : finsetIntervalMax (maxActiveFinset I hI F x₀) hA (fun i ↦ G i h) = G₀ h := by
    apply compLe_antisymm
    · exact (finsetIntervalMax_compLe_iff hA).mpr fun i hi ↦ by rw [heq i hi]; exact compLe_refl _
    · have ⟨i₀, hi₀⟩ := hA
      have hc := compLe_finsetIntervalMax hA (fun i ↦ G i h) hi₀
      rwa [heq i₀ hi₀] at hc
  rwa [hmax_eq] at hlim

/-- Singleton active-set corollary: if `maxActiveFinset I hI F x₀ = {i₀}`, then `Fmax` has full
`gH`-Hadamard derivative `G i₀` at `x₀`. -/
theorem hasGHHadamardDerivAt_finsetIntervalMax_of_singleton {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Finset ι} (hI : I.Nonempty) {F G : ι → E → NonemptyInterval ℝ}
    {x₀ : E} {i₀ : ι}
    (hcomp : ∀ x : E, ∀ i ∈ I, ∀ j ∈ I, IntervalsComparable (F i x) (F j x))
    (hderiv : ∀ i ∈ I, HasGHHadamardDerivAt (F i) (G i) x₀)
    (hsing : maxActiveFinset I hI F x₀ = {i₀}) :
    HasGHHadamardDerivAt (fun x ↦ finsetIntervalMax I hI (fun i ↦ F i x)) (G i₀) x₀ := by
  have hi₀A : i₀ ∈ maxActiveFinset I hI F x₀ := by rw [hsing]; exact Finset.mem_singleton_self i₀
  have hi₀I : i₀ ∈ I := ((mem_maxActiveFinset_iff I hI F x₀ i₀).mp hi₀A).1
  have hlin : IsLinearIVF (G i₀) := ((hasGHHadamardDerivAt_def _ _ x₀).mp (hderiv i₀ hi₀I)).1
  refine hasGHHadamardDerivAt_finsetIntervalMax_of_eq hI hcomp hderiv hlin fun i hi ↦ ?_
  rw [hsing] at hi
  rw [Finset.mem_singleton.mp hi]

/-- Discrepancy counterexample for `\label{th33dd}`: for `I = {0, 1}` and `F 0 x = pure x`,
`F 1 x = pure (-x)` on `ℝ` at `x₀ = 0`, all comparability and differentiability hypotheses hold and
`Fmax x = pure |x|` has directional Hadamard limit `pure |h|`, yet `h ↦ pure |h|` is not a linear
IVF and `Fmax` is not `gH`-Hadamard differentiable at `0`. -/
theorem erratum_thm_th33dd_not_linearIVF :
    let I : Finset (Fin 2) := {0, 1}
    have hI : I.Nonempty := ⟨0, by simp [I]⟩
    let F : Fin 2 → ℝ → NonemptyInterval ℝ :=
      fun i x ↦ if i = 0 then NonemptyInterval.pure x else NonemptyInterval.pure (-x)
    (∀ x : ℝ, ∀ i ∈ I, ∀ j ∈ I, IntervalsComparable (F i x) (F j x)) ∧
      (∀ i ∈ I, HasGHHadamardDerivAt (F i) (F i) 0) ∧
      (∀ x : ℝ, finsetIntervalMax I hI (fun i ↦ F i x) = NonemptyInterval.pure |x|) ∧
      ¬ GHHadamardDifferentiableAt (fun x ↦ finsetIntervalMax I hI (fun i ↦ F i x)) 0 := by
  intro I hI F
  have hcomp : ∀ x : ℝ, ∀ i ∈ I, ∀ j ∈ I, IntervalsComparable (F i x) (F j x) := by
    intro x i _ j _
    have hpure : ∀ k : Fin 2, F k x = NonemptyInterval.pure (if k = 0 then x else -x) := by
      intro k; dsimp only [F]; split_ifs <;> rfl
    rw [hpure i, hpure j, intervalsComparable_iff, compLe_pure_iff, compLe_pure_iff]
    exact le_total _ _
  have hderiv : ∀ i ∈ I, HasGHHadamardDerivAt (F i) (F i) 0 := by
    intro i _
    fin_cases i
    · refine (hasGHHadamardDerivAt_def _ _ 0).mpr ⟨?_, fun v ↦ ?_⟩
      · have heq : (fun x : ℝ ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x • NonemptyInterval.pure 1) = F 0 := by
          ext x <;> simp [F]
        exact heq ▸ isLinearIVF_linearMap_smul (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
          (NonemptyInterval.pure 1)
      · rw [hasGHHadamardLimAt_def]
        have ht : Tendsto (fun p : ℝ × ℝ ↦ NonemptyInterval.pure p.2) (𝓝[>] 0 ×ˢ 𝓝 v)
            (𝓝 (NonemptyInterval.pure v)) :=
          (continuous_pure.tendsto v).comp tendsto_snd
        refine ht.congr' ?_
        filter_upwards [tendsto_fst.eventually (α := ℝ × ℝ) self_mem_nhdsWithin]
          with ⟨t, d⟩ (htpos : 0 < t)
        symm
        simp [F, inv_mul_cancel_left₀ htpos.ne']
    · refine (hasGHHadamardDerivAt_def _ _ 0).mpr ⟨?_, fun v ↦ ?_⟩
      · have heq :
            (fun x : ℝ ↦ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) x • NonemptyInterval.pure 1) = F 1 := by
          ext x <;> simp [F]
        exact heq ▸ isLinearIVF_linearMap_smul (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
          (NonemptyInterval.pure 1)
      · rw [hasGHHadamardLimAt_def]
        have ht : Tendsto (fun p : ℝ × ℝ ↦ NonemptyInterval.pure (-p.2)) (𝓝[>] 0 ×ˢ 𝓝 v)
            (𝓝 (NonemptyInterval.pure (-v))) :=
          ((continuous_pure.comp continuous_neg).tendsto v).comp tendsto_snd
        refine ht.congr' ?_
        filter_upwards [tendsto_fst.eventually (α := ℝ × ℝ) self_mem_nhdsWithin]
          with ⟨t, d⟩ (htpos : 0 < t)
        symm
        simp [F, inv_mul_cancel_left₀ htpos.ne']
  have hmax_eq : ∀ x : ℝ, finsetIntervalMax I hI (fun i ↦ F i x) = NonemptyInterval.pure |x| := by
    intro x
    have hsup : I.sup' hI (fun i ↦ if i = (0 : Fin 2) then x else -x) = |x| := by
      rw [abs_eq_max_neg]
      apply le_antisymm
      · refine Finset.sup'_le hI _ fun i _ ↦ ?_
        fin_cases i
        · exact le_max_left x (-x)
        · exact le_max_right x (-x)
      · have h0I : (0 : Fin 2) ∈ I := by simp [I]
        have h1I : (1 : Fin 2) ∈ I := by simp [I]
        exact max_le
          (Finset.le_sup' (f := fun i : Fin 2 ↦ if i = 0 then x else -x) h0I)
          (Finset.le_sup' (f := fun i : Fin 2 ↦ if i = 0 then x else -x) h1I)
    ext
    · rw [fst_finsetIntervalMax]
      change (I.sup' hI fun i ↦ (F i x).fst) = |x|
      rw [← hsup]
      refine Finset.sup'_congr hI rfl fun i _ ↦ ?_
      fin_cases i <;> rfl
    · rw [snd_finsetIntervalMax]
      change (I.sup' hI fun i ↦ (F i x).snd) = |x|
      rw [← hsup]
      refine Finset.sup'_congr hI rfl fun i _ ↦ ?_
      fin_cases i <;> rfl
  have hnotdiff :
      ¬ GHHadamardDifferentiableAt (fun x ↦ finsetIntervalMax I hI (fun i ↦ F i x)) 0 := by
    intro hdiff
    obtain ⟨G, hG⟩ := (ghHadamardDifferentiableAt_def _ 0).mp hdiff
    rcases (hasGHHadamardDerivAt_def _ G 0).mp hG with ⟨hGlin, hGlim⟩
    have hA : (maxActiveFinset I hI F 0).Nonempty := maxActiveFinset_nonempty hI (hcomp 0)
    have hlim_max := hasGHHadamardLimAt_finsetIntervalMax hI hcomp hderiv hA
    have h0A : (0 : Fin 2) ∈ maxActiveFinset I hI F 0 := by
      rw [mem_maxActiveFinset_iff, hmax_eq 0, abs_zero]
      exact ⟨by simp [I], rfl⟩
    have h1A : (1 : Fin 2) ∈ maxActiveFinset I hI F 0 := by
      rw [mem_maxActiveFinset_iff, hmax_eq 0, abs_zero]
      exact ⟨by simp [I], by simp [F]⟩
    have hG1 : G 1 = NonemptyInterval.pure 1 := by
      have hu := (hGlim 1).unique (hlim_max 1)
      rw [hu]
      apply compLe_antisymm
      · refine (finsetIntervalMax_compLe_iff hA).mpr fun i _ ↦ ?_
        fin_cases i <;> · dsimp [F]; exact ⟨by norm_num, by norm_num⟩
      · simpa [F] using compLe_finsetIntervalMax hA (fun i ↦ F i 1) h0A
    have hGm1 : G (-1) = NonemptyInterval.pure 1 := by
      have hu := (hGlim (-1)).unique (hlim_max (-1))
      rw [hu]
      apply compLe_antisymm
      · refine (finsetIntervalMax_compLe_iff hA).mpr fun i _ ↦ ?_
        fin_cases i <;> · dsimp [F]; exact ⟨by norm_num, by norm_num⟩
      · simpa [F] using compLe_finsetIntervalMax hA (fun i ↦ F i (-1)) h1A
    have hneg := hGlin.map_neg (1 : ℝ)
    rw [hGm1, hG1] at hneg
    have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) hneg
    norm_num at hfst
  exact ⟨hcomp, hderiv, hmax_eq, hnotdiff⟩

end Papers.arxiv_2210_02852
