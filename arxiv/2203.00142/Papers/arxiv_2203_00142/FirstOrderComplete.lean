module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Complete-Graph First-Order Kuramoto Dynamics

Formalization of the complete-graph first-order Kuramoto dynamics in Section 3.2 of
`arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by Wuchen Li and Hansol Park)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00142.hasDerivAt_sum_sq_completeFirstOrder`: energy identity
  `d/dt (∑ j, ρ_j²) = κ ∑_{j,k} θ(ρ_j, ρ_k) (ρ_j - ρ_k)²`.
* `Papers.arxiv_2203_00142.tendsto_edge_dissipation_zero_completeFirstOrder`,
  `Papers.arxiv_2203_00142.exists_tendsto_completeEquilibriumSet`,
  `Papers.arxiv_2203_00142.completeFirstOrder_dichotomy`: Barbalat dissipation decay,
  convergence to `completeEquilibriumSet V`, and `\eqref{F-14}` edge dichotomy.
* `Papers.arxiv_2203_00142.equal_of_equal_initial_completeFirstOrder`,
  `Papers.arxiv_2203_00142.lt_of_lt_initial_completeFirstOrder`: coordinate equality and strict
  order preservation via Gronwall uniqueness.
* `Papers.arxiv_2203_00142.completeFirstOrder_gap_ge_initial`,
  `Papers.arxiv_2203_00142.completeFirstOrder_maxSet_gap_ge_initial`,
  `Papers.arxiv_2203_00142.tendsto_completeFirstOrder_maxSet`: Lemma ,
  `\eqref{F-7}`, and Theorem  characterizing the limit in `ℰ_m`.
* `Papers.arxiv_2203_00142.completeFirstOrder_stable_dirac`,
  `Papers.arxiv_2203_00142.completeFirstOrder_unstable_equilibriumSetCard`,
  `Papers.arxiv_2203_00142.volume_completeFirstOrder_tieSet_eq_zero`: stability of `ℰ_1`,
  instability of `⋃_{m ≥ 2} ℰ_m`, and measure-zero tie hyperplanes.
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology ProbabilityTheory MeasureTheory
open scoped BigOperators

section EnergyAndBarbalat

/-- Energy identity for `SolvesCompleteFirstOrder κ θ ρ` with symmetric edge weight `θ`:
`d/dt (∑ j, ρ_j²) = κ * ∑ j, ∑ k, θ(ρ_j, ρ_k) * (ρ_j - ρ_k)²`. -/
theorem hasDerivAt_sum_sq_completeFirstOrder {V : Type*} [Fintype V] {κ : ℝ}
    {θ : ℝ → ℝ → ℝ} {ρ : ℝ → V → ℝ} (hθsym : ∀ x y, θ x y = θ y x)
    (hsol : SolvesCompleteFirstOrder κ θ ρ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∑ j : V, ρ s j ^ 2)
      (κ * ∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) ^ 2) t := by
  have hterm : ∀ j : V, HasDerivAt (fun s ↦ ρ s j ^ 2)
      (2 * ρ t j * (κ * ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k))) t := fun j ↦
    ((hsol.deriv t ht j).pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
  have hswap : (∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * ρ t j * (ρ t j - ρ t k)) =
      -∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * ρ t k * (ρ t j - ρ t k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hθsym (ρ t j) (ρ t k)]; ring
  have h2 : 2 * (∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * ρ t j * (ρ t j - ρ t k)) =
      ∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) ^ 2 := by
    have hdiff : (∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) ^ 2) =
        (∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * ρ t j * (ρ t j - ρ t k)) -
        (∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * ρ t k * (ρ t j - ρ t k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hmul : (∑ j : V, 2 * ρ t j * (κ * ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k))) =
      κ * (2 * ∑ j : V, ∑ k : V, θ (ρ t j) (ρ t k) * ρ t j * (ρ t j - ρ t k)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmul, h2]

private lemma completeEdgeWeight_bound {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) :
    ∃ K : NNReal,
      LipschitzOnWith K (fun p : ℝ × ℝ ↦ θ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |θ x y| ≤ |θ 0 0| + (K : ℝ) := by
  rcases hθ.lipschitz with ⟨K, hK⟩
  refine ⟨K, hK, fun x hx y hy ↦ ?_⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hdist := hK.dist_le_mul (x := (x, y)) (y := (0, 0)) ⟨hx, hy⟩ h00
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at hdist
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  calc |θ x y| ≤ |θ x y - θ 0 0| + |θ 0 0| := by
        simpa only [sub_add_cancel] using abs_add_le (θ x y - θ 0 0) (θ 0 0)
    _ ≤ (K : ℝ) * max |x| |y| + |θ 0 0| := add_le_add hdist le_rfl
    _ ≤ (K : ℝ) * 1 + |θ 0 0| :=
        add_le_add (mul_le_mul_of_nonneg_left (max_le hx1 hy1) K.coe_nonneg) le_rfl
    _ = |θ 0 0| + (K : ℝ) := by ring

private lemma completeFirstOrder_lipschitzOn_Ici {V : Type*} [Fintype V] {κ : ℝ}
    {θ : ℝ → ℝ → ℝ} {ρ : ℝ → V → ℝ} (hθ : IsEdgeWeight θ)
    (hsol : SolvesCompleteFirstOrder κ θ ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ≥ 0, ∀ t ≥ 0, ∀ j : V, |ρ t j - ρ s j| ≤ L * |t - s| := by
  obtain ⟨K, _, hbdθ⟩ := completeEdgeWeight_bound hθ
  let M : ℝ := |θ 0 0| + (K : ℝ)
  let L : ℝ := |κ| * (Fintype.card V : ℝ) * M
  have hM : 0 ≤ M := by positivity
  refine ⟨L, by positivity, fun s hs t ht j ↦ ?_⟩
  have hbd : ∀ u ∈ Ici (0 : ℝ),
      ‖κ * ∑ k : V, θ (ρ u j) (ρ u k) * (ρ u j - ρ u k)‖ ≤ L := fun u hu ↦ by
    have hprob := hsol.prob u hu
    rw [Real.norm_eq_abs, abs_mul]
    calc |κ| * |∑ k : V, θ (ρ u j) (ρ u k) * (ρ u j - ρ u k)|
        ≤ |κ| * ∑ k : V, |θ (ρ u j) (ρ u k) * (ρ u j - ρ u k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg κ)
      _ ≤ |κ| * ∑ _k : V, M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (abs_nonneg κ)
          rw [abs_mul]
          have hj_m := hprob.mem_Icc j
          have hk_m := hprob.mem_Icc k
          have hdiff : |ρ u j - ρ u k| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hj_m.1, hk_m.2], by linarith [hj_m.2, hk_m.1]⟩
          calc |θ (ρ u j) (ρ u k)| * |ρ u j - ρ u k| ≤ M * 1 :=
                mul_le_mul (hbdθ _ hj_m _ hk_m) hdiff (abs_nonneg _) hM
            _ = M := mul_one M
      _ = L := by simp [L, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ ρ u j) (fun u hu ↦ (hsol.deriv u hu j).hasDerivWithinAt) hbd hs ht

/-- Barbalat dissipation limit: for `κ > 0` and `IsEdgeWeight θ`,
`θ(ρ_j(t), ρ_k(t)) (ρ_j(t) - ρ_k(t))² → 0` as `t → ∞` for all vertices `j, k : V`. -/
theorem tendsto_edge_dissipation_zero_completeFirstOrder {V : Type*} [Fintype V] {κ : ℝ}
    (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) (j k : V) :
    Tendsto (fun t ↦ θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) ^ 2) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ ∑ i : V, ρ t i ^ 2
  let g' : ℝ → ℝ := fun t ↦ κ * ∑ i : V, ∑ l : V, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2
  have hg_deriv : ∀ t ≥ 0, HasDerivAt g (g' t) t :=
    fun t ht ↦ hasDerivAt_sum_sq_completeFirstOrder hθ.symm hsol ht
  have hg_mono : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg hκ.le (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hθ.nonneg _ _ ((hsol.prob t (interior_subset ht)).nonneg i)
        ((hsol.prob t (interior_subset ht)).nonneg l)) (sq_nonneg _)))
  let L : ℝ := sSup (g '' Ici 0)
  have hS_ne : (g '' Ici 0).Nonempty := ⟨g 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove (g '' Ici 0) := ⟨1, by
    rintro _ ⟨t, ht, rfl⟩
    calc g t ≤ ∑ i : V, ρ t i := Finset.sum_le_sum fun i _ ↦ by
            have hm := (hsol.prob t ht).mem_Icc i; nlinarith [hm.1, hm.2]
      _ = 1 := (hsol.prob t ht).sum_eq_one⟩
  have hg_lim : Tendsto g atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨T, hT, rfl⟩, hTL⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self L hε)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hgt_le : g t ≤ L := le_csSup hS_bdd ⟨t, ht0, rfl⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt_le)]
    linarith [hg_mono hT ht0 ((le_max_left T 0).trans ht)]
  obtain ⟨L_lip, _, hLip⟩ := completeFirstOrder_lipschitzOn_Ici hθ hsol
  let Kbox : Set (V → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
  let Φ : (V → ℝ) → ℝ := fun η ↦ κ * ∑ i : V, ∑ l : V, θ (η i) (η l) * (η i - η l) ^ 2
  have hΦ_cont : ContinuousOn Φ Kbox := continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun l _ ↦
      (hθ.continuous.comp (s := Kbox)
        ((continuous_apply i).prodMk (continuous_apply l)).continuousOn
        fun η hη ↦ ⟨hη i (mem_univ _), hη l (mem_univ _)⟩).mul
        (((continuous_apply i).sub (continuous_apply l)).pow 2).continuousOn)
  have hΦ_uc : UniformContinuousOn Φ Kbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont
  have hρ_uc : UniformContinuousOn ρ (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    refine fun ε hε ↦ ⟨ε / (L_lip + 1), by positivity, fun s hs t ht hdist ↦ ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i; rw [Real.dist_eq] at hdist ⊢
    calc |ρ s i - ρ t i| ≤ L_lip * |s - t| := hLip t ht s hs i
      _ ≤ L_lip * (ε / (L_lip + 1)) := by gcongr
      _ < (L_lip + 1) * (ε / (L_lip + 1)) := by
          have hpos : 0 < ε / (L_lip + 1) := by positivity
          nlinarith
      _ = ε := by field_simp
  have hg'_zero : Tendsto g' atTop (𝓝 0) := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt
    hg_lim hg_deriv (hΦ_uc.comp hρ_uc fun t ht i _ ↦ (hsol.prob t ht).mem_Icc i)
  have hsum_zero : Tendsto (fun t ↦ ∑ i : V, ∑ l : V, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2)
      atTop (𝓝 0) := by simpa [g', hκ.ne'] using hg'_zero.const_mul κ⁻¹
  have hle : ∀ t ≥ 0, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) ^ 2 ≤
      ∑ i : V, ∑ l : V, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2 := fun t ht ↦ by
    have hinner : θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) ^ 2 ≤
        ∑ l : V, θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2 :=
      Finset.single_le_sum
        (f := fun l ↦ θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2)
        (fun l _ ↦ mul_nonneg (hθ.nonneg _ _ ((hsol.prob t ht).nonneg j)
          ((hsol.prob t ht).nonneg l)) (sq_nonneg (ρ t j - ρ t l)))
        (Finset.mem_univ k)
    exact hinner.trans (Finset.single_le_sum
      (f := fun i ↦ ∑ l : V, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg
        (hθ.nonneg _ _ ((hsol.prob t ht).nonneg i) ((hsol.prob t ht).nonneg l))
        (sq_nonneg (ρ t i - ρ t l)))
      (Finset.mem_univ j))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    ((eventually_ge_atTop 0).mono fun t ht ↦ mul_nonneg
      (hθ.nonneg _ _ ((hsol.prob t ht).nonneg j) ((hsol.prob t ht).nonneg k)) (sq_nonneg _))
    ((eventually_ge_atTop 0).mono hle)

private lemma completeEquilibriumSet_separated {V : Type*} [Fintype V]
    {η η' : V → ℝ} (hη : η ∈ completeEquilibriumSet V) (hη' : η' ∈ completeEquilibriumSet V)
    (hne : η ≠ η') :
    ∃ i : V, (1 : ℝ) / Fintype.card V ≤ |η i - η' i| := by
  classical
  rw [completeEquilibriumSet_def] at hη hη'
  simp only [mem_iUnion, mem_Icc, exists_prop] at hη hη'
  rcases hη with ⟨m, ⟨hm1, hm2⟩, hηm⟩
  rcases hη' with ⟨m', ⟨hm'1, hm'2⟩, hη'm⟩
  rw [equilibriumSetCard_def] at hηm hη'm
  rcases hηm with ⟨_, s, hscard, hsval⟩
  rcases hη'm with ⟨_, s', hs'card, hs'val⟩
  have hss' : s ≠ s' := fun heq ↦ hne (funext fun i ↦ by
    rw [hsval i, hs'val i, heq, ← hscard, heq, hs'card])
  have hdiff : (∃ i, i ∈ s ∧ i ∉ s') ∨ (∃ i, i ∈ s' ∧ i ∉ s) := by
    by_contra hnone; push Not at hnone
    exact hss' (Finset.ext fun i ↦ ⟨hnone.1 i, hnone.2 i⟩)
  rcases hdiff with ⟨i, his, his'⟩ | ⟨i, his', his⟩
  · refine ⟨i, ?_⟩
    rw [hsval i, hs'val i]
    simp only [his, his', ↓reduceIte, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / m)]
    exact one_div_le_one_div_of_le (by exact_mod_cast hm1) (by exact_mod_cast hm2)
  · refine ⟨i, ?_⟩
    rw [hsval i, hs'val i]
    simp only [his, his', ↓reduceIte, zero_sub, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / m')]
    exact one_div_le_one_div_of_le (by exact_mod_cast hm'1) (by exact_mod_cast hm'2)

private lemma isOpen_pi_ball {V : Type*} [Finite V] (η : V → ℝ) (ε : ℝ) :
    IsOpen {x : V → ℝ | ∀ i : V, |x i - η i| < ε} := by
  have heq : {x : V → ℝ | ∀ i : V, |x i - η i| < ε} = ⋂ i : V, {x | |x i - η i| < ε} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

/-- Every solution of `SolvesCompleteFirstOrder κ θ ρ` with `κ > 0` and `IsEdgeWeight θ`
converges to a single equilibrium `η₀ ∈ completeEquilibriumSet V` as `t → ∞`. -/
theorem exists_tendsto_completeEquilibriumSet {V : Type*} [Fintype V] {κ : ℝ} (hκ : 0 < κ)
    {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) :
    ∃ η₀ ∈ completeEquilibriumSet V, Tendsto ρ atTop (𝓝 η₀) := by
  classical
  have : Nonempty V := (hsol.prob 0 le_rfl).nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let S : Set (V → ℝ) := {η | IsProbDist η}
  have hS_nonneg_closed : IsClosed {η : V → ℝ | ∀ i : V, 0 ≤ η i} := by
    have : {η : V → ℝ | ∀ i : V, 0 ≤ η i} = ⋂ i : V, {η : V → ℝ | 0 ≤ η i} := by ext; simp
    rw [this]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hS_compact : IsCompact S := ((isCompact_univ_pi fun _ : V ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      continuous_const)).of_isClosed_subset
    (hS_nonneg_closed.inter (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      continuous_const)) fun η hη ↦ ⟨fun i _ ↦ hη.mem_Icc i, hη.sum_eq_one⟩
  let W : (V → ℝ) → ℝ := fun η ↦ ∑ j : V, ∑ k : V, θ (η j) (η k) * (η j - η k) ^ 2
  have hW_cont : ContinuousOn W S := continuousOn_finsetSum _ fun j _ ↦
    continuousOn_finsetSum _ fun k _ ↦
      (hθ.continuous.comp (s := S) ((continuous_apply j).prodMk (continuous_apply k)).continuousOn
        fun η hη ↦ ⟨hη.mem_Icc j, hη.mem_Icc k⟩).mul
        (((continuous_apply j).sub (continuous_apply k)).pow 2).continuousOn
  have hW_nn : ∀ η ∈ S, 0 ≤ W η := fun η hη ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hθ.nonneg _ _ (hη.nonneg j) (hη.nonneg k)) (sq_nonneg _)
  have hW_zero_iff : ∀ η ∈ S, W η = 0 ↔ η ∈ completeEquilibriumSet V := by
    intro η hη; rw [← graphEquilibriumSet_top_eq_completeEquilibriumSet, graphEquilibriumSet_def]
    refine ⟨fun hW0 ↦ ⟨hη, fun j k _ ↦ ?_⟩, fun ⟨_, hadj⟩ ↦ ?_⟩
    · have hnn : ∀ a b : V, 0 ≤ θ (η a) (η b) * (η a - η b) ^ 2 := fun a b ↦
        mul_nonneg (hθ.nonneg _ _ (hη.nonneg a) (hη.nonneg b)) (sq_nonneg _)
      have hjk := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn j b).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ hnn a b).mp hW0 j (Finset.mem_univ j)) k (Finset.mem_univ k)
      rcases mul_eq_zero.mp hjk with hθ0 | hsq0
      · right; rw [hθ.eq_zero_iff (η j) (η k) (hη.nonneg j) (hη.nonneg k)] at hθ0
        rcases hθ0 with hj0 | hk0
        · rw [hj0, min_eq_left (hη.nonneg k)]
        · rw [hk0, min_eq_right (hη.nonneg j)]
      · left; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · rcases hadj j k hjk with heq | hmin
        · simp [heq]
        · have h0 : η j = 0 ∨ η k = 0 := by
            rcases min_cases (η j) (η k) with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
          simp [(hθ.eq_zero_iff (η j) (η k) (hη.nonneg j) (hη.nonneg k)).mpr h0]
  have hW_tendsto : Tendsto (fun t ↦ W (ρ t)) atTop (𝓝 0) := by
    simpa [W] using tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_edge_dissipation_zero_completeFirstOrder hκ hθ hsol j k
  have hnear : ∀ ε > 0, ∀ᶠ t in atTop,
      ∃ η ∈ completeEquilibriumSet V, ∀ i : V, |ρ t i - η i| < ε := by
    intro ε hε
    let U : Set (V → ℝ) := ⋃ η ∈ completeEquilibriumSet V, {x | ∀ i : V, |x i - η i| < ε}
    have hU_open : IsOpen U := isOpen_biUnion fun η _ ↦ isOpen_pi_ball η ε
    by_cases hne_off : (S \ U).Nonempty
    · obtain ⟨η_min, hη_mem, hη_le⟩ :=
        (hS_compact.diff hU_open).exists_isMinOn hne_off (hW_cont.mono sdiff_subset)
      have hpos_min : 0 < W η_min := lt_of_le_of_ne (hW_nn η_min hη_mem.1) fun h0 ↦
        hη_mem.2 (mem_biUnion ((hW_zero_iff η_min hη_mem.1).mp h0.symm) fun i ↦ by simp [hε])
      filter_upwards [eventually_ge_atTop 0, hW_tendsto (Iio_mem_nhds hpos_min)] with t ht hW_lt
      by_contra hnotU; push Not at hnotU
      have hρU : ρ t ∉ U := by simpa [U] using hnotU
      exact absurd (hη_le ⟨hsol.prob t ht, hρU⟩) (not_le_of_gt (mem_Iio.mp hW_lt))
    · rw [Set.not_nonempty_iff_eq_empty] at hne_off
      filter_upwards [eventually_ge_atTop 0] with t ht
      by_contra hnotU; push Not at hnotU
      have hρU : ρ t ∉ U := by simpa [U] using hnotU
      have hmem : ρ t ∈ S \ U := ⟨hsol.prob t ht, hρU⟩
      rw [hne_off] at hmem; exact hmem
  let ε₀ : ℝ := 1 / (3 * (Fintype.card V : ℝ))
  have hε₀ : 0 < ε₀ := by positivity
  have h2eps : 2 * ε₀ < 1 / (Fintype.card V : ℝ) := by
    dsimp [ε₀]; rw [show 2 * (1 / (3 * (Fintype.card V : ℝ))) = 2 / (3 * (Fintype.card V : ℝ))
      by ring, div_lt_div_iff₀ (by positivity) hcard_pos]; linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hnear ε₀ hε₀)
  let T : ℝ := max T0 0
  obtain ⟨η₀, hη₀_mem, hη₀_near⟩ := hT0 T (le_max_left T0 0)
  let A : Set (V → ℝ) := {x | ∀ i : V, |x i - η₀ i| < ε₀}
  let B : Set (V → ℝ) := ⋃ η ∈ completeEquilibriumSet V \ {η₀}, {x | ∀ i : V, |x i - η i| < ε₀}
  have hρ_cont : ContinuousOn ρ (Ici T) := fun t ht ↦ (continuousAt_pi.mpr fun j ↦
    (hsol.deriv t ((le_max_right T0 0).trans ht) j).continuousAt).continuousWithinAt
  have hsep_ball : ∀ {x η : V → ℝ}, η ∈ completeEquilibriumSet V → η ≠ η₀ →
      (∀ i : V, |x i - η₀ i| < ε₀) → (∀ i : V, |x i - η i| < ε₀) → False :=
    fun {x η} hη hne hx1 hx2 ↦ by
    obtain ⟨i, hi⟩ := completeEquilibriumSet_separated hη₀_mem hη hne.symm
    have htri : |η₀ i - η i| ≤ |x i - η₀ i| + |x i - η i| := by
      have : η₀ i - η i = (x i - η i) - (x i - η₀ i) := by ring
      rw [this]; calc |(x i - η i) - (x i - η₀ i)| ≤ _ := abs_sub _ _
        _ = |x i - η₀ i| + |x i - η i| := add_comm _ _
    linarith [hx1 i, hx2 i]
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    simp only [B, mem_iUnion, Set.mem_sdiff, mem_singleton_iff, exists_prop] at hxB
    rcases hxB with ⟨η, ⟨hη_mem, hne⟩, hxη⟩; exact hsep_ball hη_mem hne hxA hxη
  have hsub : ρ '' Ici T ⊆ A ∪ B := by
    rintro x ⟨t, ht, rfl⟩
    obtain ⟨η, hη_mem, hη_near⟩ := hT0 t ((le_max_left T0 0).trans ht)
    exact (eq_or_ne η η₀).elim (fun h ↦ Or.inl (by simpa [A, h] using hη_near))
      fun h ↦ Or.inr (mem_biUnion ⟨hη_mem, h⟩ hη_near)
  have himg_A : ρ '' Ici T ⊆ A := (isPreconnected_Ici.image ρ hρ_cont).subset_left_of_subset_union
    (isOpen_pi_ball η₀ ε₀) (isOpen_biUnion fun η _ ↦ isOpen_pi_ball η ε₀) hdisj hsub
    ⟨ρ T, ⟨T, le_rfl, rfl⟩, hη₀_near⟩
  refine ⟨η₀, hη₀_mem, tendsto_pi_nhds.mpr fun j ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (hnear (min δ ε₀) (lt_min hδ hε₀))
  refine ⟨max T T1, fun t ht ↦ ?_⟩
  obtain ⟨η, hη_mem, hη_near⟩ := hT1 t ((le_max_right T T1).trans ht)
  have heq : η = η₀ := by
    by_contra hne; exact hsep_ball hη_mem hne (himg_A ⟨t, (le_max_left T T1).trans ht, rfl⟩)
      fun i ↦ (hη_near i).trans_le (min_le_right δ ε₀)
  subst heq; rw [Real.dist_eq]; exact (hη_near j).trans_le (min_le_left δ ε₀)

/-- Edge dichotomy `\eqref{F-14}` on the complete graph: for every `j, k : V`, either
`min (ρ_j(t)) (ρ_k(t)) → 0` or `ρ_j(t) - ρ_k(t) → 0`. -/
theorem completeFirstOrder_dichotomy {V : Type*} [Fintype V] {κ : ℝ} (hκ : 0 < κ)
    {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) (j k : V) :
    Tendsto (fun t ↦ min (ρ t j) (ρ t k)) atTop (𝓝 0) ∨
      Tendsto (fun t ↦ ρ t j - ρ t k) atTop (𝓝 0) := by
  obtain ⟨η₀, hη₀_mem, hlim⟩ := exists_tendsto_completeEquilibriumSet hκ hθ hsol
  rw [← graphEquilibriumSet_top_eq_completeEquilibriumSet, graphEquilibriumSet_def] at hη₀_mem
  have hj := (tendsto_pi_nhds.mp hlim) j
  have hk := (tendsto_pi_nhds.mp hlim) k
  by_cases hjk : j = k
  · right; subst hjk; simp
  · rcases hη₀_mem.2 j k hjk with heq | hmin
    · right; simpa [heq] using hj.sub hk
    · left; simpa [hmin] using hj.min hk

/-- Since `∑ i, ρ_i(t) = 1`, at least one coordinate does not converge to `0` (`L423`). -/
theorem exists_not_tendsto_zero_completeFirstOrder {V : Type*} [Fintype V] {κ : ℝ}
    {θ : ℝ → ℝ → ℝ} {ρ : ℝ → V → ℝ} (hsol : SolvesCompleteFirstOrder κ θ ρ) :
    ∃ j : V, ¬ Tendsto (fun t ↦ ρ t j) atTop (𝓝 0) := by
  by_contra hnone; push Not at hnone
  have hsum_zero : Tendsto (fun t ↦ ∑ j : V, ρ t j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hnone j
  have hsum_one : Tendsto (fun t ↦ ∑ j : V, ρ t j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht ↦
      ((hsol.prob t ht).sum_eq_one).symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hsum_zero hsum_one
  norm_num at h01

end EnergyAndBarbalat

section UniquenessAndOrder

private lemma completeFirstOrder_diff_deriv_le {V : Type*} [Fintype V] {κ : ℝ}
    {θ : ℝ → ℝ → ℝ} {ρ : ℝ → V → ℝ} (hθ : IsEdgeWeight θ)
    (hsol : SolvesCompleteFirstOrder κ θ ρ) (i j : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
      |κ * ∑ k : V, θ (ρ t i) (ρ t k) * (ρ t i - ρ t k) -
        κ * ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k)| ≤ C * |ρ t i - ρ t j| := by
  obtain ⟨K, hK, hbdθ⟩ := completeEdgeWeight_bound hθ
  let M : ℝ := |θ 0 0| + (K : ℝ)
  let C : ℝ := |κ| * (Fintype.card V : ℝ) * (M + (K : ℝ))
  have hM : 0 ≤ M := by positivity
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have hprob := hsol.prob t ht
  have hθ_lip : ∀ k : V, |θ (ρ t i) (ρ t k) - θ (ρ t j) (ρ t k)| ≤ (K : ℝ) * |ρ t i - ρ t j| :=
    fun k ↦ by
      have hdist := hK.dist_le_mul (x := (ρ t i, ρ t k)) (y := (ρ t j, ρ t k))
        ⟨hprob.mem_Icc i, hprob.mem_Icc k⟩ ⟨hprob.mem_Icc j, hprob.mem_Icc k⟩
      rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg _)] at hdist
  have hrew : κ * ∑ k : V, θ (ρ t i) (ρ t k) * (ρ t i - ρ t k) -
      κ * ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) =
      κ * ∑ k : V, (θ (ρ t i) (ρ t k) * (ρ t i - ρ t j) +
        (θ (ρ t i) (ρ t k) - θ (ρ t j) (ρ t k)) * (ρ t j - ρ t k)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (κ * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hrew, abs_mul]
  calc |κ| * |∑ k : V, (θ (ρ t i) (ρ t k) * (ρ t i - ρ t j) +
        (θ (ρ t i) (ρ t k) - θ (ρ t j) (ρ t k)) * (ρ t j - ρ t k))|
      ≤ |κ| * ∑ k : V, |θ (ρ t i) (ρ t k) * (ρ t i - ρ t j) +
          (θ (ρ t i) (ρ t k) - θ (ρ t j) (ρ t k)) * (ρ t j - ρ t k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg κ)
    _ ≤ |κ| * ∑ _k : V, (M + (K : ℝ)) * |ρ t i - ρ t j| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (abs_nonneg κ)
        have hj_m := hprob.mem_Icc j; have hk_m := hprob.mem_Icc k
        have hdiff_jk : |ρ t j - ρ t k| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hj_m.1, hk_m.2], by linarith [hj_m.2, hk_m.1]⟩
        calc _ ≤ |θ (ρ t i) (ρ t k) * (ρ t i - ρ t j)| +
              |(θ (ρ t i) (ρ t k) - θ (ρ t j) (ρ t k)) * (ρ t j - ρ t k)| := abs_add_le _ _
          _ = |θ (ρ t i) (ρ t k)| * |ρ t i - ρ t j| +
              |θ (ρ t i) (ρ t k) - θ (ρ t j) (ρ t k)| * |ρ t j - ρ t k| := by rw [abs_mul, abs_mul]
          _ ≤ M * |ρ t i - ρ t j| + ((K : ℝ) * |ρ t i - ρ t j|) * 1 := add_le_add
              (mul_le_mul_of_nonneg_right (hbdθ _ (hprob.mem_Icc i) _ hk_m) (abs_nonneg _))
              (mul_le_mul (hθ_lip k) hdiff_jk (abs_nonneg _) (by positivity))
          _ = (M + (K : ℝ)) * |ρ t i - ρ t j| := by ring
    _ = C * |ρ t i - ρ t j| := by simp [C, Finset.sum_const, nsmul_eq_mul]; ring

/-- Coordinate equality preservation (Lemma L429–431): if `ρ 0 i = ρ 0 j`, then
`ρ t i = ρ t j` for all `t ≥ 0`. -/
theorem equal_of_equal_initial_completeFirstOrder {V : Type*} [Fintype V] {κ : ℝ}
    {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) {i j : V} (heq : ρ 0 i = ρ 0 j)
    {t : ℝ} (ht : 0 ≤ t) :
    ρ t i = ρ t j := by
  obtain ⟨C, _, hC⟩ := completeFirstOrder_diff_deriv_le hθ hsol i j
  let g : ℝ → ℝ := fun s ↦ ρ s i - ρ s j
  have hg_deriv : ∀ s ≥ 0, HasDerivAt g
      (κ * ∑ k : V, θ (ρ s i) (ρ s k) * (ρ s i - ρ s k) -
        κ * ∑ k : V, θ (ρ s j) (ρ s k) * (ρ s j - ρ s k)) s :=
    fun s hs ↦ (hsol.deriv s hs i).sub (hsol.deriv s hs j)
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C)
    (a := 0) (b := t) (fun s hs ↦ (hg_deriv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg_deriv s hs.1).hasDerivWithinAt) (by simp [g, heq])
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hC s hs.1) t ⟨ht, le_rfl⟩)

/-- Strict order preservation via time-reversed Gronwall uniqueness: if `ρ 0 j < ρ 0 i`, then
`ρ t j < ρ t i` for all `t ≥ 0`. -/
theorem lt_of_lt_initial_completeFirstOrder {V : Type*} [Fintype V] {κ : ℝ}
    {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) {i j : V} (hlt : ρ 0 j < ρ 0 i)
    {t : ℝ} (ht : 0 ≤ t) :
    ρ t j < ρ t i := by
  by_contra hnot
  have hd_cont : ContinuousOn (fun s ↦ ρ s i - ρ s j) (Icc 0 t) :=
    fun s hs ↦ ((hsol.deriv s hs.1 i).sub (hsol.deriv s hs.1 j)).continuousAt.continuousWithinAt
  have hmem0 : (0 : ℝ) ∈ Icc (ρ t i - ρ t j) (ρ 0 i - ρ 0 j) :=
    ⟨by linarith [not_lt.mp hnot], by linarith⟩
  obtain ⟨t₀, ht₀, hd_eq⟩ := intermediate_value_Icc' ht hd_cont hmem0
  obtain ⟨C, _, hC⟩ := completeFirstOrder_diff_deriv_le hθ hsol i j
  let r : ℝ → ℝ := fun s ↦ ρ (t₀ - s) i - ρ (t₀ - s) j
  have hr_deriv : ∀ s ∈ Icc 0 t₀, HasDerivAt r
      (-(κ * ∑ k : V, θ (ρ (t₀ - s) i) (ρ (t₀ - s) k) * (ρ (t₀ - s) i - ρ (t₀ - s) k) -
        κ * ∑ k : V, θ (ρ (t₀ - s) j) (ρ (t₀ - s) k) * (ρ (t₀ - s) j - ρ (t₀ - s) k))) s :=
    fun s hs ↦ (((hsol.deriv (t₀ - s) (sub_nonneg.mpr hs.2) i).sub
      (hsol.deriv (t₀ - s) (sub_nonneg.mpr hs.2) j)).comp s
      ((hasDerivAt_id s).const_sub t₀)).congr_deriv (by ring)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C) (a := 0) (b := t₀)
    (fun s hs ↦ (hr_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hr_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simpa [r] using hd_eq)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
      exact hC (t₀ - s) (sub_nonneg.mpr hs.2.le))
    t₀ ⟨ht₀.1, le_rfl⟩
  simp only [r, sub_self] at hzero
  linarith

end UniquenessAndOrder

section GapPreservationAndTheorem31

private lemma gap_ge_initial_of_deriv_nonneg_at_argMax {V : Type*} {s : Finset V}
    (hs : s.Nonempty) {f : ℝ → V → ℝ} {i₀ : V}
    (hf_deriv : ∀ t ≥ 0, ∀ k : V, ∃ d : ℝ, HasDerivAt (fun u ↦ f u k) d t)
    (hinit : ∀ k ∈ s, f 0 k < f 0 i₀)
    (hcrossing : ∀ t ≥ 0, ∀ l ∈ s, (∀ k ∈ s, f t k ≤ f t l) → f t l < f t i₀ →
      ∃ d : ℝ, HasDerivAt (fun u ↦ f u i₀ - f u l) d t ∧ 0 ≤ d) :
    ∀ t ≥ 0, ∀ k ∈ s, f 0 i₀ - s.sup' hs (f 0) ≤ f t i₀ - f t k := by
  let g₀ : ℝ := f 0 i₀ - s.sup' hs (f 0)
  have hg₀_pos : 0 < g₀ := by
    obtain ⟨k₀, hk₀, hsup⟩ := Finset.exists_mem_eq_sup' hs (f 0)
    dsimp [g₀]; rw [hsup]; exact sub_pos.mpr (hinit k₀ hk₀)
  intro T hT j hj
  by_contra hnot
  have hlt_T : f T i₀ - f T j < g₀ := not_le.mp hnot
  let δ : ℝ := min ((g₀ - (f T i₀ - f T j)) / (2 * (T + 1))) (g₀ / (2 * (T + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hT1 : 0 < (2 : ℝ) * (T + 1) := by positivity
  have hδ_T2 : δ * T < g₀ / 2 := by
    calc δ * T ≤ (g₀ / (2 * (T + 1))) * T := mul_le_mul_of_nonneg_right (min_le_right _ _) hT
      _ < g₀ / 2 := by rw [div_mul_eq_mul_div, div_lt_div_iff₀ hT1 zero_lt_two]; nlinarith
  let h : ℝ → ℝ := fun u ↦ f u i₀ - s.sup' hs (f u) - g₀ + δ * u
  have hf_cont : ∀ k : V, ContinuousOn (fun u ↦ f u k) (Icc 0 T) := fun k u hu ↦ by
    obtain ⟨d, hd⟩ := hf_deriv u hu.1 k; exact hd.continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    (((hf_cont i₀).sub (ContinuousOn.finset_sup'_apply hs fun k _ ↦ hf_cont k)).sub
      continuousOn_const).add (continuousOn_const.mul continuousOn_id)
  let A : Set ℝ := {t ∈ Icc 0 T | ∀ u ∈ Icc 0 t, 0 ≤ h u}
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun u hu ↦ by
    have : u = 0 := le_antisymm hu.2 hu.1; subst this; simp [h, g₀]⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_0 : 0 ≤ t₀ := le_csSup hA_bdd hA0
  have ht₀_T : t₀ ≤ T := csSup_le ⟨0, hA0⟩ fun _ ht ↦ ht.1.2
  have h_nn_Ico : ∀ u ∈ Ico 0 t₀, 0 ≤ h u := fun u hu ↦
    let ⟨t, htA, hut⟩ := (lt_csSup_iff hA_bdd ⟨0, hA0⟩).mp hu.2
    htA.2 u ⟨hu.1, hut.le⟩
  have hh_t₀_nn : 0 ≤ h t₀ := by
    rcases ht₀_0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp [h, g₀]
    · have : (𝓝[Ico 0 t₀] t₀).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      exact ge_of_tendsto ((hh_cont t₀ ⟨ht₀_0, ht₀_T⟩).mono_left
        (nhdsWithin_mono t₀ (fun u (hu : u ∈ Ico 0 t₀) ↦ ⟨hu.1, hu.2.le.trans ht₀_T⟩)))
        (eventually_nhdsWithin_of_forall h_nn_Ico)
  have hA_t₀ : t₀ ∈ A := ⟨⟨ht₀_0, ht₀_T⟩, fun u hu ↦
    (hu.2.eq_or_lt).elim (fun h_eq ↦ h_eq ▸ hh_t₀_nn) fun hlt ↦ h_nn_Ico u ⟨hu.1, hlt⟩⟩
  have hh_T_neg : h T < 0 := by
    have := Finset.le_sup' (f T) hj
    have hδ_T1 : δ * T < g₀ - (f T i₀ - f T j) := by
      calc δ * T ≤ ((g₀ - (f T i₀ - f T j)) / (2 * (T + 1))) * T :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hT
        _ < (g₀ - (f T i₀ - f T j)) * 1 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hT1]; nlinarith
        _ = _ := mul_one _
    dsimp [h]; linarith
  have ht₀_lt_T : t₀ < T := (ht₀_T.eq_or_lt).elim (fun heq ↦ by rw [heq] at hh_t₀_nn; linarith) id
  have hh_t₀_eq : h t₀ = 0 := by
    refine le_antisymm ?_ hh_t₀_nn
    by_contra hpos; have hpos' : 0 < h t₀ := not_le.mp hpos
    obtain ⟨η, hη, hη_sub⟩ := Metric.continuousWithinAt_iff.mp
      ((hh_cont t₀ ⟨ht₀_0, ht₀_T⟩).mono_left
        (nhdsWithin_mono t₀ (fun u (hu : u ∈ Icc t₀ T) ↦ ⟨ht₀_0.trans hu.1, hu.2⟩)))
      (h t₀ / 2) (half_pos hpos')
    let t₁ := min T (t₀ + η / 2)
    have ht₀_t₁ : t₀ < t₁ := lt_min ht₀_lt_T (by linarith)
    have ht₁_A : t₁ ∈ A := ⟨⟨ht₀_0.trans ht₀_t₁.le, min_le_left _ _⟩, fun u hu ↦
      (le_or_gt u t₀).elim (fun hu0 ↦ hA_t₀.2 u ⟨hu.1, hu0⟩) fun h0u ↦ by
        have hd : dist u t₀ < η := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h0u)]
          linarith [hu.2, min_le_right T (t₀ + η / 2)]
        have hc := hη_sub (show u ∈ Icc t₀ T from ⟨h0u.le, hu.2.trans (min_le_left _ _)⟩) hd
        rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).1]⟩
    exact (not_le_of_gt ht₀_t₁) (le_csSup hA_bdd ht₁_A)
  have hex_neg : ∀ n : ℕ, ∃ u ∈ Ioc t₀ (min T (t₀ + 1 / ((n : ℝ) + 1))), h u < 0 := fun n ↦ by
    let b := min T (t₀ + 1 / ((n : ℝ) + 1))
    have ht₀_b : t₀ < b := lt_min ht₀_lt_T (lt_add_of_pos_right t₀ (by positivity))
    have hnot : ¬ ∀ u ∈ Icc 0 b, 0 ≤ h u := fun hall ↦
      (not_le_of_gt ht₀_b) (le_csSup hA_bdd ⟨⟨ht₀_0.trans ht₀_b.le, min_le_left _ _⟩, hall⟩)
    push Not at hnot; rcases hnot with ⟨u, hu, hu_neg⟩
    refine ⟨u, ⟨?_, hu.2⟩, hu_neg⟩
    by_contra hle; exact (not_le_of_gt hu_neg) (hA_t₀.2 u ⟨hu.1, not_lt.mp hle⟩)
  choose u hu_mem hu_neg using hex_neg
  have hex_l : ∀ n : ℕ, ∃ l ∈ s, f (u n) i₀ - f (u n) l - g₀ + δ * u n < 0 := fun n ↦ by
    obtain ⟨l, hl, hsup⟩ := Finset.exists_mem_eq_sup' hs (f (u n))
    exact ⟨l, hl, by have := hu_neg n; dsimp [h] at this; rwa [hsup] at this⟩
  choose l hl_mem hl_lt using hex_l
  obtain ⟨l₀, hinf⟩ := Finite.exists_infinite_fiber (f := fun n : ℕ ↦ (⟨l n, hl_mem n⟩ : s))
  have hl₀_inf : Set.Infinite {n : ℕ | l n = l₀} := by
    rw [Set.infinite_coe_iff] at hinf
    exact hinf.mono fun n hn ↦ by simpa using congrArg Subtype.val hn
  have hu_tendsto : Tendsto u atTop (𝓝 t₀) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds
    (by
      have ht1 := (tendsto_const_nhds (x := t₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ht1)
    (fun n ↦ (hu_mem n).1.le) (fun n ↦ (hu_mem n).2.trans (min_le_right _ _))
  obtain ⟨di₀, hdi₀⟩ := hf_deriv t₀ ht₀_0 i₀
  obtain ⟨dl₀, hdl₀⟩ := hf_deriv t₀ ht₀_0 l₀.1
  have hl₀_le : f t₀ i₀ - f t₀ l₀.1 - g₀ + δ * t₀ ≤ 0 := by
    have hcont : ContinuousAt (fun x ↦ f x i₀ - f x l₀.1 - g₀ + δ * x) t₀ :=
      ((hdi₀.continuousAt.sub hdl₀.continuousAt).sub continuousAt_const).add
        (continuousAt_const.mul continuousAt_id)
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn_le, hn_gt⟩ := ((Nat.frequently_atTop_iff_infinite.mpr hl₀_inf).and_eventually
      ((hcont.tendsto.comp hu_tendsto) (Ioi_mem_nhds hgt))).exists
    have hgt_n : 0 < f (u n) i₀ - f (u n) l₀.1 - g₀ + δ * u n := hn_gt
    have hfeq : f (u n) (l n) = f (u n) l₀.1 := congrArg (f (u n)) hn_le
    linarith [hl_lt n]
  have h0' : f t₀ i₀ - s.sup' hs (f t₀) - g₀ + δ * t₀ = 0 := hh_t₀_eq
  have hsup_t₀ : f t₀ l₀.1 = s.sup' hs (f t₀) :=
    le_antisymm (Finset.le_sup' (f t₀) l₀.2) (by linarith)
  have hlt_t₀ : f t₀ l₀.1 < f t₀ i₀ := by
    have : δ * t₀ < g₀ / 2 := (mul_le_mul_of_nonneg_left ht₀_T hδ_pos.le).trans_lt hδ_T2
    linarith
  obtain ⟨d, hd_deriv, hd_nn⟩ := hcrossing t₀ ht₀_0 l₀.1 l₀.2
    (fun k hk ↦ by rw [hsup_t₀]; exact Finset.le_sup' (f t₀) hk) hlt_t₀
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hd_deriv) (δ / 2) (half_pos hδ_pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tendsto η hη_pos
  obtain ⟨n, hln, hnN⟩ := hl₀_inf.exists_gt N
  have hslope_close := hη_ball (Set.mem_compl_singleton_iff.mpr (hu_mem n).1.ne') (hN n hnN.le)
  rw [Real.dist_eq, slope_def_field] at hslope_close
  have hun_gt : 0 < u n - t₀ := sub_pos.mpr (hu_mem n).1
  have hgap_un : f (u n) i₀ - f (u n) l₀.1 < g₀ - δ * u n := by
    have := hl_lt n; rw [show l n = l₀.1 from hln] at this; linarith
  have hslope_lt : ((f (u n) i₀ - f (u n) l₀.1) - (f t₀ i₀ - f t₀ l₀.1)) / (u n - t₀) < -δ := by
    rw [div_lt_iff₀ hun_gt]; nlinarith
  have hlt_d : (f (u n) i₀ - f (u n) l₀.1 - (f t₀ i₀ - f t₀ l₀.1)) / (u n - t₀) - d > -(δ / 2) :=
    (abs_lt.mp hslope_close).1
  linarith

/-- Gap preservation on `[0, 1]^2` for any weight of the form `θ(x, y) = θtilde (min x y)`
with `θ ≥ 0` on `[0, 1]^2` (covers both `IsMinIncreasingWeight` and `minPowWeight α`). -/
theorem completeFirstOrder_gap_ge_of_minProfile {V : Type*} [Fintype V] {κ : ℝ} (hκ : 0 < κ)
    {θ : ℝ → ℝ → ℝ} (θtilde : ℝ → ℝ)
    (hθ_nn : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ θ x y)
    (hθ_prof : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, θ x y = θtilde (min x y))
    {ρ : ℝ → V → ℝ} (hsol : SolvesCompleteFirstOrder κ θ ρ)
    {j₀ : V} [DecidableEq V] (hne : (Finset.univ.erase j₀).Nonempty)
    (hinit : ∀ j ≠ j₀, ρ 0 j < ρ 0 j₀) :
    ∀ t ≥ 0, ∀ j ≠ j₀,
      ρ 0 j₀ - (Finset.univ.erase j₀).sup' hne (fun k ↦ ρ 0 k) ≤ ρ t j₀ - ρ t j := by
  have hgap := gap_ge_initial_of_deriv_nonneg_at_argMax hne (f := ρ) (i₀ := j₀)
    (fun t ht k ↦ ⟨_, hsol.deriv t ht k⟩) (fun k hk ↦ hinit k (Finset.mem_erase.mp hk).1)
    (fun t ht l hl hmax hlt ↦ by
      refine ⟨_, (hsol.deriv t ht j₀).sub (hsol.deriv t ht l), ?_⟩
      have hl_ne : l ≠ j₀ := (Finset.mem_erase.mp hl).1
      have hprob := hsol.prob t ht
      have hsum_j0 : ∑ k : V, θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) =
          θ (ρ t j₀) (ρ t l) * (ρ t j₀ - ρ t l) +
            ∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), sub_self, mul_zero,
          zero_add, ← Finset.add_sum_erase (Finset.univ.erase j₀) _ hl]
      have hsum_l : ∑ k : V, θ (ρ t l) (ρ t k) * (ρ t l - ρ t k) =
          θ (ρ t l) (ρ t j₀) * (ρ t l - ρ t j₀) +
            ∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t l) (ρ t k) * (ρ t l - ρ t k) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), sub_self, mul_zero,
          zero_add, ← Finset.add_sum_erase (Finset.univ.erase l) _
            (Finset.mem_erase.mpr ⟨hl_ne.symm, Finset.mem_univ _⟩), Finset.erase_right_comm]
      have hθ_eq : ∀ k ∈ (Finset.univ.erase j₀).erase l,
          θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) - θ (ρ t l) (ρ t k) * (ρ t l - ρ t k) =
          θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t l) := fun k hk ↦ by
        have hkle := hmax k (Finset.mem_erase.mp hk).2
        rw [hθ_prof _ (hprob.mem_Icc j₀) _ (hprob.mem_Icc k), min_eq_right (hkle.trans hlt.le),
          hθ_prof _ (hprob.mem_Icc l) _ (hprob.mem_Icc k), min_eq_right hkle]; ring
      rw [← mul_sub, hsum_j0, hsum_l]
      have hs : (∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k)) -
          (∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t l) (ρ t k) * (ρ t l - ρ t k)) =
          ∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t l) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hθ_eq
      have hrew : (θ (ρ t j₀) (ρ t l) * (ρ t j₀ - ρ t l) +
            ∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k)) -
          (θ (ρ t l) (ρ t j₀) * (ρ t l - ρ t j₀) +
            ∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t l) (ρ t k) * (ρ t l - ρ t k)) =
          θ (ρ t l) (ρ t j₀) * (ρ t j₀ - ρ t l) + θ (ρ t j₀) (ρ t l) * (ρ t j₀ - ρ t l) +
          ∑ k ∈ (Finset.univ.erase j₀).erase l, θ (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t l) := by
        linarith
      rw [hrew]
      exact mul_nonneg hκ.le (add_nonneg (add_nonneg
        (mul_nonneg (hθ_nn _ (hprob.mem_Icc l) _ (hprob.mem_Icc j₀)) (sub_nonneg.mpr hlt.le))
        (mul_nonneg (hθ_nn _ (hprob.mem_Icc j₀) _ (hprob.mem_Icc l)) (sub_nonneg.mpr hlt.le)))
        (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hθ_nn _ (hprob.mem_Icc j₀) _ (hprob.mem_Icc k)) (sub_nonneg.mpr hlt.le))))
  exact fun t ht j hj ↦ hgap t ht j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- Lemma  (L441–450): if `0 < κ`, `IsMinIncreasingWeight θ`, and `ρ 0 j₀` is
strictly larger than all other initial coordinates, then for all `t ≥ 0` and `j ≠ j₀`,
`ρ 0 j₀ - max_{k ≠ j₀} ρ 0 k ≤ ρ t j₀ - ρ t j`. -/
theorem completeFirstOrder_gap_ge_initial {V : Type*} [Fintype V] [DecidableEq V] {κ : ℝ}
    (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ} (hθ : IsMinIncreasingWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) {j₀ : V} (hne : (Finset.univ.erase j₀).Nonempty)
    (hinit : ∀ j ≠ j₀, ρ 0 j < ρ 0 j₀) :
    ∀ t ≥ 0, ∀ j ≠ j₀,
      ρ 0 j₀ - (Finset.univ.erase j₀).sup' hne (fun k ↦ ρ 0 k) ≤ ρ t j₀ - ρ t j := by
  have hθdef := hθ; rw [isMinIncreasingWeight_def] at hθdef
  rcases hθdef with ⟨hEdge, θtilde, hprof, _⟩
  exact completeFirstOrder_gap_ge_of_minProfile hκ θtilde
    (fun x hx y hy ↦ hEdge.nonneg x y hx.1 hy.1)
    (fun x hx y hy ↦ hprof x y hx.1 hy.1) hsol hne hinit

/-- Corollary of Lemma  in `sup'` form:
`ρ 0 j₀ - max_{k ≠ j₀} ρ 0 k ≤ ρ t j₀ - max_{k ≠ j₀} ρ t k`. -/
theorem completeFirstOrder_sup_gap_ge_initial {V : Type*} [Fintype V] [DecidableEq V] {κ : ℝ}
    (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ} (hθ : IsMinIncreasingWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) {j₀ : V} (hne : (Finset.univ.erase j₀).Nonempty)
    (hinit : ∀ j ≠ j₀, ρ 0 j < ρ 0 j₀) {t : ℝ} (ht : 0 ≤ t) :
    ρ 0 j₀ - (Finset.univ.erase j₀).sup' hne (fun k ↦ ρ 0 k) ≤
      ρ t j₀ - (Finset.univ.erase j₀).sup' hne (fun k ↦ ρ t k) := by
  obtain ⟨k₀, hk₀, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ ρ t k)
  rw [hsup]
  exact completeFirstOrder_gap_ge_initial hκ hθ hsol hne hinit t ht k₀ (Finset.mem_erase.mp hk₀).1

/-- Lemma `\eqref{F-7}` (L476–489): let `S_M = {j | ρ 0 j = max_k ρ 0 k}`. Then `ρ t i = ρ t i'`
for all `i, i' ∈ S_M` and `t ≥ 0`, and if `S_Mᶜ` is nonempty, then for all `i ∈ S_M`, `t ≥ 0`, and
`j ∉ S_M`, `ρ 0 i - max_{k ∉ S_M} ρ 0 k ≤ ρ t i - ρ t j`. -/
theorem completeFirstOrder_maxSet_gap_ge_initial {V : Type*} [Fintype V] [DecidableEq V] {κ : ℝ}
    (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ} (hθ : IsMinIncreasingWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) :
    let hne_u : (Finset.univ : Finset V).Nonempty :=
      ⟨(hsol.prob 0 le_rfl).nonempty.some, Finset.mem_univ _⟩
    let M₀ : ℝ := Finset.univ.sup' hne_u (fun k ↦ ρ 0 k)
    let S_M : Finset V := Finset.univ.filter (fun j ↦ ρ 0 j = M₀)
    (∀ i ∈ S_M, ∀ i' ∈ S_M, ∀ t ≥ 0, ρ t i = ρ t i') ∧
      ∀ (hs_ne : (Finset.univ \ S_M).Nonempty) {i : V}, i ∈ S_M →
        ∀ t ≥ 0, ∀ j ∉ S_M,
          ρ 0 i - (Finset.univ \ S_M).sup' hs_ne (fun k ↦ ρ 0 k) ≤ ρ t i - ρ t j := by
  intro hne_u M₀ S_M
  have hθdef := hθ; rw [isMinIncreasingWeight_def] at hθdef
  rcases hθdef with ⟨hEdge, θtilde, hprof, _⟩
  have heq_SM : ∀ i ∈ S_M, ∀ i' ∈ S_M, ∀ t ≥ 0, ρ t i = ρ t i' := fun i hi i' hi' t ht ↦
    equal_of_equal_initial_completeFirstOrder hEdge hsol
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi').2.symm) ht
  refine ⟨heq_SM, fun hs_ne i hi t ht j hj ↦ ?_⟩
  have hinit : ∀ k ∈ Finset.univ \ S_M, ρ 0 k < ρ 0 i := fun k hk ↦ by
    rw [(Finset.mem_filter.mp hi).2]
    exact lt_of_le_of_ne (Finset.le_sup' (fun m ↦ ρ 0 m) (Finset.mem_univ k))
      fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact gap_ge_initial_of_deriv_nonneg_at_argMax hs_ne (f := ρ) (i₀ := i)
    (fun s hs k ↦ ⟨_, hsol.deriv s hs k⟩) hinit
    (fun s hs l hl hmax hlt ↦ by
      refine ⟨_, (hsol.deriv s hs i).sub (hsol.deriv s hs l), ?_⟩
      have hprob := hsol.prob s hs
      have hsplit : ∀ f : V → ℝ, ∑ k : V, f k = (∑ k ∈ S_M, f k) + ∑ k ∈ Finset.univ \ S_M, f k :=
        fun f ↦ by rw [← Finset.sum_sdiff (Finset.subset_univ S_M), add_comm]
      have h1 : (∑ k ∈ S_M, θ (ρ s i) (ρ s k) * (ρ s i - ρ s k)) -
          (∑ k ∈ S_M, θ (ρ s l) (ρ s k) * (ρ s l - ρ s k)) =
          ∑ k ∈ S_M, θ (ρ s l) (ρ s k) * (ρ s i - ρ s l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [heq_SM k hk i hi s hs]; ring
      have h2 : (∑ k ∈ Finset.univ \ S_M, θ (ρ s i) (ρ s k) * (ρ s i - ρ s k)) -
          (∑ k ∈ Finset.univ \ S_M, θ (ρ s l) (ρ s k) * (ρ s l - ρ s k)) =
          ∑ k ∈ Finset.univ \ S_M, θ (ρ s l) (ρ s k) * (ρ s i - ρ s l) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle := hmax k hk
        rw [hprof _ _ (hprob.nonneg i) (hprob.nonneg k), min_eq_right (hkle.trans hlt.le),
          hprof _ _ (hprob.nonneg l) (hprob.nonneg k), min_eq_right hkle]; ring
      rw [← mul_sub, hsplit, hsplit]
      have hrew : ((∑ k ∈ S_M, θ (ρ s i) (ρ s k) * (ρ s i - ρ s k)) +
            ∑ k ∈ Finset.univ \ S_M, θ (ρ s i) (ρ s k) * (ρ s i - ρ s k)) -
          ((∑ k ∈ S_M, θ (ρ s l) (ρ s k) * (ρ s l - ρ s k)) +
            ∑ k ∈ Finset.univ \ S_M, θ (ρ s l) (ρ s k) * (ρ s l - ρ s k)) =
          (∑ k ∈ S_M, θ (ρ s l) (ρ s k) * (ρ s i - ρ s l)) +
            ∑ k ∈ Finset.univ \ S_M, θ (ρ s l) (ρ s k) * (ρ s i - ρ s l) := by linarith
      rw [hrew]
      exact mul_nonneg hκ.le (add_nonneg
        (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hEdge.nonneg _ _ (hprob.nonneg l) (hprob.nonneg k)) (sub_nonneg.mpr hlt.le))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (hEdge.nonneg _ _ (hprob.nonneg l) (hprob.mem_Icc k).1) (sub_nonneg.mpr hlt.le))))
    t ht j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Theorem  (L494–503): let `S_M = {j | ρ 0 j = max_k ρ 0 k}` and `m = S_M.card`.
Under `κ > 0` and `IsMinIncreasingWeight θ`, `ρ_j(t) → 1 / m` for every `j ∈ S_M` and
`ρ_k(t) → 0` for every `k ∉ S_M`. -/
theorem tendsto_completeFirstOrder_maxSet {V : Type*} [Fintype V] {κ : ℝ}
    (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ} (hθ : IsMinIncreasingWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) :
    let hne_u : (Finset.univ : Finset V).Nonempty :=
      ⟨(hsol.prob 0 le_rfl).nonempty.some, Finset.mem_univ _⟩
    let M₀ : ℝ := Finset.univ.sup' hne_u (fun k ↦ ρ 0 k)
    let S_M : Finset V := Finset.univ.filter (fun j ↦ ρ 0 j = M₀)
    (∀ j ∈ S_M, Tendsto (fun t ↦ ρ t j) atTop (𝓝 ((1 : ℝ) / S_M.card))) ∧
      (∀ k ∉ S_M, Tendsto (fun t ↦ ρ t k) atTop (𝓝 0)) := by
  classical
  intro hne_u M₀ S_M
  obtain ⟨η₀, hη₀_mem, hlim⟩ := exists_tendsto_completeEquilibriumSet hκ hθ.toIsEdgeWeight hsol
  obtain ⟨heq_SM, hgap_SM⟩ := completeFirstOrder_maxSet_gap_ge_initial hκ hθ hsol
  obtain ⟨i₀, hi₀_mem, hi₀_sup⟩ := Finset.exists_mem_eq_sup' hne_u (fun k ↦ ρ 0 k)
  have hi₀_SM : i₀ ∈ S_M := Finset.mem_filter.mpr ⟨hi₀_mem, hi₀_sup.symm⟩
  have hη₀_SM : ∀ j ∈ S_M, η₀ j = η₀ i₀ := fun j hj ↦ tendsto_nhds_unique
    ((tendsto_pi_nhds.mp hlim) j) (((tendsto_pi_nhds.mp hlim) i₀).congr'
      ((eventually_ge_atTop 0).mono fun t ht ↦ (heq_SM j hj i₀ hi₀_SM t ht).symm))
  have hη₀_out : ∀ k ∉ S_M, η₀ k = 0 := fun k hk ↦ by
    have hs_ne : (Finset.univ \ S_M).Nonempty := ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
    obtain ⟨m₀, hm₀, hm₀_sup⟩ := Finset.exists_mem_eq_sup' hs_ne (fun m ↦ ρ 0 m)
    have hm₀_lt : ρ 0 m₀ < ρ 0 i₀ := by
      rw [← hi₀_sup]
      exact lt_of_le_of_ne (Finset.le_sup' (fun m ↦ ρ 0 m) (Finset.mem_univ m₀))
        fun h ↦ (Finset.mem_sdiff.mp hm₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hgap_lim : ρ 0 i₀ - (Finset.univ \ S_M).sup' hs_ne (fun m ↦ ρ 0 m) ≤ η₀ i₀ - η₀ k :=
      ge_of_tendsto (((tendsto_pi_nhds.mp hlim) i₀).sub ((tendsto_pi_nhds.mp hlim) k))
        ((eventually_ge_atTop 0).mono fun t ht ↦ hgap_SM hs_ne hi₀_SM t ht k hk)
    have hη_ne : η₀ i₀ ≠ η₀ k := by rw [hm₀_sup] at hgap_lim; linarith
    rw [← graphEquilibriumSet_top_eq_completeEquilibriumSet, graphEquilibriumSet_def] at hη₀_mem
    rcases hη₀_mem.2 i₀ k (fun h ↦ hk (h ▸ hi₀_SM)) with heq | hmin
    · exact absurd heq hη_ne
    · have hk_le : η₀ k < η₀ i₀ := by rw [hm₀_sup] at hgap_lim; linarith
      rwa [min_eq_right hk_le.le] at hmin
  have hη₀_val : η₀ i₀ = (1 : ℝ) / S_M.card := by
    rw [← graphEquilibriumSet_top_eq_completeEquilibriumSet, graphEquilibriumSet_def] at hη₀_mem
    have hsum1 := hη₀_mem.1.sum_eq_one
    have hsplit : ∑ x ∈ Finset.univ \ S_M, η₀ x + ∑ x ∈ S_M, η₀ x = ∑ x : V, η₀ x :=
      Finset.sum_sdiff (Finset.subset_univ S_M)
    have hzero_sum : ∑ j ∈ Finset.univ \ S_M, η₀ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hη₀_out j (Finset.mem_sdiff.mp hj).2
    have hSM_sum : ∑ j ∈ S_M, η₀ j = (S_M.card : ℝ) * η₀ i₀ := by
      calc ∑ j ∈ S_M, η₀ j = ∑ _j ∈ S_M, η₀ i₀ := Finset.sum_congr rfl fun j hj ↦ hη₀_SM j hj
        _ = (S_M.card : ℝ) * η₀ i₀ := by simp [nsmul_eq_mul]
    rw [← hsplit, hzero_sum, zero_add, hSM_sum] at hsum1
    have hcard_ne : (S_M.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀_SM⟩).ne'
    field_simp [hcard_ne]; linarith
  exact ⟨fun j hj ↦ by simpa [(hη₀_SM j hj).trans hη₀_val] using (tendsto_pi_nhds.mp hlim) j,
    fun k hk ↦ by simpa [hη₀_out k hk] using (tendsto_pi_nhds.mp hlim) k⟩

end GapPreservationAndTheorem31

section StabilityAndGenericity

private lemma sum_abs_sub_dirac {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp : IsProbDist p) (j₀ : V) :
    ∑ i : V, |p i - (Pi.single j₀ (1 : ℝ) : V → ℝ) i| = 2 * (1 - p j₀) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hj0 : |p j₀ - (Pi.single j₀ (1 : ℝ) : V → ℝ) j₀| = 1 - p j₀ := by
    simp only [Pi.single_eq_same]; rw [abs_of_nonpos (sub_nonpos.mpr (hp.le_one j₀))]; ring
  have hrest : ∑ i ∈ Finset.univ.erase j₀, |p i - (Pi.single j₀ (1 : ℝ) : V → ℝ) i| = 1 - p j₀ := by
    have h1 : ∑ i ∈ Finset.univ.erase j₀, |p i - (Pi.single j₀ (1 : ℝ) : V → ℝ) i| =
        ∑ i ∈ Finset.univ.erase j₀, p i := Finset.sum_congr rfl fun i hi ↦ by
      simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1, abs_of_nonneg (hp.nonneg i)]
    have hsum1 := hp.sum_eq_one
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hsum1
    linarith
  linarith

/-- Stability and asymptotic stability of `ℰ₁` (Remark, L531): if `ρ 0` has a unique maximum at
`j₀`, then `ρ t → Pi.single j₀ 1`, and `∑ i, |ρ t i - Pi.single j₀ 1 i| ≤ ∑ i, |ρ 0 i - ...|`
for all `t ≥ 0`. -/
theorem completeFirstOrder_stable_dirac {V : Type*} [Fintype V] [DecidableEq V] {κ : ℝ}
    (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ} (hθ : IsMinIncreasingWeight θ) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ θ ρ) {j₀ : V}
    (hinit : ∀ j ≠ j₀, ρ 0 j < ρ 0 j₀) :
    Tendsto ρ atTop (𝓝 (Pi.single j₀ (1 : ℝ))) ∧
      ∀ t ≥ 0, ∑ i : V, |ρ t i - (Pi.single j₀ (1 : ℝ) : V → ℝ) i| ≤
        ∑ i : V, |ρ 0 i - (Pi.single j₀ (1 : ℝ) : V → ℝ) i| := by
  have hmax_all : ∀ t ≥ 0, ∀ j ≠ j₀, ρ t j < ρ t j₀ := fun t ht j hj ↦
    lt_of_lt_initial_completeFirstOrder hθ.toIsEdgeWeight hsol (hinit j hj) ht
  have hmono : MonotoneOn (fun t ↦ ρ t j₀) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hsol.deriv t ht j₀).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hsol.deriv t (interior_subset ht) j₀).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg hκ.le (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (hθ.toIsEdgeWeight.nonneg _ _ ((hsol.prob t (interior_subset ht)).nonneg j₀)
          ((hsol.prob t (interior_subset ht)).nonneg k))
        (sub_nonneg.mpr ((eq_or_ne k j₀).elim (fun h ↦ h ▸ le_rfl)
          fun h ↦ (hmax_all t (interior_subset ht) k h).le))))
  have hlim : Tendsto ρ atTop (𝓝 (Pi.single j₀ (1 : ℝ))) := by
    have hT := tendsto_completeFirstOrder_maxSet hκ hθ hsol
    dsimp only at hT
    set hne_u : (Finset.univ : Finset V).Nonempty :=
      ⟨(hsol.prob 0 le_rfl).nonempty.some, Finset.mem_univ _⟩
    set M₀ : ℝ := Finset.univ.sup' hne_u (fun k ↦ ρ 0 k)
    set S_M : Finset V := Finset.univ.filter (fun j ↦ ρ 0 j = M₀)
    have hSM_eq : S_M = {j₀} := by
      ext j; simp only [S_M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj ↦ by_contra fun hne ↦ by
          linarith [hinit j hne, Finset.le_sup' (fun k ↦ ρ 0 k) (Finset.mem_univ j₀)],
        fun hj ↦ hj ▸ le_antisymm (Finset.le_sup' (fun k ↦ ρ 0 k) (Finset.mem_univ j₀)) ?_⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne_u (fun k ↦ ρ 0 k)
      change Finset.univ.sup' hne_u (fun k ↦ ρ 0 k) ≤ ρ 0 j₀
      rw [hk₀]; exact (eq_or_ne k₀ j₀).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hinit k₀ h).le
    rw [tendsto_pi_nhds]; intro j
    rcases eq_or_ne j j₀ with rfl | hne
    · simpa [hSM_eq] using hT.1 j (by simp [hSM_eq])
    · simpa [Pi.single_eq_of_ne hne] using hT.2 j (by simp [hSM_eq, hne])
  refine ⟨hlim, fun t ht ↦ ?_⟩
  rw [sum_abs_sub_dirac (hsol.prob t ht) j₀, sum_abs_sub_dirac (hsol.prob 0 le_rfl) j₀]
  linarith [hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht]

/-- Helper showing `∑ i, |ρ₀ i - Pi.single j₀ 1 i| < 1` implies `∀ j ≠ j₀, ρ₀ j < ρ₀ j₀`. -/
theorem unique_max_of_l1_dist_lt_one {V : Type*} [Fintype V] [DecidableEq V] {ρ₀ : V → ℝ}
    (hρ : IsProbDist ρ₀) {j₀ : V}
    (hdist : ∑ i : V, |ρ₀ i - (Pi.single j₀ (1 : ℝ) : V → ℝ) i| < 1) :
    ∀ j ≠ j₀, ρ₀ j < ρ₀ j₀ := by
  rw [sum_abs_sub_dirac hρ j₀] at hdist
  intro j hne
  have hsum1 := hρ.sum_eq_one
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase (Finset.univ.erase j₀) _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    at hsum1
  have hnn : 0 ≤ ∑ i ∈ (Finset.univ.erase j₀).erase j, ρ₀ i :=
    Finset.sum_nonneg fun i _ ↦ hρ.nonneg i
  linarith

/-- Instability of `ℰ_m` for `2 ≤ m` (Remark, L534): for every `η ∈ equilibriumSetCard m`
(`2 ≤ m`) and `0 < ε < 1 / m`, shifting `ε` mass between two support indices stays within
`l¹`-distance `2 * ε` of `η`, yet converges to `Pi.single i₀ 1` at `l¹`-distance `≥ 1` from `η`. -/
theorem completeFirstOrder_unstable_equilibriumSetCard {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {η : V → ℝ} (hη : η ∈ equilibriumSetCard (V := V) m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / m) :
    ∃ ρ₀ : V → ℝ, IsProbDist ρ₀ ∧ (∑ i : V, |ρ₀ i - η i| = 2 * ε) ∧
      ∃ i₀ : V, (∀ k ≠ i₀, ρ₀ k < ρ₀ i₀) ∧
        (1 : ℝ) ≤ ∑ i : V, |(Pi.single i₀ (1 : ℝ) : V → ℝ) i - η i| ∧
        ∀ {κ : ℝ}, 0 < κ → ∀ {θ : ℝ → ℝ → ℝ}, IsMinIncreasingWeight θ →
          ∀ {ρ : ℝ → V → ℝ}, SolvesCompleteFirstOrder κ θ ρ → ρ 0 = ρ₀ →
            Tendsto ρ atTop (𝓝 (Pi.single i₀ (1 : ℝ))) := by
  classical
  rw [equilibriumSetCard_def] at hη
  rcases hη with ⟨hη_prob, s, _, hη_val⟩
  obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  let ρ₀ : V → ℝ := fun k ↦ if k = i₀ then η i₀ + ε else if k = j₀ then η j₀ - ε else η k
  have hηi₀ : η i₀ = (1 : ℝ) / m := by rw [hη_val i₀]; split_ifs; rfl
  have hηj₀ : η j₀ = (1 : ℝ) / m := by rw [hη_val j₀]; split_ifs; rfl
  have hij' : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hρ₀_prob : IsProbDist ρ₀ := by
    rw [isProbDist_iff]
    refine ⟨fun k ↦ by dsimp [ρ₀]; split_ifs <;> [linarith [hη_prob.nonneg i₀];
      (rw [hηj₀]; linarith); exact hη_prob.nonneg k], ?_⟩
    rw [← Finset.add_sum_erase Finset.univ ρ₀ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) ρ₀ hij']
    have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j₀, ρ₀ k =
        ∑ k ∈ (Finset.univ.erase i₀).erase j₀, η k := Finset.sum_congr rfl fun k hk ↦ by
      simp [ρ₀, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    have hη_split := hη_prob.sum_eq_one
    rw [← Finset.add_sum_erase Finset.univ η (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) η hij'] at hη_split
    simp only [ρ₀, ↓reduceIte, hij.symm] at hrest ⊢; linarith
  have hl1_pert : ∑ i : V, |ρ₀ i - η i| = 2 * ε := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hij']
    have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j₀, |ρ₀ k - η k| = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [ρ₀, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    simp only [ρ₀, ↓reduceIte, hij.symm, add_sub_cancel_left, sub_sub_cancel_left,
      abs_neg, abs_of_pos hε0, hrest]; ring
  have hmax_i₀ : ∀ k ≠ i₀, ρ₀ k < ρ₀ i₀ := fun k hki ↦ by
    have hηk : η k ≤ (1 : ℝ) / m := by
      rw [hη_val k]; split_ifs <;> [exact le_rfl; positivity]
    simp only [ρ₀, ↓reduceIte, hki]; split_ifs <;> [rw [hηi₀, hηj₀]; rw [hηi₀]] <;> linarith
  have hdirac_dist : (1 : ℝ) ≤ ∑ i : V, |(Pi.single i₀ (1 : ℝ) : V → ℝ) i - η i| := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hij']
    have hrest_nn : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase j₀,
        |(Pi.single i₀ (1 : ℝ) : V → ℝ) i - η i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hm1 : (1 : ℝ) / m ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (by omega : 1 ≤ m))
    have hi_d : |(Pi.single i₀ (1 : ℝ) : V → ℝ) i₀ - η i₀| = 1 - (1 : ℝ) / m := by
      simp only [Pi.single_eq_same, hηi₀]; exact abs_of_nonneg (sub_nonneg.mpr hm1)
    have hj_d : |(Pi.single i₀ (1 : ℝ) : V → ℝ) j₀ - η j₀| = (1 : ℝ) / m := by
      simp [Pi.single_eq_of_ne hij.symm, hηj₀]
    linarith
  refine ⟨ρ₀, hρ₀_prob, hl1_pert, i₀, hmax_i₀, hdirac_dist, ?_⟩
  intro κ hκ θ hθ' ρ hsol hinit
  exact (completeFirstOrder_stable_dirac hκ hθ' hsol
    (fun j hj ↦ by rw [hinit]; exact hmax_i₀ j hj)).1

/-- Coordinate parameterization of the `(n - 1)`-dimensional hyperplane `{ρ | ∑ i, ρ i = 1}`
on `Fin (n + 2)` from `Fin (n + 1) → ℝ`. -/
noncomputable def simplexHyperplaneParam (n : ℕ) (x : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc x (1 - ∑ k : Fin (n + 1), x k)

lemma simplexHyperplaneParam_def (n : ℕ) (x : Fin (n + 1) → ℝ) :
    simplexHyperplaneParam n x = Fin.snoc x (1 - ∑ k : Fin (n + 1), x k) := by
  unfold simplexHyperplaneParam; rfl

lemma simplexHyperplaneParam_sum_eq_one (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 2), simplexHyperplaneParam n x i = 1 := by
  rw [simplexHyperplaneParam_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

/-- Measure-zero characterization of tie loci (Remark, L525) in both the ambient space `V → ℝ`
and the intrinsic simplex hyperplane `Fin (n + 1) → ℝ` parameterizing `{ρ | ∑ i, ρ i = 1}`. -/
theorem volume_completeFirstOrder_tieSet_eq_zero {V : Type*} [Fintype V] (n : ℕ) :
    volume {ρ : V → ℝ | ∃ i j : V, i ≠ j ∧ ρ i = ρ j} = 0 ∧
      volume {x : Fin (n + 1) → ℝ |
        ∃ i j : Fin (n + 2), i ≠ j ∧
          simplexHyperplaneParam n x i = simplexHyperplaneParam n x j} = 0 := by
  classical
  have h1 : volume {ρ : V → ℝ | ∃ i j : V, i ≠ j ∧ ρ i = ρ j} = 0 := by
    have heq : {ρ : V → ℝ | ∃ i j : V, i ≠ j ∧ ρ i = ρ j} =
        ⋃ i : V, ⋃ j ∈ ({j : V | i ≠ j} : Set V), {ρ : V → ℝ | ρ i = ρ j} := by ext ρ; simp
    rw [heq, MeasureTheory.measure_iUnion_null_iff]
    intro i; rw [MeasureTheory.measure_biUnion_null_iff (Set.to_countable _)]
    intro j hij
    let S : Submodule ℝ (V → ℝ) :=
      { carrier := {ρ : V → ℝ | ρ i = ρ j}
        add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; linarith
        zero_mem' := rfl
        smul_mem' := fun c _ ha ↦ by
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha] }
    have hproper : S ≠ ⊤ := fun htop ↦ by
      have hmem : (Pi.single i (1 : ℝ) : V → ℝ) ∈ S := htop ▸ Submodule.mem_top
      change (Pi.single i (1 : ℝ) : V → ℝ) i = (Pi.single i (1 : ℝ) : V → ℝ) j at hmem
      simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at hmem
    exact Measure.addHaar_submodule volume S hproper
  have h2 : volume {x : Fin (n + 1) → ℝ |
      ∃ i j : Fin (n + 2), i ≠ j ∧
        simplexHyperplaneParam n x i = simplexHyperplaneParam n x j} = 0 := by
    have heq : {x : Fin (n + 1) → ℝ |
        ∃ i j : Fin (n + 2), i ≠ j ∧
          simplexHyperplaneParam n x i = simplexHyperplaneParam n x j} =
        ⋃ i : Fin (n + 2), ⋃ j ∈ ({j : Fin (n + 2) | i ≠ j} : Set (Fin (n + 2))),
          {x : Fin (n + 1) → ℝ |
            simplexHyperplaneParam n x i = simplexHyperplaneParam n x j} := by ext x; simp
    rw [heq, MeasureTheory.measure_iUnion_null_iff]
    intro i; rw [MeasureTheory.measure_biUnion_null_iff (Set.to_countable _)]
    intro j hij
    let lin : Fin (n + 2) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := Fin.lastCases
      { toFun := fun x ↦ -∑ k : Fin (n + 1), x k
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring
        map_smul' := fun c x ↦ by simp [← Finset.mul_sum] } (fun k ↦ LinearMap.proj k)
    let c : Fin (n + 2) → ℝ := Fin.lastCases 1 (fun _ ↦ 0)
    have hval : ∀ m : Fin (n + 2), ∀ x : Fin (n + 1) → ℝ,
        simplexHyperplaneParam n x m = lin m x + c m := fun m x ↦ by
      refine Fin.lastCases ?_ (fun k ↦ ?_) m <;>
        simp [simplexHyperplaneParam_def, lin, c]; ring
    let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := lin i - lin j
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, f v₀ ≠ 0 := by
      rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hi_ne
      · let j' : Fin (n + 1) := ⟨j.1, Fin.lt_last_iff_ne_last.mpr hij.symm⟩
        refine ⟨Pi.single j' 1, ?_⟩
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        simp [f, lin, hj_eq]; norm_num
      · let i' : Fin (n + 1) := ⟨i.1, Fin.lt_last_iff_ne_last.mpr hi_ne⟩
        refine ⟨Pi.single i' 1, ?_⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rcases eq_or_ne j (Fin.last (n + 1)) with rfl | hj_ne
        · simp [f, lin, hi_eq]
        · let j' : Fin (n + 1) := ⟨j.1, Fin.lt_last_iff_ne_last.mpr hj_ne⟩
          have hij'' : i' ≠ j' := fun h ↦ hij (by
            rw [hi_eq, show j = j'.castSucc from Fin.ext rfl, h])
          simp [f, lin, hi_eq, show j = j'.castSucc from Fin.ext rfl, hij''.symm]
    let S : Submodule ℝ (Fin (n + 1) → ℝ) := LinearMap.ker f
    have hproper : S ≠ ⊤ := fun htop ↦ hv₀ (by
      have hm : v₀ ∈ S := by rw [htop]; exact Submodule.mem_top
      exact LinearMap.mem_ker.mp hm)
    have hsub_eq : {x : Fin (n + 1) → ℝ |
        simplexHyperplaneParam n x i = simplexHyperplaneParam n x j} =
        ((fun x ↦ x + ((c i - c j) / f v₀) • v₀) ⁻¹' (S : Set (Fin (n + 1) → ℝ))) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker,
        map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀, hval]
      simp only [f, LinearMap.sub_apply]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hsub_eq, MeasureTheory.measure_preimage_add_right]
    exact Measure.addHaar_submodule volume S hproper
  exact ⟨h1, h2⟩

end StabilityAndGenericity

end Papers.arxiv_2203_00142
