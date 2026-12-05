module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14739.CurlFreeCounterexample
public import Papers.arxiv_2203_14739.Uniqueness
public import Papers.arxiv_2203_14739.WeakLimit

import PaperLib.Analysis.Sobolev.WkpReflexive
import PaperLib.Probability.VariationalSPDE.ProgressiveMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Global Regular Well-Posedness for the Multi-Dimensional Kuramoto–Sivashinsky Equation

This module completes the formalization of Theorem 3.1 of N. A. Larkin,
*Global Regular Solutions for the multi-dimensional Kuramoto-Sivashinsky equation posed on smooth
domains* (`arXiv:2203.14739v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Passage to global regular solutions (`exists_regularKSSolution_of_galerkinApproxSequence`)**:
   recovers the pointwise `W^{2,2}(Ω) ∩ H¹₀(Ω)` family `u_h2 : ℝ → Fin n → Wkp volume Ω 2 2`
   on `[0, ∞)` by weak compactness in `W^{2,2}(Ω)` anchored to the `L²(Ω)` Bochner primitive
   `value 2 (u₀ j) + ∫₀^t u_t s j ds`, deduces `u_h2 0 = u₀` and `MemLp` in
   $L^\infty((0, \infty); W^{2,2}(\Omega))$ for `IsRegularKSSolution`, and passes Estimate I
   (`(3.11)`–`(3.12)` / `(3.16)`–`(3.17)` with `C = 2 / θ`) via finite Hilbert-sum weak lower
   semicontinuity for all `t ≥ 0`.
2. **Global regular well-posedness (`kuramotoSivashinsky_global_regular_wellPosedness`)**:
   for `2 ≤ n ≤ 7`, any nonempty smooth bounded domain `Ω ⊆ ∏ i, (l₀ i, l₁ i)` with `θ = 1 - 1 / a
   > 0`, canonical Navier constant `C_s = navierSupConst hn hn7 hΩ`, and
   `u₀ ∈ (W^{2,2}(Ω) ∩ H¹₀(Ω))ⁿ` satisfying `θ - (2 C_s² 7³ / (a θ)) ∑_j ‖Δ_w (u₀ j)‖² > 0`,
   produces a unique global regular solution `(u, u_t)` with `W^{2,2}(Ω)` time traces `u_h2`,
   exponential decay `(3.11)`, and the energy–dissipation bound `(3.12)`.
3. **Intended-domain joint non-vacuity (`exists_smallBall_global_regular_solution`)**:
   instantiates all hypotheses of `kuramotoSivashinsky_global_regular_wellPosedness` on `Ω = B(0,
   1/2) ⊂ (-1/2, 1/2)ⁿ` for every `2 ≤ n ≤ 7` with nonzero curl-free initial data `u₀` and verifies
   that the resulting unique global regular solution is nontrivial (`¬ u =ᵐ 0`).
4. **Failure of `(3.2)` propagation (`curlFree_initialData_breaks_curlFree_counterexample`)**:
   exhibits smooth compactly supported gradient initial data `u₀ = ∇φ₀` satisfying all hypotheses
   of Theorem 3.1 (including `(3.3)`, `(3.2)` at `t = 0`, and `(3.10)`) whose unique global
   regular solution violates `(3.2)` almost everywhere on a positive-measure interval `(t₀, t₀ + 1)`
   (`t₀ > 0`).

## Main declarations

* `Papers.arxiv_2203_14739.exists_regularKSSolution_of_galerkinApproxSequence`
* `Papers.arxiv_2203_14739.kuramotoSivashinsky_global_regular_wellPosedness`
* `Papers.arxiv_2203_14739.exists_smallBall_global_regular_solution`
* `Papers.arxiv_2203_14739.curlFree_initialData_breaks_curlFree_counterexample`

## Source correspondence

* Source file: `main.tex` (Section 3, Theorem 3.1
   and Lemma 3.3, `arXiv:2203.14739v1`; see `README.md`,
  `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real Topology ZeroAtInfty

section FixedTimeRecovery

private lemma isFiniteMeasure_Ioo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma two_eq_ofReal_two : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num

private lemma w1p0_submodule_orthogonal_orthogonal_eq {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    ((TauCeti.w1p0Submodule volume Ω 2 : ClosedSubmodule ℝ (TauCeti.W1p volume Ω 2))ᗮ)ᗮ =
      TauCeti.w1p0Submodule volume Ω 2 :=
  ClosedSubmodule.orthogonal_orthogonal_eq _

private lemma weak_bochner_value_l2_tendsto_at_time {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {l₀ l₁ : Fin n → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hut_mem : ∀ j : Fin n, MemLp (fun s ↦ u_t s j) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hut_wk_M : ∀ (M : ℕ) (j : Fin n) (ψ : ℝ → StrongDual ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.ut_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u_t s j))))
    {t : ℝ} (ht : 0 ≤ t) (j : Fin n)
    (y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun m ↦ ⟪TauCeti.Wkp.value 4 (G.u_gal (φ m) t j), y⟫_ℝ) atTop
      (𝓝 ⟪TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j, y⟫_ℝ) := by
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  have h0_tend : Tendsto (fun m ↦ TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j)) atTop
      (𝓝 (TauCeti.Wkp.value 2 (u₀ j))) := by
    have ht0 := (((TauCeti.Wkp.valueL 2).continuous.tendsto (u₀ j)).comp
      (G.tendsto_initial_h2 j)).comp hφ_mono.tendsto_atTop
    rw [TauCeti.Wkp.valueL_apply] at ht0
    exact ht0.congr fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_lowerOrderIter]
  have h0_inn : Tendsto (fun m ↦ ⟪TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j), y⟫_ℝ) atTop
      (𝓝 ⟪TauCeti.Wkp.value 2 (u₀ j), y⟫_ℝ) := by
    have ht := ((innerSL ℝ y).continuous.tendsto (TauCeti.Wkp.value 2 (u₀ j))).comp h0_tend
    refine (ht.congr (fun m ↦ ?_)).trans_eq ?_
    · change (innerSL ℝ y) (TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j)) =
        ⟪TauCeti.Wkp.value 4 (G.u_gal (φ m) 0 j), y⟫_ℝ
      rw [innerSL_apply_apply, real_inner_comm]
    · congr 1
      rw [innerSL_apply_apply, real_inner_comm]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [intervalIntegral.integral_same, add_zero] using h0_inn
  · let M : ℕ := ⌊t⌋₊
    let T_M : ℝ := (M : ℝ) + 1
    let μ_M : Measure ℝ := volume.restrict (Ioo 0 T_M)
    have _ : IsFiniteMeasure μ_M := isFiniteMeasure_Ioo 0 T_M
    have ht_lt : t < T_M := Nat.lt_floor_add_one t
    have hsub_t : Ioo (0 : ℝ) t ⊆ Ioo 0 T_M := Ioo_subset_Ioo_right ht_lt.le
    let ψ : ℝ → StrongDual ℝ H := (Ioo 0 t).indicator (fun _ ↦ innerSL ℝ y)
    have hψ_mem : MemLp ψ (ENNReal.ofReal 2) μ_M := by
      have htop : MemLp ψ ⊤ μ_M := by
        refine memLp_top_of_bound ((stronglyMeasurable_const.indicator
          measurableSet_Ioo).aestronglyMeasurable) ‖innerSL ℝ y‖
          (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo (0 : ℝ) t <;> simp [ψ, hs]
      exact (htop.mono_exponent le_top).mono_exponent two_eq_ofReal_two.symm.le
    have hrew : ∀ w : ℝ → H,
        ∫ s in Ioo 0 T_M, ψ s (w s) = ∫ s in (0 : ℝ)..t, ⟪w s, y⟫_ℝ := fun w ↦ by
      rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · simp [ψ, hs, hsub_t hs, real_inner_comm]
      · simp [ψ, hs]
    have hut_gal_iv : ∀ m, IntervalIntegrable (fun s ↦ G.ut_gal (φ m) s j) volume 0 t :=
      fun m ↦ ((continuous_apply j).comp (G.ut_cont (φ m))).intervalIntegrable 0 t
    have hut_lim_iv : IntervalIntegrable (fun s ↦ u_t s j) volume 0 t := by
      have hmem_t : MemLp (fun s ↦ u_t s j) 2 (volume.restrict (Ioo 0 t)) :=
        (hut_mem j).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
      have _ : IsFiniteMeasure (volume.restrict (Ioo 0 t)) := isFiniteMeasure_Ioo 0 t
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr
        (hmem_t.integrable one_le_two)
    have hcomm : ∀ w : ℝ → H, IntervalIntegrable w volume 0 t →
        ∫ s in (0 : ℝ)..t, ⟪w s, y⟫_ℝ = ⟪∫ s in (0 : ℝ)..t, w s, y⟫_ℝ := fun w hw ↦ by
      have hid : (fun s ↦ ⟪w s, y⟫_ℝ) = fun s ↦ (innerSL ℝ y) (w s) :=
        funext fun s ↦ real_inner_comm _ _
      rw [hid, (innerSL ℝ y).intervalIntegral_comp_comm hw, innerSL_apply_apply, real_inner_comm]
    have hwk_t : Tendsto (fun m ↦ ⟪∫ s in (0 : ℝ)..t, G.ut_gal (φ m) s j, y⟫_ℝ) atTop
        (𝓝 ⟪∫ s in (0 : ℝ)..t, u_t s j, y⟫_ℝ) := by
      have hwk := hut_wk_M M j ψ hψ_mem
      change Tendsto (fun m ↦ ∫ s in Ioo 0 T_M, ψ s (G.ut_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 T_M, ψ s (u_t s j))) at hwk
      simp_rw [hrew] at hwk
      exact (hwk.congr fun m ↦ hcomm _ (hut_gal_iv m)).trans_eq
        (congrArg 𝓝 (hcomm _ hut_lim_iv))
    refine ((h0_inn.add hwk_t).congr fun m ↦ ?_).trans_eq
      (congrArg 𝓝 (inner_add_left _ _ _).symm)
    rw [G.bochner_ftc (φ m) j ht_pos.le, inner_add_left]

private lemma exists_fixed_time_h2_data {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7} {l₀ l₁ : Fin n → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hut_mem : ∀ j : Fin n, MemLp (fun s ↦ u_t s j) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hut_wk_M : ∀ (M : ℕ) (j : Fin n) (ψ : ℝ → StrongDual ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.ut_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u_t s j))))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (w : Fin n → TauCeti.Wkp volume Ω 2 2) (σ : ℕ → ℕ),
      StrictMono σ ∧
      (∀ j : Fin n, ‖w j‖ ≤ G.M_h2) ∧
      (∀ j : Fin n, TauCeti.Wkp.lowerOrder 1 (w j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      (∀ j : Fin n, TauCeti.Wkp.value 2 (w j) =
        TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j) ∧
      (∀ j : Fin n, Tendsto (fun m ↦ toWeakSpace ℝ (TauCeti.Wkp volume Ω 2 2)
        (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (G.u_gal (φ (σ m)) t j)))
        atTop (𝓝 (toWeakSpace ℝ (TauCeti.Wkp volume Ω 2 2) (w j)))) ∧
      (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w j)‖ ^ 2 ≤
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
          Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
            (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2))) := by
  let W2 : Type := TauCeti.Wkp volume Ω 2 2
  let seq2 : ℕ → Fin n → W2 :=
    fun m j ↦ TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (G.u_gal (φ m) t j)
  have hstep : ∀ (j : Fin n) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ x : W2,
        Tendsto (fun m ↦ toWeakSpace ℝ W2 (seq2 (τ (σ m)) j)) atTop
          (𝓝 (toWeakSpace ℝ W2 x)) := fun j τ _ ↦ by
    have hbdd : IsBounded (range fun m ↦ seq2 (τ m) j) :=
      isBounded_iff_forall_norm_le.mpr ⟨G.M_h2, by
        rintro _ ⟨m, rfl⟩
        exact G.norm_h2_le (φ (τ m)) ht j⟩
    obtain ⟨x, σ, hσ, hlim⟩ := TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top 2 hbdd
    exact ⟨σ, hσ, x, hlim⟩
  obtain ⟨σ, hσ_mono, hσ_lim⟩ := exists_subseq_forall_fin
    (P := fun j ψ ↦ ∃ x : W2,
      Tendsto (fun m ↦ toWeakSpace ℝ W2 (seq2 (ψ m) j)) atTop (𝓝 (toWeakSpace ℝ W2 x)))
    (fun j ψ σ' hσ' ⟨x, hx⟩ ↦ ⟨x, hx.comp hσ'.tendsto_atTop⟩)
    (fun j ψ hψ ↦ hstep j ψ hψ)
    strictMono_id
  choose w hw_lim using hσ_lim
  refine ⟨w, σ, hσ_mono, ?_, ?_, ?_, hw_lim, ?_⟩
  · intro j
    exact ProbabilityTheory.norm_le_of_tendsto_weak
      (fun m ↦ G.norm_h2_le (φ (σ m)) ht j) (hw_lim j)
  · intro j
    let hwj1 : TauCeti.W1p volume Ω 2 := TauCeti.Wkp.lowerOrder 1 (w j)
    change hwj1 ∈ TauCeti.w1p0Submodule volume Ω 2
    rw [← w1p0_submodule_orthogonal_orthogonal_eq Ω]
    change hwj1 ∈ ((TauCeti.w1p0Submodule volume Ω 2 : Submodule ℝ (TauCeti.W1p volume Ω 2))ᗮ)ᗮ
    rw [Submodule.mem_orthogonal']
    intro v hv
    let ℓ : StrongDual ℝ W2 := (innerSL ℝ v).comp (TauCeti.Wkp.firstOrderL 1)
    have htend := (ProbabilityTheory.tendsto_toWeakSpace_iff_forall_dual.mp (hw_lim j)) ℓ
    have hzero : ∀ m : ℕ, ℓ (seq2 (σ m) j) = 0 := fun m ↦ by
      dsimp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, seq2]
      rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
      have hmem1 : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4)
          (G.u_gal (φ (σ m)) t j)) ∈ TauCeti.w1p0Submodule volume Ω 2 := by
        have heq : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4)
            (G.u_gal (φ (σ m)) t j)) = TauCeti.Wkp.firstOrder 3 (G.u_gal (φ (σ m)) t j) := by
          apply TauCeti.W1p.ext_value
          rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrderIter,
            TauCeti.Wkp.value_firstOrder]
        rw [heq]
        exact G.dirichlet_u (φ (σ m)) t j
      exact (Submodule.mem_orthogonal' _ v).mp hv _ hmem1
    have hℓw : ℓ (w j) = 0 :=
      tendsto_nhds_unique htend (tendsto_const_nhds.congr fun m ↦ (hzero m).symm)
    dsimp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hℓw
    rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one] at hℓw
    change ⟪hwj1, v⟫_ℝ = 0
    rw [real_inner_comm]
    exact hℓw
  · intro j
    refine ext_inner_right ℝ fun y ↦ ?_
    have ht1 := (ProbabilityTheory.tendsto_toWeakSpace_iff_forall_dual.mp (hw_lim j))
      ((innerSL ℝ y).comp (TauCeti.Wkp.valueL 2))
    have ht1' : Tendsto (fun m ↦ ⟪TauCeti.Wkp.value 4 (G.u_gal (φ (σ m)) t j), y⟫_ℝ) atTop
        (𝓝 ⟪TauCeti.Wkp.value 2 (w j), y⟫_ℝ) := by
      refine (ht1.congr (fun m ↦ ?_)).trans_eq ?_
      · dsimp only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, seq2]
        rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_lowerOrderIter, real_inner_comm]
      · congr 1
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.Wkp.valueL_apply,
          real_inner_comm]
    have ht2 := (weak_bochner_value_l2_tendsto_at_time G hφ_mono hut_mem hut_wk_M ht j y).comp
      hσ_mono.tendsto_atTop
    exact tendsto_nhds_unique ht1' ht2
  · refine hilbert_sum_le_of_weak_tendsto
      (u := fun m j ↦ TauCeti.Wkp.weakLaplacianL (seq2 (σ m) j))
      (x := fun j ↦ TauCeti.Wkp.weakLaplacianL (w j))
      (fun j y ↦ ?_) (fun m ↦ ?_)
    · have ht1 := (ProbabilityTheory.tendsto_toWeakSpace_iff_forall_dual.mp (hw_lim j))
        ((innerSL ℝ y).comp TauCeti.Wkp.weakLaplacianL)
      refine (ht1.congr (fun m ↦ ?_)).trans_eq ?_
      · dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact real_inner_comm _ _
      · congr 1
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    · have hval : ∀ j : Fin n, TauCeti.Wkp.weakLaplacianL (seq2 (σ m) j) =
          TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (G.u_gal (φ (σ m)) t j)) :=
        fun j ↦ (PDE.value_weakLaplacianWkpL 2 (G.u_gal (φ (σ m)) t j)).symm
      simp_rw [hval]
      exact G.decay_estimate (φ (σ m)) ht

end FixedTimeRecovery

section EnergyEstimatePassage

private lemma continuousLinearMap_lp_setIntegral_tendsto {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T₁ : ℝ} {S : Set ℝ}
    (hS_sub : S ⊆ Ioo 0 T₁) (hS_meas : MeasurableSet S) (L : E →L[ℝ] F) (y : ℝ → F)
    (hy_mem : MemLp y 2 (volume.restrict S))
    {u_seq : ℕ → ℝ → E} {u_lim : ℝ → E}
    (hwk : ∀ ψ : ℝ → StrongDual ℝ E,
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T₁)) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 T₁, ψ s (u_seq m s)) atTop
        (𝓝 (∫ s in Ioo 0 T₁, ψ s (u_lim s)))) :
    Tendsto (fun m ↦ ∫ s in S, ⟪L (u_seq m s), y s⟫_ℝ) atTop
      (𝓝 (∫ s in S, ⟪L (u_lim s), y s⟫_ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T₁)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_Ioo 0 T₁
  let Φ : F →L[ℝ] StrongDual ℝ E := (ContinuousLinearMap.compL ℝ E F ℝ).flip L ∘L innerSL ℝ
  let ψ : ℝ → StrongDual ℝ E := S.indicator (fun s ↦ Φ (y s))
  have hΦ_norm : ∀ v : F, ‖Φ v‖ ≤ ‖L‖ * ‖v‖ := fun v ↦ by
    dsimp only [Φ, ContinuousLinearMap.comp_apply, LinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    exact (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ v) L).trans_eq (by
      rw [innerSL_apply_norm, mul_comm])
  have hψ_mem : MemLp ψ (ENNReal.ofReal 2) μ := by
    have hsm_S : AEStronglyMeasurable (fun s ↦ Φ (y s)) (volume.restrict S) :=
      Φ.continuous.comp_aestronglyMeasurable hy_mem.aestronglyMeasurable
    have hmem_S : MemLp (fun s ↦ Φ (y s)) 2 (volume.restrict S) :=
      (hy_mem.norm.const_mul ‖L‖).mono' hsm_S (Eventually.of_forall fun s ↦ hΦ_norm (y s))
    have hsm_μ : AEStronglyMeasurable ψ μ :=
      ((aestronglyMeasurable_indicator_iff hS_meas).mpr
        hmem_S.aestronglyMeasurable).mono_measure Measure.restrict_le_self
    have heLp : eLpNorm ψ 2 μ ≤ eLpNorm (fun s ↦ Φ (y s)) 2 (volume.restrict S) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) hS_meas.nullMeasurableSet]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have h2 : MemLp ψ 2 μ := (memLp_iff.mpr (heLp.trans_lt hmem_S.eLpNorm_lt_top)).congr_norm hsm_μ
      (Eventually.of_forall fun _ ↦ rfl)
    exact h2.mono_exponent two_eq_ofReal_two.symm.le
  have hrew : ∀ w : ℝ → E, ∫ s in Ioo 0 T₁, ψ s (w s) = ∫ s in S, ⟪L (w s), y s⟫_ℝ := fun w ↦ by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator hS_meas]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ S
    · simp only [ψ, Φ, indicator_of_mem hs, indicator_of_mem (hS_sub hs)]
      change (((ContinuousLinearMap.compL ℝ E F ℝ).flip L ∘L innerSL ℝ) (y s)) (w s) =
        ⟪L (w s), y s⟫_ℝ
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_comm]
    · simp [ψ, hs]
  simpa only [hrew] using hwk ψ hψ_mem

private lemma energy_estimate_passage_at_time {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀)
    {φ : ℕ → ℕ}
    {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    (hu_mem : ∀ j : Fin n, MemLp (fun t ↦ u t j) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hu_wk_M : ∀ (M : ℕ) (j : Fin n) (ψ : ℝ → StrongDual ℝ (TauCeti.Wkp volume Ω 2 4)),
      MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Ioo 0 ((M : ℝ) + 1))) →
      Tendsto (fun m ↦ ∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (G.u_gal (φ m) s j)) atTop
        (𝓝 (∫ s in Ioo 0 ((M : ℝ) + 1), ψ s (u s j))))
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    {t : ℝ} (ht : 0 ≤ t)
    {w : Fin n → TauCeti.Wkp volume Ω 2 2} {σ : ℕ → ℕ} (hσ_mono : StrictMono σ)
    (hw_lim : ∀ j : Fin n, Tendsto (fun m ↦ toWeakSpace ℝ (TauCeti.Wkp volume Ω 2 2)
      (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (G.u_gal (φ (σ m)) t j)))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.Wkp volume Ω 2 2) (w j))))
    (hw_decay0 : ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w j)‖ ^ 2 ≤
      ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) :
    (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w j)‖ ^ 2) +
      (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2) ≤
      (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
        ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let W4 : Type := TauCeti.Wkp volume Ω 2 4
  let H : Type := ↥(Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  let a : ℝ := PDE.boxSteklovConst l₀ l₁
  let θ : ℝ := 1 - 1 / a
  let E₀ : ℝ := ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2
  have hE₀_nn : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_pos : 0 < a := PDE.boxSteklovConst_pos hl
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith [div_pos zero_lt_one ha_pos]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [intervalIntegral.integral_same, add_zero]
    have hle : E₀ ≤ (2 / θ) * E₀ :=
      (one_mul E₀).symm.trans_le
        (mul_le_mul_of_nonneg_right ((one_le_div hθ).mpr (by linarith [hθ_lt1])) hE₀_nn)
    exact hw_decay0.trans hle
  · let M : ℕ := ⌊t⌋₊
    let T_M : ℝ := (M : ℝ) + 1
    let I_t : Set ℝ := Ioo 0 t
    let μ_t : Measure ℝ := volume.restrict I_t
    have _ : IsFiniteMeasure μ_t := isFiniteMeasure_Ioo 0 t
    have hsub_t : I_t ⊆ Ioo 0 T_M := Ioo_subset_Ioo_right (Nat.lt_floor_add_one t).le
    let B_op : W4 →L[ℝ] H := TauCeti.Wkp.weakLaplacianL.comp (PDE.weakLaplacianWkpL 2)
    let f_gal : ℕ → Fin n → Lp H 2 μ_t := fun m j ↦
      ((B_op.comp_memLp' (((Continuous.comp (continuous_apply j)
        (G.u_cont (φ (σ m)))).continuousOn).memLp_restrict_of_subset_isCompact
          (isCompact_Icc (a := 0) (b := t)) measurableSet_Ioo Ioo_subset_Icc_self 2))).toLp
        (fun s ↦ B_op (G.u_gal (φ (σ m)) s j))
    let f_lim : Fin n → Lp H 2 μ_t := fun j ↦
      ((B_op.comp_memLp' ((hu_mem j).mono_measure
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)))).toLp (fun s ↦ B_op (u s j))
    let g_gal : ℕ → Fin n → H := fun m j ↦
      TauCeti.Wkp.weakLaplacianL
        (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (G.u_gal (φ (σ m)) t j))
    let g_lim : Fin n → H := fun j ↦ TauCeti.Wkp.weakLaplacianL (w j)
    have hlim_g : ∀ j : Fin n, ∀ y : H,
        Tendsto (fun m ↦ ⟪g_gal m j, y⟫_ℝ) atTop (𝓝 ⟪g_lim j, y⟫_ℝ) := fun j y ↦ by
      have ht1 := (ProbabilityTheory.tendsto_toWeakSpace_iff_forall_dual.mp (hw_lim j))
        ((innerSL ℝ y).comp TauCeti.Wkp.weakLaplacianL)
      refine (ht1.congr (fun m ↦ ?_)).trans_eq ?_
      · dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact real_inner_comm _ _
      · congr 1
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    have hlim_f : ∀ j : Fin n, ∀ y : Lp H 2 μ_t,
        Tendsto (fun m ↦ ⟪f_gal m j, y⟫_ℝ) atTop (𝓝 ⟪f_lim j, y⟫_ℝ) := fun j y ↦ by
      have htend := (continuousLinearMap_lp_setIntegral_tendsto hsub_t measurableSet_Ioo
        B_op (y : ℝ → H) (Lp.memLp y) (hu_wk_M M j)).comp hσ_mono.tendsto_atTop
      have h_eq_lim : ∫ s in I_t, ⟪B_op (u s j), y s⟫_ℝ = ⟪f_lim j, y⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        have hmem_u : MemLp (fun s ↦ B_op (u s j)) 2 μ_t := B_op.comp_memLp'
          ((hu_mem j).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
        filter_upwards [hmem_u.coeFn_toLp] with s hs
        dsimp only [f_lim]
        rw [hs, real_inner_comm]
      have h_eq_seq : ∀ m, ∫ s in I_t, ⟪B_op (G.u_gal (φ (σ m)) s j), y s⟫_ℝ =
          ⟪f_gal m j, y⟫_ℝ := fun m ↦ by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        have hmem_m : MemLp (fun s ↦ B_op (G.u_gal (φ (σ m)) s j)) 2 μ_t :=
          B_op.comp_memLp' (((Continuous.comp (continuous_apply j)
            (G.u_cont (φ (σ m)))).continuousOn).memLp_restrict_of_subset_isCompact
              (isCompact_Icc (a := 0) (b := t)) measurableSet_Ioo Ioo_subset_Icc_self 2)
        filter_upwards [hmem_m.coeFn_toLp] with s hs
        dsimp only [f_gal]
        rw [hs, real_inner_comm]
      exact (htend.congr fun m ↦ h_eq_seq m).trans_eq (congrArg 𝓝 h_eq_lim)
    have hnorm_f_gal : ∀ m j, ‖f_gal m j‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖B_op (G.u_gal (φ (σ m)) s j)‖ ^ 2 := fun m j ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hmem_m : MemLp (fun s ↦ B_op (G.u_gal (φ (σ m)) s j)) 2 μ_t :=
        B_op.comp_memLp' (((Continuous.comp (continuous_apply j)
          (G.u_cont (φ (σ m)))).continuousOn).memLp_restrict_of_subset_isCompact
            (isCompact_Icc (a := 0) (b := t)) measurableSet_Ioo Ioo_subset_Icc_self 2)
      filter_upwards [hmem_m.coeFn_toLp] with s hs
      dsimp only [f_gal]
      rw [hs, real_inner_self_eq_norm_sq]
    have hnorm_f_lim : ∀ j, ‖f_lim j‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖B_op (u s j)‖ ^ 2 := fun j ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      have hmem_u : MemLp (fun s ↦ B_op (u s j)) 2 μ_t := B_op.comp_memLp'
        ((hu_mem j).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
      filter_upwards [hmem_u.coeFn_toLp] with s hs
      dsimp only [f_lim]
      rw [hs, real_inner_self_eq_norm_sq]
    have hbd_pair : ∀ m : ℕ, (∑ j : Fin n, ‖g_gal m j‖ ^ 2) + (∑ j : Fin n, ‖f_gal m j‖ ^ 2) ≤
        (2 / θ) * E₀ := fun m ↦ by
      have hg_val : ∀ j : Fin n, g_gal m j =
          TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (G.u_gal (φ (σ m)) t j)) :=
        fun j ↦ (PDE.value_weakLaplacianWkpL 2 (G.u_gal (φ (σ m)) t j)).symm
      have hint_sum : (∑ j : Fin n, ‖f_gal m j‖ ^ 2) =
          ∫ s in (0 : ℝ)..t, ∑ j : Fin n, ‖B_op (G.u_gal (φ (σ m)) s j)‖ ^ 2 := by
        simp_rw [hnorm_f_gal]
        refine (intervalIntegral.integral_finsetSum fun j _ ↦ ?_).symm
        have hcont : Continuous (fun s ↦ ‖B_op (G.u_gal (φ (σ m)) s j)‖ ^ 2) :=
          ((B_op.continuous.comp ((continuous_apply j).comp (G.u_cont (φ (σ m))))).norm).pow 2
        exact hcont.intervalIntegrable 0 t
      simp_rw [hg_val]
      rw [hint_sum]
      exact G.energy_estimate (φ (σ m)) ht_pos.le
    have hpair := hilbert_pair_sum_le_of_weak_tendsto hlim_g hlim_f hbd_pair
    have hint_lim : (∑ j : Fin n, ‖f_lim j‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ∑ j : Fin n, ‖B_op (u s j)‖ ^ 2 := by
      simp_rw [hnorm_f_lim]
      refine (intervalIntegral.integral_finsetSum fun j _ ↦ ?_).symm
      have hmem_B : ∀ j, MemLp (fun s ↦ B_op (u s j)) 2 μ_t := fun j ↦ B_op.comp_memLp'
        ((hu_mem j).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr
        (((hmem_B j).integrable_norm_pow two_ne_zero).congr
          (Eventually.of_forall fun _ ↦ by simp))
    rw [hint_lim] at hpair
    exact hpair

end EnergyEstimatePassage

section MainTheorems

/-- Converts a `GalerkinApproxSequence` into a global regular Kuramoto–Sivashinsky solution
`(u, u_t)` paired with global `W^{2,2}(Ω) ∩ H¹₀(Ω)` time-slices `u_h2 : ℝ → Fin n → W^{2,2}(Ω)`
satisfying `u_h2 0 = u₀`, `IsRegularKSSolution`, exponential decay `(3.11)`, and the integrated
energy bound `(3.12)` for all `t ≥ 0`. -/
theorem exists_regularKSSolution_of_galerkinApproxSequence {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne}
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (G : GalerkinApproxSequence hn hn7 l₀ l₁ D u₀) :
    ∃ (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
      (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (u_h2 : ℝ → Fin n → TauCeti.Wkp volume Ω 2 2),
      u_h2 0 = u₀ ∧
      (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u t j) = u_h2 t j) ∧
      (∀ t ≥ 0, ∀ j : Fin n,
        TauCeti.Wkp.lowerOrder 1 (u_h2 t j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      IsRegularKSSolution hn hn7 hΩ u₀ u u_t ∧
      (∀ t ≥ 0, ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2 ≤
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
          Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
            (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2))) ∧
      (∀ t ≥ 0,
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2) +
          (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2) ≤
          (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) := by
  obtain ⟨φ, u, u_t, hφ_mono, hu_mem, hut_mem, hdir_u, hdir_lap, hftc_ae, hpde_ae, hu_wk_M,
    hut_wk_M⟩ := exists_subseq_galerkin_weak_limit G
  have hfixed : ∀ t : ℝ, 0 ≤ t →
      ∃ (w : Fin n → TauCeti.Wkp volume Ω 2 2) (σ : ℕ → ℕ),
        StrictMono σ ∧
        (∀ j : Fin n, ‖w j‖ ≤ G.M_h2) ∧
        (∀ j : Fin n, TauCeti.Wkp.lowerOrder 1 (w j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
        (∀ j : Fin n, TauCeti.Wkp.value 2 (w j) =
          TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j) ∧
        (∀ j : Fin n, Tendsto (fun m ↦ toWeakSpace ℝ (TauCeti.Wkp volume Ω 2 2)
          (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (G.u_gal (φ (σ m)) t j)))
          atTop (𝓝 (toWeakSpace ℝ (TauCeti.Wkp volume Ω 2 2) (w j)))) ∧
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w j)‖ ^ 2 ≤
          (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
            Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
              (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2))) :=
    fun t ht ↦ exists_fixed_time_h2_data G hφ_mono hut_mem hut_wk_M ht
  choose w_pt σ_pt hσ_mono hw_norm hw_dir hw_val hw_lim hw_decay using hfixed
  let u_h2 : ℝ → Fin n → TauCeti.Wkp volume Ω 2 2 :=
    fun t ↦ if ht : 0 ≤ t then w_pt t ht else u₀
  have hu_h2_at : ∀ {t : ℝ} (ht : 0 ≤ t), u_h2 t = w_pt t ht := fun ht ↦ by
    simp only [u_h2, ht, ↓reduceDIte]
  have hu_h2_zero : u_h2 0 = u₀ := by
    ext j
    apply TauCeti.Wkp.ext 2
    have hval := hw_val 0 le_rfl j
    simp only [intervalIntegral.integral_same, add_zero] at hval
    rw [hu_h2_at le_rfl]
    exact hval
  have hu_h2_norm : ∀ t ≥ 0, ∀ j : Fin n, ‖u_h2 t j‖ ≤ G.M_h2 := fun t ht j ↦ by
    rw [hu_h2_at ht]
    exact hw_norm t ht j
  have hu_h2_dir : ∀ t ≥ 0, ∀ j : Fin n,
      TauCeti.Wkp.lowerOrder 1 (u_h2 t j) ∈ TauCeti.w1p0Submodule volume Ω 2 := fun t ht j ↦ by
    rw [hu_h2_at ht]
    exact hw_dir t ht j
  have hu_h2_val : ∀ t ≥ 0, ∀ j : Fin n, TauCeti.Wkp.value 2 (u_h2 t j) =
      TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j := fun t ht j ↦ by
    rw [hu_h2_at ht]
    exact hw_val t ht j
  have hu_h2_decay : ∀ t ≥ 0, ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2 ≤
      (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
        Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
          (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2)) := fun t ht ↦ by
    rw [hu_h2_at ht]
    exact hw_decay t ht
  have hu_h2_ae : ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u t j) = u_h2 t j := fun j ↦ by
    filter_upwards [hftc_ae j, ae_restrict_mem measurableSet_Ioi] with t hftc ht_pos
    apply TauCeti.Wkp.ext 2
    rw [TauCeti.Wkp.value_lowerOrderIter, hftc, hu_h2_val t ht_pos.le j]
  have hu_memLp_top_h2 : ∀ j : Fin n,
      MemLp (fun t ↦ TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u t j)) ⊤
        (volume.restrict (Ioi (0 : ℝ))) := fun j ↦ by
    have hsmL : AEStronglyMeasurable
        (fun t ↦ TauCeti.Wkp.lowerOrderIterL (mu := volume) (Omega := Ω) (p := 2)
          2 (by omega : 2 ≤ 4) (u t j))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (TauCeti.Wkp.lowerOrderIterL 2 (by omega : 2 ≤ 4)).continuous.comp_aestronglyMeasurable
        (hu_mem j).aestronglyMeasurable
    have hsm : AEStronglyMeasurable
        (fun t ↦ TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u t j))
        (volume.restrict (Ioi (0 : ℝ))) :=
      hsmL.congr (Eventually.of_forall fun t ↦ TauCeti.Wkp.lowerOrderIterL_apply _ (u t j))
    refine memLp_top_of_bound hsm G.M_h2 ?_
    filter_upwards [hu_h2_ae j, ae_restrict_mem measurableSet_Ioi] with t ht_eq ht_pos
    rw [ht_eq]
    exact hu_h2_norm t ht_pos.le j
  have hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t :=
    { memLp_top_h2 := hu_memLp_top_h2
      memLp_two_h4 := hu_mem
      memLp_two_dt := hut_mem
      dirichlet_u := hdir_u
      dirichlet_laplacian := hdir_lap
      bochner_ftc := hftc_ae
      pde_ae := hpde_ae }
  have henergy : ∀ t ≥ 0,
      (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2) +
        (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2) ≤
        (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
          ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := fun t ht ↦ by
    have hw_dec0 : ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w_pt t ht j)‖ ^ 2 ≤
        ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
      have h1 := hw_decay t ht
      have hlam_nn : 0 ≤ PDE.boxSteklovConst l₀ l₁ ^ 2 *
          (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hθ.le) ht) (by norm_num)
      have hexp_le : Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
          (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      exact h1.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hexp_le)
    rw [hu_h2_at ht]
    exact energy_estimate_passage_at_time hl G hu_mem hu_wk_M hθ ht (hσ_mono t ht)
      (hw_lim t ht) hw_dec0
  exact ⟨u, u_t, u_h2, hu_h2_zero, hu_h2_ae, hu_h2_dir, hsol, hu_h2_decay, henergy⟩

/-- **Theorem 3.1 — Global Regular Well-Posedness of the Multi-Dimensional
Kuramoto–Sivashinsky Equation**: for spatial dimensions `2 ≤ n ≤ 7`, any nonempty smooth bounded
domain `Ω ⊆ ∏ i, (l₀ i, l₁ i)` with enclosing box Steklov constant `a = PDE.boxSteklovConst l₀ l₁`
satisfying `θ = 1 - 1 / a > 0`, canonical Navier constant `C_s = navierSupConst hn hn7 hΩ`, and
initial datum `u₀ ∈ (W^{2,2}(Ω) ∩ H¹₀(Ω))ⁿ` satisfying the small-data positivity condition
`θ - (2 C_s² 7³ / (a θ)) ∑_j ‖Δ_w (u₀ j)‖² > 0`, there exists a unique global regular solution
`(u, u_t)` of `(3.1)`, `(3.3)`, `(3.4)` in `L^∞(ℝ⁺; W^{2,2}(Ω)) ∩ L²(ℝ⁺; W^{4,2}(Ω))` with
`u_t ∈ L²(ℝ⁺; L²(Ω))` and `W^{2,2}(Ω) ∩ H¹₀(Ω)` pointwise time-traces `u_h2`, satisfying
`u_h2 0 = u₀`, the exponential `H²` decay bound `(3.11)`, and the integrated energy–dissipation
bound `(3.12)` for all `t ≥ 0`. -/
theorem kuramotoSivashinsky_global_regular_wellPosedness {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2)
    (hu₀_bc : ∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hsmall : 0 < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
      (2 * navierSupConst hn hn7 hΩ ^ 2 * (7 : ℝ) ^ 3 /
        (PDE.boxSteklovConst l₀ l₁ *
          (1 - 1 / PDE.boxSteklovConst l₀ l₁))) *
        ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) :
    ∃ (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
      (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (u_h2 : ℝ → Fin n → TauCeti.Wkp volume Ω 2 2),
      u_h2 0 = u₀ ∧
      (∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) (u t j) = u_h2 t j) ∧
      (∀ t ≥ 0, ∀ j : Fin n,
        TauCeti.Wkp.lowerOrder 1 (u_h2 t j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      IsRegularKSSolution hn hn7 hΩ u₀ u u_t ∧
      (∀ t ≥ 0, ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2 ≤
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
          Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
            (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2))) ∧
      (∀ t ≥ 0,
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2) +
          (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2) ≤
          (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) ∧
      (∀ (v : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
        (v_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        IsRegularKSSolution hn hn7 hΩ u₀ v v_t →
        u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v ∧
        u_t =ᵐ[volume.restrict (Ioi (0 : ℝ))] v_t) := by
  obtain ⟨D⟩ := PDE.exists_dirichletEigenbasis hn hΩ hΩ_ne
  obtain ⟨G⟩ := exists_galerkinApproxSequence hn hn7 hl hsub hΩ hΩ_ne D hθ u₀ hu₀_bc hsmall
  obtain ⟨u, u_t, u_h2, h0, hae, hdir, hsol, hdec, hene⟩ :=
    exists_regularKSSolution_of_galerkinApproxSequence hl hθ G
  exact ⟨u, u_t, u_h2, h0, hae, hdir, hsol, hdec, hene,
    fun v v_t hv ↦ kuramotoSivashinsky_unique hn hn7 hl hsub hΩ hθ hsol hv⟩

/-- **Joint intended-domain non-vacuity of Theorem 3.1**: for every dimension `2 ≤ n ≤ 7`, on
`Ω = B(0, 1 / 2) ⊂ (-1 / 2, 1 / 2)ⁿ`, there exist nonzero curl-free initial data
`u₀ ∈ (W^{2,2}(Ω) ∩ H¹₀(Ω))ⁿ` satisfying the small-data hypothesis `(3.10)` with canonical constant
`navierSupConst` and a unique nontrivial global regular solution `(u, u_t, u_h2)` satisfying
`u_h2 0 = u₀`, `IsRegularKSSolution`, exponential decay `(3.11)`, and `(3.12)` with
`¬ (u =ᵐ[Ioi 0] 0)`. -/
theorem exists_smallBall_global_regular_solution {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7) :
    ∃ (l₀ l₁ : Fin n → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
      (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2)
      (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
      (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (u_h2 : ℝ → Fin n → TauCeti.Wkp volume Ω 2 2),
      l₀ = (fun _ ↦ -1 / 2) ∧ l₁ = (fun _ ↦ 1 / 2) ∧
      Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩ ∧
      u₀ ≠ 0 ∧
      IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
      u_h2 0 = u₀ ∧
      IsRegularKSSolution hn hn7 hΩ u₀ u u_t ∧
      (¬ (u =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0)) ∧
      (∀ t ≥ 0, ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2 ≤
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
          Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
            (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2))) ∧
      (∀ t ≥ 0,
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2) +
          (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2) ≤
          (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) := by
  obtain ⟨l₀, l₁, Ω, hΩ, rfl, rfl, rfl, hl, hsub, hΩ_ne, hθ,
      u₀, hu₀_ne, hu₀_bc, hu₀_cf, hsmall⟩ :=
    exists_smallBall_admissible_initialData hn hn7
  obtain ⟨u, u_t, u_h2, h0, _, _, hsol, hdec, hene, _⟩ :=
    kuramotoSivashinsky_global_regular_wellPosedness hn hn7 hl hsub hΩ hΩ_ne hθ u₀ hu₀_bc
      hsmall
  let i₀ : Fin n := ⟨0, by omega⟩
  have hu₀_nonzero : u₀ ≠ 0 := fun h ↦ hu₀_ne (by
    rw [h, Pi.zero_apply, ← TauCeti.Wkp.valueL_apply, map_zero])
  have hu_nontriv : ¬ (u =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) := by
    intro hu0
    have hae_val0 : (fun t : ℝ ↦ TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [hsol.bochner_ftc i₀, hu0] with t hftc ht0
      have hut0 : u t i₀ = 0 := congrFun ht0 i₀
      rw [← hftc, hut0, Pi.zero_apply, ← TauCeti.Wkp.valueL_apply, map_zero]
    have hcont : ContinuousWithinAt
        (fun t : ℝ ↦ TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀) (Ici 0) 0 := by
      rw [ContinuousWithinAt, intervalIntegral.integral_same, add_zero]
      exact hsol.tendsto_primitive_zero i₀
    have hpos_val : 0 < ‖TauCeti.Wkp.value 2 (u₀ i₀)‖ := norm_pos_iff.mpr hu₀_ne
    have hev_pos : {t : ℝ | 0 < ‖TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀‖} ∈
        𝓝[Ici (0 : ℝ)] 0 := by
      have ht_norm : ContinuousWithinAt
          (fun t : ℝ ↦ ‖TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀‖)
          (Ici (0 : ℝ)) 0 :=
        continuous_norm.continuousAt.comp_continuousWithinAt hcont
      have hpos0 : 0 < ‖TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..0, u_t s i₀‖ := by
        simpa only [intervalIntegral.integral_same, add_zero] using hpos_val
      exact ht_norm.tendsto (Ioi_mem_nhds hpos0)
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
    have hsub_null : Ioo 0 r ⊆
        {t ∈ Ioi (0 : ℝ) |
          TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀ ≠ 0} := by
      intro t ht
      refine ⟨ht.1, fun hz ↦ ?_⟩
      have hgt := hr ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2, ht.1.le⟩
      rw [Set.mem_ofPred_eq, hz, norm_zero] at hgt
      exact lt_irrefl 0 hgt
    have hnull : volume
        {t ∈ Ioi (0 : ℝ) |
          TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀ ≠ 0} = 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae_val0
      have hset : {t | ¬ (t ∈ Ioi (0 : ℝ) →
            TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀ = 0)} =
          {t ∈ Ioi (0 : ℝ) |
            TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀ ≠ 0} := by
        ext t; simp [not_imp]
      rw [← hset]
      exact ae_iff.mp hae_val0
    have hmeas_pos : 0 < volume (Ioo 0 r) := by
      rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hr_pos
    exact hmeas_pos.ne' (measure_mono_null hsub_null hnull)
  exact ⟨_, _, _, hΩ, u₀, u, u_t, u_h2, rfl, rfl, rfl, hu₀_nonzero, hu₀_cf, h0, hsol,
    hu_nontriv, hdec, hene⟩

/-- **Failure of `(3.2)` along the global Theorem 3.1 flow from curl-free gradient data**:
for every dimension `2 ≤ n ≤ 7`, on `Ω = B(0, 1/2) ⊂ (-1/2, 1/2)ⁿ`, there exist a compactly
supported smooth potential `φ₀ ∈ 𝓓(Ω, ℝ)`, nonzero curl-free initial datum
`u₀ = ∇φ₀ ∈ (W^{2,2}(Ω) ∩ H¹₀(Ω))ⁿ` satisfying `(3.10)`, a positive time `t₀ > 0`, and the unique
global regular solution `(u, u_t, u_h2)` of Theorem 3.1 (`u_h2 0 = u₀`, `IsRegularKSSolution`,
`(3.11)`, and `(3.12)`), such that **every** global regular solution `(v, v_t)` starting from `u₀`
(and in particular `(u, u_t)`) violates the curl-free condition `(3.2)` almost everywhere on the
positive-measure interval `(t₀, t₀ + 1)`. -/
theorem curlFree_initialData_breaks_curlFree_counterexample {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7) :
    ∃ (l₀ l₁ : Fin n → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
      (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (φ₀ : 𝓓(Ω, ℝ)) (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) (t₀ : ℝ)
      (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
      (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (u_h2 : ℝ → Fin n → TauCeti.Wkp volume Ω 2 2),
      l₀ = (fun _ ↦ -1 / 2) ∧ l₁ = (fun _ ↦ 1 / 2) ∧
      Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩ ∧
      (∀ j : Fin n,
        u₀ j = TauCeti.Wkp.ofTestFunctionₗ 2
          (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ₀)) ∧
      u₀ ≠ 0 ∧
      (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
      (0 : ℝ) < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
        (2 * navierSupConst hn hn7 hΩ ^ 2 * (7 : ℝ) ^ 3 /
          (PDE.boxSteklovConst l₀ l₁ * (1 - 1 / PDE.boxSteklovConst l₀ l₁))) *
          ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 ∧
      0 < t₀ ∧
      u_h2 0 = u₀ ∧
      IsRegularKSSolution hn hn7 hΩ u₀ u u_t ∧
      (∀ t ≥ 0, ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2 ≤
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) *
          Real.exp (-(PDE.boxSteklovConst l₀ l₁ ^ 2 *
            (1 - 1 / PDE.boxSteklovConst l₀ l₁) * t / 2))) ∧
      (∀ t ≥ 0,
        (∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u_h2 t j)‖ ^ 2) +
          (∫ s in (0 : ℝ)..t, ∑ j : Fin n,
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2) ≤
          (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) ∧
      ∀ (v : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
        (v_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        IsRegularKSSolution hn hn7 hΩ u₀ v v_t →
        ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + 1)),
          ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 3 (v t j)) := by
  obtain ⟨l₀, l₁, Ω, hΩ, φ₀, u₀, t₀, hl₀, hl₁, hΩ_eq, hl, hsub, hΩ_ne, hθ, hu₀_grad, hu₀_ne,
    hu₀_bc, hu₀_cf, hsmall, ht₀_pos, hbreaks⟩ :=
    exists_curlFree_initialData_breaks_curlFree_of_energy_bound hn hn7
  obtain ⟨u, u_t, u_h2, h0, _, _, hsol, hdec, hene, huniq⟩ :=
    kuramotoSivashinsky_global_regular_wellPosedness hn hn7 hl hsub hΩ hΩ_ne hθ u₀ hu₀_bc
      hsmall
  have hu_breaks : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + 1)),
      ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 3 (u t j)) :=
    hbreaks u u_t hsol
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (hene (t₀ + 1) (by linarith)))
  refine ⟨l₀, l₁, Ω, hΩ, φ₀, u₀, t₀, u, u_t, u_h2, hl₀, hl₁, hΩ_eq, hu₀_grad, hu₀_ne, hu₀_bc,
    hu₀_cf, hsmall, ht₀_pos, h0, hsol, hdec, hene, fun v v_t hv ↦ ?_⟩
  have hIoo_sub : Ioo t₀ (t₀ + 1) ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht₀_pos.trans ht.1
  have huv_oo := ae_restrict_of_ae_restrict_of_subset hIoo_sub (huniq v v_t hv).1
  filter_upwards [hu_breaks, huv_oo] with t ht_brk ht_eq
  rw [← ht_eq]
  exact ht_brk

end MainTheorems

end Papers.arxiv_2203_14739

end
