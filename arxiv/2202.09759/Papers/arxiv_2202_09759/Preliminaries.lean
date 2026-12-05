module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Van Dung Nguyen and Nguyen The Vinh,
"A Tseng type stochastic forward-backward algorithm for monotone inclusions", arXiv:2202.09759 (v1),
https://arxiv.org/abs/2202.09759. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.NormedSpace.Opial
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.UniformConvexity
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Preliminaries for Stochastic Tseng Forward-Backward Splitting

This module connects the Section 2 background of Nguyen and Vinh (`arXiv:2202.09759v1`) with
canonical monotone operator, variational analysis, weak compactness, Opial, and
Robbins–Siegmund almost-supermartingale declarations from `PaperLib` and `TauCeti`, and
proves the stochastic Opial weak-convergence lemma in separable real Hilbert spaces.

## Main declarations

* `resolvent_mem_and_firmlyNonexpansive`: resolvent characterization and firm nonexpansiveness
  for maximal monotone operators.
* `maximalMonotone_add_lipschitz`: maximal monotonicity of `A + B` for maximal monotone `A`
  and Lipschitz monotone `B`.
* `robbins_siegmund_convergence`: Robbins–Siegmund almost-supermartingale convergence.
* `det_opial_weak_tendsto`: deterministic weak convergence from norm convergence on `C` and
  weak sequential cluster containment in `C`.
* `stochastic_opial_weak_tendsto`: almost-sure weak convergence of a random process in a
  separable real Hilbert space to a `C`-valued measurable random vector.

## Source correspondence

* `main.tex`, Section 2:
  * Definitions 2.1–2.3: realized via `MonotoneOperator.IsSetMonotone`,
    `MonotoneOperator.IsMaximalMonotone`, `VariationalAnalysis.IsIncreasingModulus`,
    `VariationalAnalysis.IsMonotoneWithModulus`, `MonotoneOperator.IsSetStronglyMonotone`,
    `MonotoneOperator.resolvent`, `IsFirmlyNonexpansive`, `LipschitzWith`,
    `VariationalAnalysis.InGamma0`, `TauCeti.subdifferential`, `VariationalAnalysis.proximalOp`,
    `TauCeti.fenchelConjugate`, and `VariationalAnalysis.infConv`.
  * Lemma 2.4: `resolvent_mem_and_firmlyNonexpansive`.
  * Lemma 2.5: `maximalMonotone_add_lipschitz`.
  * Lemma 2.6: `robbins_siegmund_convergence`.
  * Lemma 2.7: `stochastic_opial_weak_tendsto`.

## Formalization Notes

None.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_09759

section MonotoneOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Resolvent characterization and firm nonexpansiveness**: for a maximally
monotone operator `A : H → Set H` and `lam > 0`, `resolvent A lam x` satisfies
`lam⁻¹ • (x - resolvent A lam x) ∈ A (resolvent A lam x)` for every `x : H`, and
`resolvent A lam` is firmly nonexpansive. -/
theorem resolvent_mem_and_firmlyNonexpansive {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {lam : ℝ} (hlam : 0 < lam) :
    (∀ x : H, lam⁻¹ • (x - MonotoneOperator.resolvent A lam x) ∈
      A (MonotoneOperator.resolvent A lam x)) ∧
    IsFirmlyNonexpansive (MonotoneOperator.resolvent A lam) :=
  ⟨fun x ↦ hA.sub_resolvent_mem hlam x, hA.isFirmlyNonexpansive_resolvent hlam⟩

/-- **Maximal monotonicity of a maximal monotone plus a Lipschitz monotone operator**: if `A : H
→ Set H` is maximally monotone and `B : H → H` is monotone and
`L`-Lipschitz continuous, then `A + B` is maximally monotone. -/
theorem maximalMonotone_add_lipschitz {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {B : H → H} {L : ℝ≥0}
    (hB_mono : IsMonotoneOperator B) (hB_lip : LipschitzWith L B) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) :=
  hA.add_ofFun_of_lipschitzWith hB_mono hB_lip

end MonotoneOperators

section RobbinsSiegmund

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Robbins–Siegmund almost-supermartingale convergence**: if
`(V, β, D, ξ)` is an `IsAlmostSupermartingale` quadruple on a probability space `(Ω, mΩ, P)`
with `∑ n, β n ω < ∞` and `∑ n, ξ n ω < ∞` almost surely, then `∑ n, D n ω < ∞` almost surely
and `V n ω` converges almost surely to a finite nonnegative limit. -/
theorem robbins_siegmund_convergence {V β D ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (h : MeasureTheory.IsAlmostSupermartingale V β D ξ ℱ P)
    (hβ : ∀ᵐ ω ∂P, Summable (fun n ↦ β n ω)) (hξ : ∀ᵐ ω ∂P, Summable (fun n ↦ ξ n ω)) :
    (∀ᵐ ω ∂P, Summable (fun n ↦ D n ω)) ∧
      ∀ᵐ ω ∂P, ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) :=
  h.ae_summable_and_exists_tendsto hβ hξ

end RobbinsSiegmund

section StochasticOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_weak_subseq_of_bounded {R : ℝ} {u : ℕ → H} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (y : H) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (u (σ k))) atTop (𝓝 (toWeakSpace ℝ H y)) := by
  have : UniformConvexSpace H :=
    @InnerProductSpace.toUniformConvexSpace H _ (InnerProductSpace.rclikeToReal ℝ H)
  have hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hSeq : IsSeqCompact (toWeakSpace ℝ H '' closedBall (0 : H) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 R)
  have hu_mem : ∀ n, toWeakSpace ℝ H (u n) ∈ toWeakSpace ℝ H '' closedBall (0 : H) R :=
    fun n ↦ ⟨u n, mem_closedBall_zero_iff.2 (hu n), rfl⟩
  obtain ⟨_, ⟨y, _, rfl⟩, σ, hσ, hlim⟩ := hSeq hu_mem
  exact ⟨y, σ, hσ, hlim⟩

/-- **Deterministic Opial weak convergence**: if `C : Set H` is nonempty and closed,
`‖u n - p‖` converges for every `p ∈ C`, and every weak sequential cluster point of `u`
lies in `C`, then `u` converges weakly to a unique point of `C`. -/
theorem det_opial_weak_tendsto {C : Set H} (hC_ne : C.Nonempty) {u : ℕ → H}
    (hnorm : ∀ p ∈ C, ∃ r : ℝ, Tendsto (fun n ↦ ‖u n - p‖) atTop (𝓝 r))
    (hclust : ∀ (y : H) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ C) :
    ∃ y ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H y)) := by
  obtain ⟨p₀, hp₀⟩ := hC_ne
  obtain ⟨r₀, hr₀⟩ := hnorm p₀ hp₀
  obtain ⟨B, hB⟩ := hr₀.isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hB
  obtain ⟨N₀, hN₀⟩ := hB
  let R : ℝ := max (‖p₀‖ + max B 0)
    ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _)⟩ fun n ↦ ‖u n‖)
  have hu_bdd : ∀ n, ‖u n‖ ≤ R := by
    intro n
    by_cases hn : N₀ ≤ n
    · calc ‖u n‖ = ‖(u n - p₀) + p₀‖ := by abel_nf
        _ ≤ ‖u n - p₀‖ + ‖p₀‖ := norm_add_le _ _
        _ ≤ B + ‖p₀‖ := by linarith [hN₀ n hn]
        _ ≤ ‖p₀‖ + max B 0 := by linarith [le_max_left B 0]
        _ ≤ R := le_max_left _ _
    · push Not at hn
      have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_lt hn)
      exact (Finset.le_sup' (fun k ↦ ‖u k‖) hmem).trans (le_max_right _ _)
  obtain ⟨y₀, σ₀, hσ₀, hlim₀⟩ := exists_weak_subseq_of_bounded hu_bdd
  have hy₀ : y₀ ∈ C := hclust y₀ σ₀ hσ₀ hlim₀
  refine ⟨y₀, hy₀, ?_⟩
  by_contra hnot
  rw [tendsto_atTop_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hU_mem, hU_open, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ n ≥ N, toWeakSpace ℝ H (u n) ∉ U := fun N ↦ hfreq N
  let ψ : ℕ → ℕ := Nat.rec (hfreq' 0).choose fun _ prev ↦ (hfreq' (prev + 1)).choose
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hfreq' (ψ k + 1)).choose_spec.1
  have hψ_not : ∀ k, toWeakSpace ℝ H (u (ψ k)) ∉ U := by
    intro k
    cases k with
    | zero => exact (hfreq' 0).choose_spec.2
    | succ k => exact (hfreq' (ψ k + 1)).choose_spec.2
  obtain ⟨y₁, τ, hτ, hlim₁⟩ := exists_weak_subseq_of_bounded (fun k ↦ hu_bdd (ψ k))
  have hy₁ : y₁ ∈ C := hclust y₁ (ψ ∘ τ) (hψ_mono.comp hτ) hlim₁
  have hy_ne : y₁ ≠ y₀ := by
    intro heq
    rw [heq] at hlim₁
    obtain ⟨K, hK⟩ := tendsto_atTop_nhds.1 hlim₁ U hU_mem hU_open
    exact hψ_not (τ K) (hK K le_rfl)
  obtain ⟨r_a, hra⟩ := hnorm y₀ hy₀
  obtain ⟨r_b, hrb⟩ := hnorm y₁ hy₁
  have hopial : NormedSpace.HasOpialShifted ℝ H := inferInstance
  have hlt₁ : r_b < r_a := by
    have h1 := hopial.liminf_sub_lt_liminf_sub hlim₁ hy_ne.symm
    have ha' : Tendsto (fun k ↦ ‖u (ψ (τ k)) - y₀‖) atTop (𝓝 r_a) :=
      hra.comp (hψ_mono.comp hτ).tendsto_atTop
    have hb' : Tendsto (fun k ↦ ‖u (ψ (τ k)) - y₁‖) atTop (𝓝 r_b) :=
      hrb.comp (hψ_mono.comp hτ).tendsto_atTop
    rw [hb'.liminf_eq, ha'.liminf_eq] at h1
    exact h1
  have hlt₂ : r_a < r_b := by
    have h2 := hopial.liminf_sub_lt_liminf_sub hlim₀ hy_ne
    have ha' : Tendsto (fun k ↦ ‖u (σ₀ k) - y₀‖) atTop (𝓝 r_a) :=
      hra.comp hσ₀.tendsto_atTop
    have hb' : Tendsto (fun k ↦ ‖u (σ₀ k) - y₁‖) atTop (𝓝 r_b) :=
      hrb.comp hσ₀.tendsto_atTop
    rw [ha'.liminf_eq, hb'.liminf_eq] at h2
    exact h2
  linarith

omit [CompleteSpace H] in
private lemma closedBall_eq_iInter_dense [TopologicalSpace.SeparableSpace H] (d : H) (q : ℝ)
    (hq : 0 ≤ q) :
    closedBall d q = ⋂ s : ℕ,
      {y : H | ⟪TopologicalSpace.denseSeq H s, y - d⟫_ℝ ≤ q * ‖TopologicalSpace.denseSeq H s‖} := by
  ext y
  simp only [mem_closedBall, dist_eq_norm, mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun hy s ↦ (real_inner_le_norm (TopologicalSpace.denseSeq H s) (y - d)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)), fun hall ↦ ?_⟩
  by_cases hyd : y - d = 0
  · rw [hyd, norm_zero]; exact hq
  · have hpos : 0 < ‖y - d‖ := norm_pos_iff.2 hyd
    have hdense := TopologicalSpace.denseRange_denseSeq H
    have hmem_cl : y - d ∈ closure (Set.range (TopologicalSpace.denseSeq H)) :=
      hdense (y - d)
    rw [Metric.mem_closure_iff] at hmem_cl
    have happrox : ∀ k : ℕ, ∃ s : ℕ,
        dist (y - d) (TopologicalSpace.denseSeq H s) < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hmem_cl (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨s, hs⟩
    choose φ hφ using happrox
    have hφ_lim : Tendsto (fun k : ℕ ↦ TopologicalSpace.denseSeq H (φ k))
        atTop (𝓝 (y - d)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_comm]
      refine (hφ k).trans ?_
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hk1]
      have hN' : 1 < ε * (N : ℝ) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hε).1 hN
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      nlinarith
    have hcont : Continuous (fun z : H ↦ ⟪z, y - d⟫_ℝ - q * ‖z‖) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_const.mul continuous_norm)
    have hlim : Tendsto (fun k : ℕ ↦
        ⟪TopologicalSpace.denseSeq H (φ k), y - d⟫_ℝ -
          q * ‖TopologicalSpace.denseSeq H (φ k)‖)
        atTop (𝓝 (⟪y - d, y - d⟫_ℝ - q * ‖y - d‖)) :=
      (hcont.tendsto (y - d)).comp hφ_lim
    have hle0 : ⟪y - d, y - d⟫_ℝ - q * ‖y - d‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun k ↦ sub_nonpos.2 (hall (φ k))
    rw [real_inner_self_eq_norm_sq] at hle0
    nlinarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma isOpen_eq_iUnion_closedBall [TopologicalSpace.SeparableSpace H] {u : Set H}
    (hu : IsOpen u) :
    u = ⋃ (s : ℕ) (q : ℚ)
      (_ : (0 : ℝ) < q ∧ closedBall (TopologicalSpace.denseSeq H s) q ⊆ u),
      closedBall (TopologicalSpace.denseSeq H s) q := by
  ext y
  simp only [mem_iUnion, mem_closedBall]
  refine ⟨fun hy ↦ ?_, fun ⟨s, q, ⟨_, hsub⟩, hyd⟩ ↦ hsub hyd⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu y hy
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show 0 < ε / 3 by linarith)
  have hdense := TopologicalSpace.denseRange_denseSeq H
  have hy_mem : y ∈ closure (Set.range (TopologicalSpace.denseSeq H)) := hdense y
  rw [Metric.mem_closure_iff] at hy_mem
  obtain ⟨_, ⟨s, rfl⟩, hd_dist⟩ := hy_mem q hq_pos
  refine ⟨s, q, ⟨hq_pos, fun z hz ↦ hball ?_⟩, hd_dist.le⟩
  rw [Metric.mem_ball]
  calc dist z y ≤ dist z (TopologicalSpace.denseSeq H s) +
          dist (TopologicalSpace.denseSeq H s) y := dist_triangle _ _ _
    _ ≤ (q : ℝ) + dist y (TopologicalSpace.denseSeq H s) := by
          rw [dist_comm (TopologicalSpace.denseSeq H s) y]; linarith [mem_closedBall.1 hz]
    _ < ε := by linarith

private lemma aemeasurable_of_forall_inner_aemeasurable [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → H}
    (hinner : ∀ z : H, AEMeasurable (fun ω ↦ ⟪z, f ω⟫_ℝ) P) :
    AEMeasurable f P := by
  have hsc : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  refine NullMeasurable.aemeasurable fun s hs ↦ ?_
  rw [BorelSpace.measurable_eq (α := H)] at hs
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC u hu =>
    rw [isOpen_eq_iUnion_closedBall hu]
    simp only [preimage_iUnion]
    refine NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun q ↦
      NullMeasurableSet.iUnion fun hq ↦ ?_
    rw [closedBall_eq_iInter_dense (TopologicalSpace.denseSeq H k) (q : ℝ) hq.1.le,
      preimage_iInter]
    refine NullMeasurableSet.iInter fun m ↦ ?_
    have hset : f ⁻¹' {y : H | ⟪TopologicalSpace.denseSeq H m,
          y - TopologicalSpace.denseSeq H k⟫_ℝ ≤
          (q : ℝ) * ‖TopologicalSpace.denseSeq H m‖} =
        {ω : Ω | ⟪TopologicalSpace.denseSeq H m, f ω⟫_ℝ ≤
          ⟪TopologicalSpace.denseSeq H m, TopologicalSpace.denseSeq H k⟫_ℝ +
          (q : ℝ) * ‖TopologicalSpace.denseSeq H m‖} := by
      ext ω
      simp only [mem_preimage, Set.mem_ofPred_eq, inner_sub_right]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact nullMeasurableSet_le (hinner (TopologicalSpace.denseSeq H m)) aemeasurable_const
  | empty => exact MeasurableSet.empty.nullMeasurableSet
  | compl u _ ih => exact ih.compl
  | iUnion g _ ih =>
    rw [preimage_iUnion]
    exact NullMeasurableSet.iUnion ih

/-- **Stochastic Opial weak-convergence lemma**: let `C` be a nonempty closed
subset of a separable real Hilbert space `H`, and let `(x_n)` be a sequence of `H`-valued
random variables. Suppose that for every `p ∈ C`, `(‖x_{n+1} - p‖)` converges almost surely,
and that almost surely every weak sequential cluster point of `(x_n)` lies in `C`. Then `(x_n)`
converges weakly almost surely to a `C`-valued measurable random variable `xStar : Ω → H`. -/
theorem stochastic_opial_weak_tendsto [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {C : Set H} (hC_ne : C.Nonempty)
    {x : ℕ → Ω → H} (hx_meas : ∀ n, Measurable (x n))
    (hnorm : ∀ p ∈ C, ∀ᵐ ω ∂P, ∃ r : ℝ, Tendsto (fun n ↦ ‖x (n + 1) ω - p‖) atTop (𝓝 r))
    (hcluster : ∀ᵐ ω ∂P, ∀ (y : H) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k) ω)) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ C) :
    ∃ xStar : Ω → H, Measurable xStar ∧ (∀ᵐ ω ∂P, xStar ω ∈ C) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ toWeakSpace ℝ H (x n ω)) atTop (𝓝 (toWeakSpace ℝ H (xStar ω))) := by
  have hsc : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hneC : Nonempty C := hC_ne.to_subtype
  obtain ⟨D_sub, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense C
  let D : Set H := Subtype.val '' D_sub
  have hD_cnt' : D.Countable := hD_cnt.image Subtype.val
  have hD_sub : D ⊆ C := Subtype.coe_image_subset C D_sub
  have hnorm_D : ∀ᵐ ω ∂P, ∀ d ∈ D, ∃ r : ℝ, Tendsto (fun n ↦ ‖x (n + 1) ω - d‖) atTop (𝓝 r) :=
    (ae_ball_iff hD_cnt').2 fun d hd ↦ hnorm d (hD_sub hd)
  obtain ⟨p₀, hp₀⟩ := hC_ne
  let P_conv : Ω → Prop := fun ω ↦
    ∃ y ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (x n ω)) atTop (𝓝 (toWeakSpace ℝ H y))
  have hae_conv : ∀ᵐ ω ∂P, P_conv ω := by
    filter_upwards [hnorm_D, hcluster] with ω hω_D hω_cl
    refine det_opial_weak_tendsto ⟨p₀, hp₀⟩ (fun p hp ↦ ?_) hω_cl
    have hcauchy : CauchySeq (fun n ↦ ‖x (n + 1) ω - p‖) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hp_mem : (⟨p, hp⟩ : C) ∈ closure D_sub := by
        rw [hD_dense.closure_eq]
        exact mem_univ _
      rw [Metric.mem_closure_iff] at hp_mem
      obtain ⟨⟨d, hd_C⟩, hd_mem, hd_dist⟩ := hp_mem (ε / 3) (by linarith)
      obtain ⟨r, hr⟩ := hω_D d ⟨⟨d, hd_C⟩, hd_mem, rfl⟩
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hr.cauchySeq (ε / 3) (by linarith)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h0 : dist ‖x (m + 1) ω - d‖ ‖x (n + 1) ω - d‖ < ε / 3 := hN m hm n hn
      have h1 : dist ‖x (m + 1) ω - p‖ ‖x (m + 1) ω - d‖ < ε / 3 := by
        rw [Real.dist_eq]
        calc |‖x (m + 1) ω - p‖ - ‖x (m + 1) ω - d‖|
            ≤ ‖(x (m + 1) ω - p) - (x (m + 1) ω - d)‖ := abs_norm_sub_norm_le _ _
          _ = ‖d - p‖ := by congr 1; abel
          _ = dist p d := (dist_eq_norm_sub' p d).symm
          _ < ε / 3 := hd_dist
      have h2 : dist ‖x (n + 1) ω - d‖ ‖x (n + 1) ω - p‖ < ε / 3 := by
        rw [dist_comm, Real.dist_eq]
        calc |‖x (n + 1) ω - p‖ - ‖x (n + 1) ω - d‖|
            ≤ ‖(x (n + 1) ω - p) - (x (n + 1) ω - d)‖ := abs_norm_sub_norm_le _ _
          _ = ‖d - p‖ := by congr 1; abel
          _ = dist p d := (dist_eq_norm_sub' p d).symm
          _ < ε / 3 := hd_dist
      calc dist ‖x (m + 1) ω - p‖ ‖x (n + 1) ω - p‖
          ≤ dist ‖x (m + 1) ω - p‖ ‖x (m + 1) ω - d‖ +
              dist ‖x (m + 1) ω - d‖ ‖x (n + 1) ω - d‖ +
              dist ‖x (n + 1) ω - d‖ ‖x (n + 1) ω - p‖ := dist_triangle4 _ _ _ _
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h0) h2
        _ = ε := by ring
    obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨r, ?_⟩
    exact (tendsto_add_atTop_iff_nat (f := fun n ↦ ‖x n ω - p‖) 1).1 hr
  classical
  let rawStar : Ω → H := fun ω ↦ if h : P_conv ω then h.choose else p₀
  have hraw_mem : ∀ᵐ ω ∂P, rawStar ω ∈ C := by
    filter_upwards [hae_conv] with ω hω
    simp only [rawStar, hω, ↓reduceDIte]
    exact hω.choose_spec.1
  have hraw_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n ω)) atTop (𝓝 (toWeakSpace ℝ H (rawStar ω))) := by
    filter_upwards [hae_conv] with ω hω
    simp only [rawStar, hω, ↓reduceDIte]
    exact hω.choose_spec.2
  have hae_meas : AEMeasurable rawStar P := by
    refine aemeasurable_of_forall_inner_aemeasurable fun z ↦ ?_
    have hmeas_lim :
        Measurable (fun ω ↦ (liminf (fun n ↦ (⟪z, x n ω⟫_ℝ : EReal)) atTop).toReal) := by
      refine Measurable.comp measurable_ereal_toReal (Measurable.liminf fun n ↦ ?_)
      exact measurable_coe_real_ereal.comp ((innerSL ℝ z).continuous.measurable.comp (hx_meas n))
    refine hmeas_lim.aemeasurable.congr ?_
    filter_upwards [hraw_tendsto] with ω hω
    have heval : Continuous (fun w : WeakSpace ℝ H ↦
        (topDualPairing ℝ H).flip w (innerSL ℝ z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ z)
    have hlim : Tendsto (fun n ↦ ⟪z, x n ω⟫_ℝ) atTop (𝓝 ⟪z, rawStar ω⟫_ℝ) :=
      (heval.tendsto (toWeakSpace ℝ H (rawStar ω))).comp hω
    have hlim_ereal : Tendsto (fun n ↦ (⟪z, x n ω⟫_ℝ : EReal)) atTop
        (𝓝 (⟪z, rawStar ω⟫_ℝ : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).tendsto _ |>.comp hlim
    rw [hlim_ereal.liminf_eq, EReal.toReal_coe]
  refine ⟨hae_meas.mk rawStar, hae_meas.measurable_mk, ?_, ?_⟩
  · filter_upwards [hraw_mem, hae_meas.ae_eq_mk] with ω hmem heq
    rwa [← heq]
  · filter_upwards [hraw_tendsto, hae_meas.ae_eq_mk] with ω hlim heq
    rwa [← heq]

end StochasticOpial

end Papers.arxiv_2202_09759
