module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02078.PiecewiseConvergence

/-!
# Counterexamples for Piecewise-Constant Optimum Approximation (`lem::PC_OptimumConvergence`)

Counterexamples showing that the literal statement of Lemma 5.5
(`\label{lem::PC_OptimumConvergence}`, `arXiv:2207.02078v1`, Section 5.3, lines 544–552) fails
under the stated assumptions alone whenever either `θ`-Lipschitzness of an optimal selection `x*`
or Euclidean cell-length control (`maxCellLength P`) is omitted:

1. `not_pc_optimumConvergence_discontinuous`: under the uniform Lebesgue probability measure on
   `[0, 1]` (where `maxCellMeasure ν P = maxCellLength P`) and convex `1`-Lipschitz
   `f(u, θ) = |u - 1_{θ ≥ 1/2}|`, odd-cell uniform partitions suffer `L^2(ν)` error `Ω(√μ) ≫ O(μ)`.
2. `not_pc_optimumConvergence_measure_only`: even for `f(u, θ) = |u - θ|` whose exact optimum
   `x*(θ) = θ` is `1`-Lipschitz, bounding only `maxCellMeasure π P ≤ μ` without `maxCellLength P`
   leaves `L^2(π)` error `Ω(√μ) ≫ O(μ)`.
3. `not_pc_expectedObj_gap_without_xStar_lip`: without `θ`-regularity of `x*`, even with
   `maxCellMeasure π P = maxCellLength P ≤ δ`, the expected-objective gap
   `optVal(Ω ∩ V_P) - optVal(Ω)` can remain `≥ 1 / 2` for arbitrarily small `δ > 0`.

## Main declarations

- `Papers.arxiv_2207_02078.not_pc_optimumConvergence_discontinuous`
- `Papers.arxiv_2207_02078.not_pc_optimumConvergence_measure_only`
- `Papers.arxiv_2207_02078.not_pc_expectedObj_gap_without_xStar_lip`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 5.3 (`\label{lem::PC_OptimumConvergence}`, lines 544–552):
  `not_pc_optimumConvergence_discontinuous`, `not_pc_optimumConvergence_measure_only`,
  `not_pc_expectedObj_gap_without_xStar_lip`.

## Formalization Notes

- Section 5.3 (`\label{lem::PC_OptimumConvergence}`, lines 544–552): literally assumes only bounded
  subdifferentials `M`, `L`-Lipschitzness in `x` on a bounded domain, and maximum cell
  `π`-measure `μ`. Both `M`-Lipschitzness of `x*(θ)` in `θ` and `maxCellLength P ≤ δ` are
  required to recover the `O(δ)` bounds proved in
  `optVal_piecewiseConstSubspace_sub_le_of_lipschitz` and
  `pc_overall_conv_expectedObj_of_maxCellLength`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_02078

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

section OptimumConvergenceCounterexamples

private lemma convexOn_abs_sub (c : ℝ) : ConvexOn ℝ Set.univ fun u : ℝ ↦ |u - c| := by
  simp only [ConvexOn, convex_univ, true_and]
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by linear_combination c * hab
  rw [hlin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma abs_le_one_of_mem_subdiff_abs_sub (c u g : ℝ)
    (hg : g ∈ subdiff (fun u' : ℝ ↦ |u' - c|) u) : |g| ≤ 1 := by
  have h1 := mem_subdiff_iff.mp hg (u + 1)
  have h2 := mem_subdiff_iff.mp hg (u - 1)
  simp only [RCLike.inner_apply, conj_trivial] at h1 h2
  have ha1 : |u + 1 - c| - |u - c| ≤ 1 := by
    have htr : |(u - c) + 1| ≤ |u - c| + |1| := abs_add_le (u - c) 1
    simpa [add_sub_right_comm] using sub_le_iff_le_add'.mpr htr
  have ha2 : |u - 1 - c| - |u - c| ≤ 1 := by
    have htr : |(u - c) + (-1)| ≤ |u - c| + |(-1 : ℝ)| := abs_add_le (u - c) (-1)
    have heq : (u - c) + (-1) = u - 1 - c := by ring
    rw [heq, abs_neg, abs_one] at htr
    exact sub_le_iff_le_add'.mpr htr
  rw [abs_le]; constructor <;> linarith

private lemma eq_of_ae_restrict_dirac_le {μ : Measure ℝ} {S : Set ℝ} {a c : ℝ} {x : ℝ → ℝ}
    (haS : a ∈ S) (hμa : 0 < μ {a}) (hx : ∀ᵐ θ ∂(μ.restrict S), x θ = c) : x a = c := by
  by_contra hne
  have hle : (μ.restrict S) {a} ≤ (μ.restrict S) {θ | ¬ x θ = c} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [ae_iff.mp hx, Measure.restrict_apply (measurableSet_singleton a),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr haS)] at hle
  exact absurd (hle.trans_lt' hμa) (lt_irrefl 0)

private def uniformPartition (n : ℕ) : IntervalPartition 0 1 n where
  pts i := ((i : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)
  mono i j hij := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  mem_Icc i := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine ⟨by positivity, (div_le_one hpos).mpr ?_⟩
    exact_mod_cast (Nat.succ_le_of_lt i.isLt).trans (Nat.le_succ n)

private lemma boundaryPt_uniformPartition (n : ℕ) (j : Fin (n + 2)) :
    boundaryPt (uniformPartition n) j = (j : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  induction j using Fin.cases with
  | zero => simp [boundaryPt_zero]
  | succ j' =>
    induction j' using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, boundaryPt_last]
      push_cast [Fin.val_last]
      rw [div_self (by positivity : ((n : ℝ) + 1) ≠ 0)]
    | cast i =>
      simp [boundaryPt_castSucc_succ, uniformPartition]

private lemma maxCellLength_uniformPartition (n : ℕ) :
    maxCellLength (uniformPartition n) = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hcell : ∀ i : Fin (n + 1),
      cellLength (uniformPartition n) i = 1 / ((n + 1 : ℕ) : ℝ) := fun i ↦ by
    rw [cellLength_def, boundaryPt_uniformPartition, boundaryPt_uniformPartition]
    push_cast [Fin.val_castSucc, Fin.val_succ]
    ring
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hcell i).le) ?_
  exact (hcell 0).symm.le.trans (cellLength_le_maxCellLength (uniformPartition n) 0)

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add_measure
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_measure_fin {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum := integrable_finset_sum_measure s μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self _ _)) hsum,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma le_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {j : ι} (hj : j ∈ s) :
    μ j ≤ ∑ i ∈ s, μ i := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hj (Finset.notMem_empty j)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact Measure.le_add_right le_rfl
    · exact (ih hjs).trans (Measure.le_add_left le_rfl)

/-- **Counterexample to literal Lemma 5.5 (`lem::PC_OptimumConvergence`) via discontinuous `x*`**:
under the uniform probability measure `ν = volume.restrict [0, 1]`, `K_pt = [0, 1]`, and the
convex `1`-Lipschitz objective `f(u, θ) = |u - (if θ < 1/2 then 0 else 1)|` (having subgradient
bound `M = 1`), odd-cell uniform partitions `P` have `maxCellMeasure ν P = maxCellLength P = μ`
yet every piecewise-constant `x ∈ V_P` suffers `L^2(ν)` objective error
`≥ 1 / (2 * √(n + 1)) = Ω(√μ) ≫ O(μ)`. -/
theorem not_pc_optimumConvergence_discontinuous :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let K_pt : Set ℝ := Set.Icc (0 : ℝ) 1
    let Ω : Set (Lp ℝ 2 ν) := {x | ∀ᵐ θ ∂ν, x θ ∈ K_pt}
    let f : ℝ → ℝ → ℝ := fun u θ ↦ |u - if θ < (1 / 2 : ℝ) then 0 else 1|
    let fStar : ℝ → ℝ := fun _ ↦ 0
    IsProbabilityMeasure ν ∧
      ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ θ : ℝ, ConvexOn ℝ Set.univ (fun u ↦ f u θ)) ∧
      (∀ θ u v : ℝ, |f u θ - f v θ| ≤ 1 * |u - v|) ∧
      IsL2Lipschitz ν f 1 ∧
      (∀ θ u g : ℝ, g ∈ subdiff (fun u' ↦ f u' θ) u → |g| ≤ 1) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (∀ u ∈ K_pt, fStar θ ≤ f u θ) ∧ (∃ u ∈ K_pt, f u θ = fStar θ)) ∧
      optVal (expectedObj ν f) Ω = 0 ∧
      (∀ C : ℝ, ∃ (n : ℕ) (P : IntervalPartition 0 1 n),
        0 < maxCellMeasure ν P ∧
        maxCellMeasure ν P = 1 / ((n + 1 : ℕ) : ℝ) ∧
        maxCellLength P = maxCellMeasure ν P ∧
        (truncConstraint Ω (piecewiseConstSubspace ν P ℝ)).Nonempty ∧
        ∀ x ∈ piecewiseConstSubspace ν P ℝ,
          1 / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
            Real.sqrt (∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂ν) ∧
          C * maxCellMeasure ν P <
            Real.sqrt (∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂ν)) := by
  intro ν K_pt Ω f fStar
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hconv : ∀ θ : ℝ, ConvexOn ℝ Set.univ (fun u ↦ f u θ) :=
    fun θ ↦ convexOn_abs_sub _
  have hlip_pt : ∀ θ u v : ℝ, |f u θ - f v θ| ≤ 1 * |u - v| := fun θ u v ↦ by
    simpa [f, one_mul, sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub (u - if θ < (1 / 2 : ℝ) then (0 : ℝ) else 1)
        (v - if θ < (1 / 2 : ℝ) then (0 : ℝ) else 1)
  have hint : ∀ x : Lp ℝ 2 ν, Integrable (fun θ ↦ f (x θ) θ) ν := fun x ↦ by
    have hmeas : AEStronglyMeasurable (fun θ ↦ f (x θ) θ) ν :=
      continuous_abs.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable x).sub
        ((Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const).aestronglyMeasurable))
    refine (((Lp.memLp x).integrable one_le_two).norm.add (integrable_const (1 : ℝ))).mono'
      hmeas (Eventually.of_forall fun θ ↦ ?_)
    have hbd : |if θ < (1 / 2 : ℝ) then (0 : ℝ) else 1| ≤ 1 := by split_ifs <;> norm_num
    dsimp only [f]
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    exact (abs_sub (x θ) _).trans (add_le_add le_rfl hbd)
  have hlip : IsL2Lipschitz ν f 1 :=
    isL2Lipschitz_of_lipOn_Icc ν hsupp zero_le_one (fun θ _ u v ↦ hlip_pt θ u v) hint
  have hsub_bd : ∀ θ u g : ℝ, g ∈ subdiff (fun u' ↦ f u' θ) u → |g| ≤ 1 :=
    fun θ u g hg ↦ abs_le_one_of_mem_subdiff_abs_sub _ u g hg
  have hmin_pt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ u ∈ K_pt, fStar θ ≤ f u θ) ∧ (∃ u ∈ K_pt, f u θ = fStar θ) := fun θ _ ↦ by
    refine ⟨fun u _ ↦ abs_nonneg _, if θ < (1 / 2 : ℝ) then 0 else 1, ?_, by simp [f, fStar]⟩
    split_ifs <;> norm_num [K_pt]
  have hopt_val : optVal (expectedObj ν f) Ω = 0 := by
    let xStar : ℝ → ℝ := fun θ ↦ if θ < (1 / 2 : ℝ) then 0 else 1
    have hxStar_meas : Measurable xStar :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    have hxStar_mem : MemLp xStar 2 ν :=
      MemLp.of_bound hxStar_meas.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
        dsimp [xStar]; split_ifs <;> simp)
    let xStar_lp : Lp ℝ 2 ν := hxStar_mem.toLp xStar
    have hxStar_Ω : xStar_lp ∈ Ω := by
      filter_upwards [hxStar_mem.coeFn_toLp] with θ hθ
      rw [hθ]; dsimp [xStar]; split_ifs <;> norm_num [K_pt]
    have hxStar_exp : expectedObj ν f xStar_lp = 0 := by
      rw [expectedObj_def]
      have hae : (fun θ ↦ f (xStar_lp θ) θ) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hxStar_mem.coeFn_toLp] with θ hθ
        rw [hθ]; simp [f, xStar]
      rw [integral_congr_ae hae, integral_zero]
    have hnonneg : ∀ y : Lp ℝ 2 ν, 0 ≤ expectedObj ν f y :=
      fun y ↦ integral_nonneg fun θ ↦ abs_nonneg _
    exact le_antisymm (optVal_le_of_mem ⟨0, forall_mem_image.mpr fun y _ ↦ hnonneg y⟩
      hxStar_Ω |>.trans_eq hxStar_exp) (le_csInf ⟨_, mem_image_of_mem _ hxStar_Ω⟩
        (forall_mem_image.mpr fun y _ ↦ hnonneg y))
  refine ⟨hν_prob, hsupp, hconv, hlip_pt, hlip, hsub_bd, hmin_pt, hopt_val, fun C ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * max C (0 : ℝ)) ^ 2)
  let k : ℕ := m
  let n : ℕ := 2 * k
  let P : IntervalPartition 0 1 n := uniformPartition n
  have hmax_len : maxCellLength P = 1 / ((n + 1 : ℕ) : ℝ) := maxCellLength_uniformPartition n
  have hmax_eq : maxCellLength P = maxCellMeasure ν P := maxCellLength_eq_maxCellMeasure_unit P
  have hmax_meas : maxCellMeasure ν P = 1 / ((n + 1 : ℕ) : ℝ) := hmax_eq.symm.trans hmax_len
  have hmax_pos : 0 < maxCellMeasure ν P := by rw [hmax_meas]; positivity
  have hne : (truncConstraint Ω (piecewiseConstSubspace ν P ℝ)).Nonempty := by
    refine ⟨0, mem_truncConstraint_iff.mpr ⟨?_, (piecewiseConstSubspace ν P ℝ).zero_mem⟩⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with θ hθ
    rw [hθ]; norm_num [K_pt]
  refine ⟨n, P, hmax_pos, hmax_meas, hmax_eq, hne, fun x hx ↦ ?_⟩
  let i₀ : Fin (n + 1) := ⟨k, by omega⟩
  obtain ⟨c, hc⟩ := hx i₀
  let L : ℝ := boundaryPt P i₀.castSucc
  let R : ℝ := boundaryPt P i₀.succ
  have hden_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) := by positivity
  have hL_eq : L = (k : ℝ) / (2 * (k : ℝ) + 1) := by
    dsimp [L, P, i₀]
    rw [boundaryPt_uniformPartition]
    push_cast [Fin.val_castSucc, n]
    ring
  have hR_eq : R = ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    dsimp [R, P, i₀]
    rw [boundaryPt_uniformPartition]
    push_cast [Fin.val_succ, n]
    ring
  have hL_lt : L < 1 / 2 := by
    rw [hL_eq, div_lt_div_iff₀ hden_pos two_pos]; linarith
  have hlt_R : 1 / 2 < R := by
    rw [hR_eq, div_lt_div_iff₀ two_pos hden_pos]; linarith
  have h0_le_L : 0 ≤ L := by rw [hL_eq]; positivity
  have hR_le_1 : R ≤ 1 := by
    rw [hR_eq, div_le_one hden_pos]; linarith
  let S₁ : Set ℝ := Set.Ioo L (1 / 2)
  let S₂ : Set ℝ := Set.Ioo (1 / 2) R
  have hS₁_sub : S₁ ⊆ Set.Ioo L R := Set.Ioo_subset_Ioo_right hlt_R.le
  have hS₂_sub : S₂ ⊆ Set.Ioo L R := Set.Ioo_subset_Ioo_left hL_lt.le
  have hS₁_Icc : S₁ ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨h0_le_L.trans ht.1.le, ht.2.le.trans (by linarith)⟩
  have hS₂_Icc : S₂ ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨(by linarith : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2.le.trans hR_le_1⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hsq_int : Integrable (fun θ ↦ (f (x θ) θ - fStar θ) ^ 2) ν := by
    have hmeas : AEStronglyMeasurable (fun θ ↦ (f (x θ) θ - fStar θ) ^ 2) ν :=
      ((hint x).aestronglyMeasurable.sub stronglyMeasurable_const.aestronglyMeasurable).pow 2
    have h2 : Integrable (fun θ ↦ 2 * ‖x θ‖ ^ 2 + 2) ν :=
      (((L2.integrable_inner (𝕜 := ℝ) x x).congr
        (Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq (x θ))).const_mul 2).add
        (integrable_const 2)
    refine h2.mono' hmeas (Eventually.of_forall fun θ ↦ ?_)
    have hbd : |if θ < (1 / 2 : ℝ) then (0 : ℝ) else 1| ≤ 1 := by split_ifs <;> norm_num
    have h1 : |f (x θ) θ - fStar θ| ≤ |x θ| + 1 := by
      dsimp only [f, fStar]; rw [sub_zero, abs_abs]
      exact (abs_sub (x θ) _).trans (add_le_add le_rfl hbd)
    rw [Real.norm_eq_abs, abs_pow]
    have hsq1 : |f (x θ) θ - fStar θ| ^ 2 ≤ (|x θ| + 1) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (|x θ| - 1), Real.norm_eq_abs (x θ)]
  have hint_S₁ : ∫ θ in S₁, (f (x θ) θ - fStar θ) ^ 2 ∂ν =
      c ^ 2 * (1 / (2 * (2 * (k : ℝ) + 1))) := by
    have hae1 : ∀ᵐ θ ∂(ν.restrict S₁), (f (x θ) θ - fStar θ) ^ 2 = c ^ 2 := by
      have hx1 : ∀ᵐ θ ∂(ν.restrict S₁), x θ = c :=
        ae_restrict_of_ae_restrict_of_subset hS₁_sub hc
      filter_upwards [hx1, ae_restrict_mem measurableSet_Ioo] with θ hθx hθmem
      rw [hθx]; dsimp only [f, fStar]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hθmem.2 h, sub_zero, sub_zero, sq_abs]
    have hmeas_S₁ : ν.real S₁ = 1 / (2 * (2 * (k : ℝ) + 1)) := by
      rw [Measure.real, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr hS₁_Icc, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hL_lt.le), hL_eq]
      field_simp [hden_pos.ne']; ring
    rw [integral_congr_ae hae1, setIntegral_const, smul_eq_mul, hmeas_S₁, mul_comm]
  have hint_S₂ : ∫ θ in S₂, (f (x θ) θ - fStar θ) ^ 2 ∂ν =
      (c - 1) ^ 2 * (1 / (2 * (2 * (k : ℝ) + 1))) := by
    have hae2 : ∀ᵐ θ ∂(ν.restrict S₂), (f (x θ) θ - fStar θ) ^ 2 = (c - 1) ^ 2 := by
      have hx2 : ∀ᵐ θ ∂(ν.restrict S₂), x θ = c :=
        ae_restrict_of_ae_restrict_of_subset hS₂_sub hc
      filter_upwards [hx2, ae_restrict_mem measurableSet_Ioo] with θ hθx hθmem
      rw [hθx]; dsimp only [f, fStar]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθmem.1.le), sub_zero, sq_abs]
    have hmeas_S₂ : ν.real S₂ = 1 / (2 * (2 * (k : ℝ) + 1)) := by
      rw [Measure.real, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr hS₂_Icc, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt_R.le), hR_eq]
      field_simp [hden_pos.ne']; ring
    rw [integral_congr_ae hae2, setIntegral_const, smul_eq_mul, hmeas_S₂, mul_comm]
  have hunion_int : ∫ θ in S₁ ∪ S₂, (f (x θ) θ - fStar θ) ^ 2 ∂ν =
      (c ^ 2 + (c - 1) ^ 2) * (1 / (2 * (2 * (k : ℝ) + 1))) := by
    rw [setIntegral_union hdisj measurableSet_Ioo hsq_int.integrableOn hsq_int.integrableOn,
      hint_S₁, hint_S₂]
    ring
  have hlower_sq : 1 / (4 * ((n + 1 : ℕ) : ℝ)) ≤
      ∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂ν := by
    have hmono := setIntegral_mono_set hsq_int.integrableOn
      (Eventually.of_forall fun θ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.union_subset hS₁_Icc hS₂_Icc) : S₁ ∪ S₂ ≤ᵐ[ν] Set.Icc (0 : ℝ) 1)
    rw [hunion_int] at hmono
    have hquad : (1 / 2 : ℝ) ≤ c ^ 2 + (c - 1) ^ 2 := by nlinarith [sq_nonneg (2 * c - 1)]
    have hfrac : 1 / (4 * ((n + 1 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * (1 / (2 * (2 * (k : ℝ) + 1))) := by
      rw [show ((n + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 by push_cast [n]; ring]
      field_simp [hden_pos.ne']; ring
    calc 1 / (4 * ((n + 1 : ℕ) : ℝ))
        = (1 / 2 : ℝ) * (1 / (2 * (2 * (k : ℝ) + 1))) := hfrac
      _ ≤ (c ^ 2 + (c - 1) ^ 2) * (1 / (2 * (2 * (k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
      _ ≤ _ := hmono
  have hsqrt_ge : 1 / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      Real.sqrt (∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂ν) := by
    have h1 : (1 / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ))) ^ 2 = 1 / (4 * ((n + 1 : ℕ) : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    calc 1 / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ))
        = Real.sqrt (1 / (4 * ((n + 1 : ℕ) : ℝ))) := by
            rw [← h1, Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.sqrt_le_sqrt hlower_sq
  refine ⟨hsqrt_ge, ?_⟩
  have hn_gt : (2 * max C 0) ^ 2 < ((n + 1 : ℕ) : ℝ) := by
    have hkm : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 2 * k + 1)
    exact hm.trans_le hkm
  have hsqrt_gt : 2 * max C 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * max C 0)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  have hlt_frac : max C 0 / ((n + 1 : ℕ) : ℝ) <
      1 / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq_pos : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_lt_div_iff₀ hn_pos (by positivity)]
    have hsq_self : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith [le_max_right C 0]
  have hC_le : C * maxCellMeasure ν P ≤ max C 0 / ((n + 1 : ℕ) : ℝ) := by
    rw [hmax_meas, mul_one_div]
    exact div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)
  exact (hC_le.trans_lt hlt_frac).trans_le hsqrt_ge

/-- **Counterexample to literal Lemma 5.5 (`lem::PC_OptimumConvergence`) without cell-length
control**: even for the smooth-selection objective `f(u, θ) = |u - θ|` whose exact optimum
`x*(θ) = θ` is `1`-Lipschitz everywhere on `[0, 1]`, bounding only `maxCellMeasure π P ≤ μ` (and
not `maxCellLength P`) leaves `L^2(π)` error `≥ 1 / (4 * √(n + 1)) = Ω(√μ) ≫ O(μ)` for every
piecewise-constant decision `x ∈ V_P`. -/
theorem not_pc_optimumConvergence_measure_only :
    let K_pt : Set ℝ := Set.Icc (0 : ℝ) 1
    let f : ℝ → ℝ → ℝ := fun u θ ↦ |u - θ|
    let xStar : ℝ → ℝ := id
    let fStar : ℝ → ℝ := fun _ ↦ 0
    (∀ θ : ℝ, ConvexOn ℝ Set.univ (fun u ↦ f u θ)) ∧
      (∀ θ u v : ℝ, |f u θ - f v θ| ≤ 1 * |u - v|) ∧
      (∀ θ u g : ℝ, g ∈ subdiff (fun u' ↦ f u' θ) u → |g| ≤ 1) ∧
      (∀ θ₁ θ₂ : ℝ, |xStar θ₁ - xStar θ₂| ≤ 1 * |θ₁ - θ₂|) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        xStar θ ∈ K_pt ∧ (∀ u ∈ K_pt, fStar θ ≤ f u θ) ∧ f (xStar θ) θ = fStar θ) ∧
      (∀ C : ℝ, ∃ (π : Measure ℝ) (_ : IsProbabilityMeasure π)
        (n : ℕ) (P : IntervalPartition 0 1 n),
        π (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        IsL2Lipschitz π f 1 ∧
        optVal (expectedObj π f) {x | ∀ᵐ θ ∂π, x θ ∈ K_pt} = 0 ∧
        0 < maxCellMeasure π P ∧
        maxCellMeasure π P = 1 / ((n + 1 : ℕ) : ℝ) ∧
        (truncConstraint {x : Lp ℝ 2 π | ∀ᵐ θ ∂π, x θ ∈ K_pt}
          (piecewiseConstSubspace π P ℝ)).Nonempty ∧
        ∀ x ∈ piecewiseConstSubspace π P ℝ,
          1 / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
            Real.sqrt (∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂π) ∧
          C * maxCellMeasure π P <
            Real.sqrt (∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂π)) := by
  classical
  intro K_pt f xStar fStar
  refine ⟨fun θ ↦ convexOn_abs_sub θ, fun θ u v ↦ ?_, fun θ u g hg ↦ ?_, fun θ₁ θ₂ ↦ ?_,
    fun θ hθ ↦ ⟨hθ, fun u _ ↦ abs_nonneg _, by simp [f, xStar, fStar]⟩, fun C ↦ ?_⟩
  · simpa [f, one_mul, sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u - θ) (v - θ)
  · exact abs_le_one_of_mem_subdiff_abs_sub θ u g hg
  · simp [xStar]
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * max C (0 : ℝ)) ^ 2)
  let N : ℕ := m + 2
  let n : ℕ := m + 1
  let w : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hw_pos : 0 < w := by positivity
  let atom : Fin (m + 1) → ℝ := fun k ↦ (k : ℝ) / (4 * ((m + 1 : ℕ) : ℝ))
  let pts : Fin n → ℝ := fun k ↦ (2 * (k : ℝ) + 1) / (8 * ((m + 1 : ℕ) : ℝ))
  let P : IntervalPartition 0 1 n :=
    { pts := pts
      mono := fun i j hij ↦ by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hle : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        linarith
      mem_Icc := fun i ↦ by
        refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
        have hlt : (i : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
        linarith }
  let μAtom : Measure ℝ := ∑ k : Fin (m + 1), ENNReal.ofReal w • Measure.dirac (atom k)
  let ν₀ : Measure ℝ :=
    ENNReal.ofReal (w / 2) • Measure.dirac (3 / 8) +
      ENNReal.ofReal (w / 2) • Measure.dirac (7 / 8)
  let π : Measure ℝ := μAtom + ν₀
  have hμAtom_app : ∀ {S : Set ℝ}, MeasurableSet S → μAtom S =
      ∑ k : Fin (m + 1), if atom k ∈ S then ENNReal.ofReal w else 0 := fun {S} hS ↦ by
    dsimp [μAtom]
    rw [measure_finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    by_cases hk : atom k ∈ S <;> simp [hk]
  have hν₀_app : ∀ {S : Set ℝ}, MeasurableSet S → ν₀ S =
      (if (3 / 8 : ℝ) ∈ S then ENNReal.ofReal (w / 2) else 0) +
        (if (7 / 8 : ℝ) ∈ S then ENNReal.ofReal (w / 2) else 0) := fun {S} hS ↦ by
    dsimp [ν₀]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
    by_cases h3 : (3 / 8 : ℝ) ∈ S <;> by_cases h7 : (7 / 8 : ℝ) ∈ S <;> simp [h3, h7]
  have hπ_app : ∀ {S : Set ℝ}, MeasurableSet S → π S =
      (∑ k : Fin (m + 1), if atom k ∈ S then ENNReal.ofReal w else 0) +
        ((if (3 / 8 : ℝ) ∈ S then ENNReal.ofReal (w / 2) else 0) +
          (if (7 / 8 : ℝ) ∈ S then ENNReal.ofReal (w / 2) else 0)) := fun {S} hS ↦ by
    dsimp [π]; rw [add_apply, hμAtom_app hS, hν₀_app hS]
  have hπ_prob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    rw [hπ_app MeasurableSet.univ]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Set.mem_univ, ite_true]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum1 : ((m + 1 : ℕ) : ℝ) * w + (w / 2 + w / 2) = 1 := by
      dsimp [w, N]; push_cast; field_simp [hN_pos.ne']; ring
    rw [hsum1, ENNReal.ofReal_one]
  have hsupp : π (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hπ_app measurableSet_Icc.compl]
    have h1 : ∀ k : Fin (m + 1), atom k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      have hlt : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
      linarith
    have h3 : (3 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have h7 : (7 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    simp only [Set.mem_compl_iff, not_true_eq_false, ite_false, h1, h3, h7,
      Finset.sum_const_zero, add_zero]
  have hint : ∀ x : Lp ℝ 2 π, Integrable (fun θ ↦ f (x θ) θ) π := fun x ↦ by
    have hmeas : AEStronglyMeasurable (fun θ ↦ f (x θ) θ) π :=
      continuous_abs.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable x).sub continuous_id.aestronglyMeasurable)
    refine (((Lp.memLp x).integrable one_le_two).norm.add (integrable_const (1 : ℝ))).mono'
      hmeas ?_
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    have hθ_abs : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    dsimp only [f]
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    exact (abs_sub (x θ) θ).trans (add_le_add le_rfl hθ_abs)
  have hlip : IsL2Lipschitz π f 1 :=
    isL2Lipschitz_of_lipOn_Icc π hsupp zero_le_one
      (fun θ _ u v ↦ by simpa [f, one_mul, sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub (u - θ) (v - θ)) hint
  have hopt_val : optVal (expectedObj π f) {x | ∀ᵐ θ ∂π, x θ ∈ K_pt} = 0 := by
    let xStar0 : ℝ → ℝ := fun θ ↦ min (max θ 0) 1
    have hxStar0_cont : Continuous xStar0 := by dsimp only [xStar0]; fun_prop
    have hxStar0_mem : MemLp xStar0 2 π :=
      MemLp.of_bound hxStar0_cont.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_le]; constructor <;>
          [linarith [le_min (le_max_right θ (0 : ℝ)) zero_le_one]; exact min_le_right _ _])
    let xStar_lp : Lp ℝ 2 π := hxStar0_mem.toLp xStar0
    have hxStar_Ω : xStar_lp ∈ {x : Lp ℝ 2 π | ∀ᵐ θ ∂π, x θ ∈ K_pt} := by
      filter_upwards [hxStar0_mem.coeFn_toLp] with θ hθ
      rw [hθ]; exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
    have hxStar_exp : expectedObj π f xStar_lp = 0 := by
      rw [expectedObj_def]
      have hae : (fun θ ↦ f (xStar_lp θ) θ) =ᵐ[π] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hxStar0_mem.coeFn_toLp, ae_iff.mpr hsupp] with θ hθ hIcc
        rw [hθ]; dsimp [f, xStar0]
        rw [max_eq_left hIcc.1, min_eq_left hIcc.2, sub_self, abs_zero]
      rw [integral_congr_ae hae, integral_zero]
    have hnonneg : ∀ y : Lp ℝ 2 π, 0 ≤ expectedObj π f y :=
      fun y ↦ integral_nonneg fun θ ↦ abs_nonneg _
    exact le_antisymm
      ((optVal_le_of_mem ⟨0, forall_mem_image.mpr fun y _ ↦ hnonneg y⟩ hxStar_Ω).trans_eq
        hxStar_exp)
      (le_csInf ⟨_, mem_image_of_mem _ hxStar_Ω⟩ (forall_mem_image.mpr fun y _ ↦ hnonneg y))
  have hlast_cast : (Fin.last n).castSucc = (Fin.last m).castSucc.succ := by
    ext; simp [n]
  have hpts_last : pts (Fin.last m) < 1 / 4 := by
    dsimp [pts]; simp only [Nat.cast_add, Nat.cast_one, one_div]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hcell_last_eq : ∀ {k : Fin (m + 1)}, ¬ atom k ∈ cell P (Fin.last n) := fun {k} hk ↦ by
    rw [cell_last, hlast_cast, boundaryPt_castSucc_succ] at hk
    have hk_lt : atom k < pts (Fin.last m) := by
      rw [show atom k = (2 * (k : ℝ)) / (8 * ((m + 1 : ℕ) : ℝ)) by dsimp [atom]; ring]
      dsimp [pts]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      simp; linarith
    dsimp only [P] at hk; linarith [hk.1]
  have hcell_meas : ∀ i : Fin (n + 1), π.real (cell P i) = w := fun i ↦ by
    rw [Measure.real, hπ_app (measurableSet_cell P i)]
    induction i using Fin.lastCases with
    | last =>
      have h3_in : (3 / 8 : ℝ) ∈ cell P (Fin.last n) := by
        rw [cell_last, hlast_cast, boundaryPt_castSucc_succ]
        exact ⟨by dsimp only [P]; linarith [hpts_last], by norm_num⟩
      have h7_in : (7 / 8 : ℝ) ∈ cell P (Fin.last n) := by
        rw [cell_last, hlast_cast, boundaryPt_castSucc_succ]
        exact ⟨by dsimp only [P]; linarith [hpts_last], by norm_num⟩
      have hsum0 : (∑ k : Fin (m + 1),
          if atom k ∈ cell P (Fin.last n) then ENNReal.ofReal w else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hcell_last_eq
      rw [hsum0, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd h3_in h,
        ite_eq_left_iff.mpr fun h ↦ absurd h7_in h,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hw_add : w / 2 + w / 2 = w := by ring
      rw [hw_add, ENNReal.toReal_ofReal hw_pos.le]
    | cast j =>
      have hj_ne : j.castSucc ≠ Fin.last n := Fin.castSucc_lt_last j |>.ne
      have hbd_le : boundaryPt P j.castSucc.succ ≤ pts (Fin.last m) := by
        rw [boundaryPt_castSucc_succ]
        exact P.mono (Fin.le_last j)
      have h3_out : (3 / 8 : ℝ) ∉ cell P j.castSucc := fun h ↦ by
        rw [cell_of_ne_last P hj_ne] at h
        linarith [h.2, hbd_le, hpts_last]
      have h7_out : (7 / 8 : ℝ) ∉ cell P j.castSucc := fun h ↦ by
        rw [cell_of_ne_last P hj_ne] at h
        linarith [h.2, hbd_le, hpts_last]
      have hj_in : atom j ∈ cell P j.castSucc := by
        rw [cell_of_ne_last P hj_ne]
        refine ⟨?_, ?_⟩
        · induction j using Fin.cases with
          | zero =>
            rw [show (Fin.castSucc (0 : Fin (m + 1))).castSucc = 0 from rfl, boundaryPt_zero]
            dsimp [atom]; positivity
          | succ j0 =>
            rw [show j0.succ.castSucc.castSucc = (j0.castSucc : Fin n).castSucc.succ
                from by ext; rfl,
              boundaryPt_castSucc_succ]
            have hrat : atom j0.succ = (2 * ((j0.succ : ℕ) : ℝ)) / (8 * ((m + 1 : ℕ) : ℝ)) := by
              dsimp [atom]; ring
            rw [hrat]
            dsimp [P, pts]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            push_cast [Fin.val_succ, Fin.val_castSucc]; linarith
        · rw [boundaryPt_castSucc_succ]
          have hrat : atom j = (2 * (j : ℝ)) / (8 * ((m + 1 : ℕ) : ℝ)) := by
            dsimp [atom]; ring
          rw [hrat]
          dsimp [P, pts]
          refine div_lt_div_of_pos_right ?_ (by positivity)
          linarith
      have huniq : ∀ k : Fin (m + 1), k ≠ j → atom k ∉ cell P j.castSucc := fun k hkj hk_in ↦ by
        rw [cell_of_ne_last P hj_ne] at hk_in
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · induction j using Fin.cases with
          | zero => exact absurd hlt (Fin.not_lt_zero k)
          | succ j0 =>
            rw [show j0.succ.castSucc.castSucc = (j0.castSucc : Fin n).castSucc.succ
                from by ext; rfl,
              boundaryPt_castSucc_succ] at hk_in
            have hle1 : P.pts j0.castSucc ≤ atom k := hk_in.1
            have hrat : atom k = (2 * (k : ℝ)) / (8 * ((m + 1 : ℕ) : ℝ)) := by
              dsimp [atom]; ring
            rw [hrat] at hle1
            dsimp [P, pts] at hle1
            have hle2 := (div_le_div_iff_of_pos_right
              (by positivity : (0 : ℝ) < 8 * ((m + 1 : ℕ) : ℝ))).mp hle1
            have hk_lt_j : (k : ℝ) ≤ (j0 : ℝ) := by
              exact_mod_cast Nat.le_of_lt_succ (Fin.lt_def.mp hlt)
            linarith
        · rw [boundaryPt_castSucc_succ] at hk_in
          have hlt1 : atom k < P.pts j := hk_in.2
          have hrat : atom k = (2 * (k : ℝ)) / (8 * ((m + 1 : ℕ) : ℝ)) := by
            dsimp [atom]; ring
          rw [hrat] at hlt1
          dsimp [P, pts] at hlt1
          have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          have hlt2 := (div_lt_div_iff_of_pos_right
            (by positivity : (0 : ℝ) < 8 * ((m + 1 : ℕ) : ℝ))).mp hlt1
          linarith
      have hsum_w : (∑ k : Fin (m + 1),
          if atom k ∈ cell P j.castSucc then ENNReal.ofReal w else 0) = ENNReal.ofReal w := by
        rw [Finset.sum_eq_single j
          (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (huniq k hkj))
          (fun hj ↦ absurd (Finset.mem_univ j) hj),
          ite_eq_left_iff.mpr fun h ↦ absurd hj_in h]
      rw [hsum_w, ite_eq_right_iff.mpr fun h ↦ absurd h h3_out,
        ite_eq_right_iff.mpr fun h ↦ absurd h h7_out, add_zero, add_zero,
        ENNReal.toReal_ofReal hw_pos.le]
  have hmax_meas : maxCellMeasure π P = 1 / ((n + 1 : ℕ) : ℝ) := by
    have heq : ∀ i : Fin (n + 1), π.real (cell P i) = 1 / ((n + 1 : ℕ) : ℝ) :=
      fun i ↦ (hcell_meas i).trans (by dsimp [w, N, n])
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (heq i).le) ?_
    exact (heq 0).symm.le.trans (measureReal_cell_le_maxCellMeasure π P 0)
  have hmax_pos : 0 < maxCellMeasure π P := by rw [hmax_meas]; positivity
  have hne : (truncConstraint {x : Lp ℝ 2 π | ∀ᵐ θ ∂π, x θ ∈ K_pt}
      (piecewiseConstSubspace π P ℝ)).Nonempty := by
    refine ⟨0, mem_truncConstraint_iff.mpr ⟨?_, (piecewiseConstSubspace π P ℝ).zero_mem⟩⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 π] with θ hθ
    rw [hθ]; norm_num [K_pt]
  refine ⟨π, hπ_prob, n, P, hsupp, hlip, hopt_val, hmax_pos, hmax_meas, hne, fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := hx (Fin.last n)
  have h3_Ioo : (3 / 8 : ℝ) ∈ Set.Ioo (boundaryPt P (Fin.last n).castSucc)
      (boundaryPt P (Fin.last n).succ) := by
    rw [Fin.succ_last, boundaryPt_last, hlast_cast, boundaryPt_castSucc_succ]
    exact ⟨by dsimp only [P]; linarith [hpts_last], by norm_num⟩
  have h7_Ioo : (7 / 8 : ℝ) ∈ Set.Ioo (boundaryPt P (Fin.last n).castSucc)
      (boundaryPt P (Fin.last n).succ) := by
    rw [Fin.succ_last, boundaryPt_last, hlast_cast, boundaryPt_castSucc_succ]
    exact ⟨by dsimp only [P]; linarith [hpts_last], by norm_num⟩
  have hπ3_pos : 0 < π {(3 / 8 : ℝ)} := by
    rw [hπ_app (measurableSet_singleton _)]
    have hpos : 0 < ENNReal.ofReal (w / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_singleton _) h)]
    exact lt_of_lt_of_le hpos (le_self_add.trans le_add_self)
  have hπ7_pos : 0 < π {(7 / 8 : ℝ)} := by
    rw [hπ_app (measurableSet_singleton _)]
    have hpos : 0 < ENNReal.ofReal (w / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_singleton _) h)]
    exact lt_of_lt_of_le hpos (le_add_self.trans le_add_self)
  have hx3 : x (3 / 8) = c := eq_of_ae_restrict_dirac_le h3_Ioo hπ3_pos hc
  have hx7 : x (7 / 8) = c := eq_of_ae_restrict_dirac_le h7_Ioo hπ7_pos hc
  have hsq_int : Integrable (fun θ ↦ (f (x θ) θ - fStar θ) ^ 2) π := by
    have hmeas : AEStronglyMeasurable (fun θ ↦ (f (x θ) θ - fStar θ) ^ 2) π :=
      ((hint x).aestronglyMeasurable.sub stronglyMeasurable_const.aestronglyMeasurable).pow 2
    have h2 : Integrable (fun θ ↦ 2 * ‖x θ‖ ^ 2 + 2) π :=
      (((L2.integrable_inner (𝕜 := ℝ) x x).congr
        (Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq (x θ))).const_mul 2).add
        (integrable_const 2)
    refine h2.mono' hmeas ?_
    filter_upwards [ae_iff.mpr hsupp] with θ hIcc
    have hθ_bd : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hIcc.1], hIcc.2⟩
    have h1 : |f (x θ) θ - fStar θ| ≤ |x θ| + 1 := by
      dsimp only [f, fStar]; rw [sub_zero, abs_abs]
      exact (abs_sub (x θ) θ).trans (add_le_add le_rfl hθ_bd)
    rw [Real.norm_eq_abs, abs_pow]
    have hsq1 : |f (x θ) θ - fStar θ| ^ 2 ≤ (|x θ| + 1) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (|x θ| - 1), Real.norm_eq_abs (x θ)]
  have hν₀_le : ν₀.restrict (Set.Icc (0 : ℝ) 1) ≤ π.restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.restrict_mono Set.Subset.rfl (Measure.le_add_left le_rfl)
  have hν₀_supp : ν₀ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hν₀_app measurableSet_Icc.compl]
    have h3 : (3 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have h7 : (7 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    simp only [Set.mem_compl_iff, not_true_eq_false, ite_false, h3, h7, add_zero]
  have hν₀_fin1 : Integrable (fun θ ↦ (f (x θ) θ - fStar θ) ^ 2)
      (ENNReal.ofReal (w / 2) • Measure.dirac (3 / 8)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have hν₀_fin2 : Integrable (fun θ ↦ (f (x θ) θ - fStar θ) ^ 2)
      (ENNReal.ofReal (w / 2) • Measure.dirac (7 / 8)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have hν₀_int_val : ∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂ν₀ =
      (w / 2) * ((c - 3 / 8) ^ 2 + (c - 7 / 8) ^ 2) := by
    have hr : ν₀.restrict (Set.Icc (0 : ℝ) 1) = ν₀ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₀_supp)
    change ∫ θ, (f (x θ) θ - fStar θ) ^ 2 ∂(ν₀.restrict (Set.Icc (0 : ℝ) 1)) = _
    rw [hr, integral_add_measure hν₀_fin1 hν₀_fin2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [f, fStar, hx3, hx7, ENNReal.toReal_ofReal (by positivity : 0 ≤ w / 2), smul_eq_mul,
      sq_abs]
    ring
  have hmono : ∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂ν₀ ≤
      ∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂π :=
    integral_mono_measure hν₀_le (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int.integrableOn
  rw [hν₀_int_val] at hmono
  have hquad : (1 / 8 : ℝ) ≤ (c - 3 / 8) ^ 2 + (c - 7 / 8) ^ 2 := by
    nlinarith [sq_nonneg (2 * c - 5 / 4)]
  have hlower_sq : 1 / (16 * ((n + 1 : ℕ) : ℝ)) ≤
      ∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂π := by
    calc 1 / (16 * ((n + 1 : ℕ) : ℝ))
        = (w / 2) * (1 / 8 : ℝ) := by dsimp [w, N, n]; ring
      _ ≤ (w / 2) * ((c - 3 / 8) ^ 2 + (c - 7 / 8) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ ≤ _ := hmono
  have hsqrt_ge : 1 / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      Real.sqrt (∫ θ in Set.Icc (0 : ℝ) 1, (f (x θ) θ - fStar θ) ^ 2 ∂π) := by
    have h1 : (1 / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ))) ^ 2 = 1 / (16 * ((n + 1 : ℕ) : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    calc 1 / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ))
        = Real.sqrt (1 / (16 * ((n + 1 : ℕ) : ℝ))) := by
            rw [← h1, Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.sqrt_le_sqrt hlower_sq
  refine ⟨hsqrt_ge, ?_⟩
  have hn_gt : (4 * max C 0) ^ 2 < ((n + 1 : ℕ) : ℝ) := by
    have hmn : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ n + 1)
    exact hm.trans_le hmn
  have hsqrt_gt : 4 * max C 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * max C 0)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  have hlt_frac : max C 0 / ((n + 1 : ℕ) : ℝ) <
      1 / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq_pos : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_lt_div_iff₀ hn_pos (by positivity)]
    have hsq_self : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith [le_max_right C 0]
  have hC_le : C * maxCellMeasure π P ≤ max C 0 / ((n + 1 : ℕ) : ℝ) := by
    rw [hmax_meas, mul_one_div]
    exact div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)
  exact (hC_le.trans_lt hlt_frac).trans_le hsqrt_ge

/-- **Necessity of `θ`-Lipschitzness for the expected-objective `optVal` gap**: without assuming
regularity of `x*(θ)` in `θ`, even with `f` convex and `1`-Lipschitz in `u`, subdifferential bound
`M = 1`, `K_pt = [0, 1]`, and `maxCellMeasure π P = maxCellLength P ≤ δ`, the gap
`optVal (expectedObj π f) (Ω ∩ V_P) - optVal (expectedObj π f) Ω` can remain `≥ 1 / 2` and
hence strictly exceed `C * maxCellLength P` for any `C : ℝ` and `δ > 0`. -/
theorem not_pc_expectedObj_gap_without_xStar_lip :
    let K_pt : Set ℝ := Set.Icc (0 : ℝ) 1
    ∀ C δ : ℝ, 0 < δ →
      ∃ (π : Measure ℝ) (_ : IsProbabilityMeasure π)
        (n : ℕ) (P : IntervalPartition 0 1 n) (f : ℝ → ℝ → ℝ),
        π (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        (∀ θ : ℝ, ConvexOn ℝ Set.univ (fun u ↦ f u θ)) ∧
        (∀ θ u v : ℝ, |f u θ - f v θ| ≤ 1 * |u - v|) ∧
        IsL2Lipschitz π f 1 ∧
        (∀ θ u g : ℝ, g ∈ subdiff (fun u' ↦ f u' θ) u → |g| ≤ 1) ∧
        0 < maxCellLength P ∧
        maxCellLength P ≤ δ ∧
        maxCellMeasure π P = maxCellLength P ∧
        let Ω : Set (Lp ℝ 2 π) := {x | ∀ᵐ θ ∂π, x θ ∈ K_pt}
        (truncConstraint Ω (piecewiseConstSubspace π P ℝ)).Nonempty ∧
        optVal (expectedObj π f) Ω = 0 ∧
        1 / 2 ≤ optVal (expectedObj π f) (truncConstraint Ω (piecewiseConstSubspace π P ℝ)) ∧
        C * maxCellLength P <
          optVal (expectedObj π f) (truncConstraint Ω (piecewiseConstSubspace π P ℝ)) -
            optVal (expectedObj π f) Ω := by
  classical
  intro K_pt C δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / δ) (2 * max C (0 : ℝ)))
  let N : ℕ := m + 1
  let P : IntervalPartition 0 1 m := uniformPartition m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_gt1 : 1 / δ < (N : ℝ) :=
    (le_max_left _ _).trans_lt (hm.trans_le (by exact_mod_cast Nat.le_succ m))
  have hm_gt2 : 2 * max C 0 < (N : ℝ) :=
    (le_max_right _ _).trans_lt (hm.trans_le (by exact_mod_cast Nat.le_succ m))
  let a₀ : Fin N → ℝ := fun i ↦ (4 * (i : ℝ) + 1) / (4 * (N : ℝ))
  let a₁ : Fin N → ℝ := fun i ↦ (4 * (i : ℝ) + 3) / (4 * (N : ℝ))
  let w : ℝ := 1 / (2 * (N : ℝ))
  have hw_pos : 0 < w := by positivity
  let cellMeas : Fin N → Measure ℝ :=
    fun i ↦ ENNReal.ofReal w • Measure.dirac (a₀ i) + ENNReal.ofReal w • Measure.dirac (a₁ i)
  let π : Measure ℝ := ∑ i : Fin N, cellMeas i
  have hπ_app : ∀ {S : Set ℝ}, MeasurableSet S → π S =
      ∑ i : Fin N, ((if a₀ i ∈ S then ENNReal.ofReal w else 0) +
        (if a₁ i ∈ S then ENNReal.ofReal w else 0)) := fun {S} hS ↦ by
    dsimp [π]; rw [measure_finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [cellMeas]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
    by_cases h0 : a₀ i ∈ S <;> by_cases h1 : a₁ i ∈ S <;> simp [h0, h1]
  have ha₀_Icc : ∀ i : Fin N, a₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    have hi : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    linarith
  have ha₁_Icc : ∀ i : Fin N, a₁ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    have hi : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    linarith
  have ha₀_Ioo : ∀ i : Fin N,
      a₀ i ∈ Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ) := fun i ↦ by
    rw [boundaryPt_uniformPartition, boundaryPt_uniformPartition]
    dsimp [a₀, N]
    push_cast [Fin.val_castSucc, Fin.val_succ]
    refine ⟨(div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩ <;> nlinarith
  have ha₁_Ioo : ∀ i : Fin N,
      a₁ i ∈ Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ) := fun i ↦ by
    rw [boundaryPt_uniformPartition, boundaryPt_uniformPartition]
    dsimp [a₁, N]
    push_cast [Fin.val_castSucc, Fin.val_succ]
    refine ⟨(div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩ <;> nlinarith
  have hπ_prob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    rw [hπ_app MeasurableSet.univ]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Set.mem_univ, ite_true]
    rw [← ENNReal.ofReal_add hw_pos.le hw_pos.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h1 : (N : ℝ) * (w + w) = 1 := by dsimp [w]; field_simp [hN_pos.ne']; ring
    rw [h1, ENNReal.ofReal_one]
  have hsupp : π (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hπ_app measurableSet_Icc.compl]
    simp only [Set.mem_compl_iff, not_true_eq_false, ite_false, ha₀_Icc, ha₁_Icc, add_zero,
      Finset.sum_const_zero]
  let A : Finset ℝ := Finset.univ.image a₀
  let f : ℝ → ℝ → ℝ := fun u θ ↦ |u - if θ ∈ A then (0 : ℝ) else 1|
  have ha₀_A : ∀ i : Fin N, a₀ i ∈ A := fun i ↦ Finset.mem_image_of_mem a₀ (Finset.mem_univ i)
  have ha₁_nA : ∀ i : Fin N, a₁ i ∉ A := fun i h ↦ by
    rw [Finset.mem_image] at h
    obtain ⟨j, _, hj⟩ := h
    dsimp [a₀, a₁] at hj
    have hdiv : 4 * (j : ℝ) + 1 = 4 * (i : ℝ) + 3 :=
      (div_left_inj₀ (by positivity : (4 * (N : ℝ)) ≠ 0)).mp hj
    have hnat : 4 * (j : ℕ) + 1 = 4 * (i : ℕ) + 3 := by exact_mod_cast hdiv
    omega
  have hconv : ∀ θ : ℝ, ConvexOn ℝ Set.univ (fun u ↦ f u θ) := fun θ ↦ convexOn_abs_sub _
  have hlip_pt : ∀ θ u v : ℝ, |f u θ - f v θ| ≤ 1 * |u - v| := fun θ u v ↦ by
    simpa [f, one_mul, sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub (u - if θ ∈ A then (0 : ℝ) else 1)
        (v - if θ ∈ A then (0 : ℝ) else 1)
  have hint : ∀ x : Lp ℝ 2 π, Integrable (fun θ ↦ f (x θ) θ) π := fun x ↦ by
    have hA_meas : MeasurableSet (A : Set ℝ) := Finset.measurableSet A
    have hmeas : AEStronglyMeasurable (fun θ ↦ f (x θ) θ) π :=
      continuous_abs.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable x).sub
        ((Measurable.ite hA_meas measurable_const measurable_const).aestronglyMeasurable))
    refine (((Lp.memLp x).integrable one_le_two).norm.add (integrable_const (1 : ℝ))).mono'
      hmeas (Eventually.of_forall fun θ ↦ ?_)
    have hbd : |if θ ∈ A then (0 : ℝ) else 1| ≤ 1 := by split_ifs <;> norm_num
    dsimp only [f]
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    exact (abs_sub (x θ) _).trans (add_le_add le_rfl hbd)
  have hlip : IsL2Lipschitz π f 1 :=
    isL2Lipschitz_of_lipOn_Icc π hsupp zero_le_one (fun θ _ u v ↦ hlip_pt θ u v) hint
  have hsub_bd : ∀ θ u g : ℝ, g ∈ subdiff (fun u' ↦ f u' θ) u → |g| ≤ 1 :=
    fun θ u g hg ↦ abs_le_one_of_mem_subdiff_abs_sub _ u g hg
  have hmax_len : maxCellLength P = 1 / (N : ℝ) := maxCellLength_uniformPartition m
  have hlen_pos : 0 < maxCellLength P := by rw [hmax_len]; positivity
  have hlen_le : maxCellLength P ≤ δ := by
    rw [hmax_len, div_le_iff₀ hN_pos, mul_comm]
    exact (div_lt_iff₀ hδ).mp hm_gt1 |>.le
  have hmax_meas_eq : maxCellMeasure π P = maxCellLength P := by
    have hcell : ∀ i : Fin N, π.real (cell P i) = 1 / (N : ℝ) := fun i ↦ by
      rw [Measure.real, hπ_app (measurableSet_cell P i)]
      have hi_mem : a₀ i ∈ cell P i ∧ a₁ i ∈ cell P i :=
        ⟨Ioo_subset_cell P i (ha₀_Ioo i), Ioo_subset_cell P i (ha₁_Ioo i)⟩
      have hj_nmem : ∀ j : Fin N, j ≠ i → a₀ j ∉ cell P i ∧ a₁ j ∉ cell P i :=
        fun j hji ↦
          ⟨fun h ↦ Set.disjoint_left.mp (pairwise_disjoint_cell P zero_le_one hji)
            (Ioo_subset_cell P j (ha₀_Ioo j)) h,
           fun h ↦ Set.disjoint_left.mp (pairwise_disjoint_cell P zero_le_one hji)
            (Ioo_subset_cell P j (ha₁_Ioo j)) h⟩
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hj_nmem j hji).1,
            ite_eq_right_iff.mpr fun h ↦ absurd h (hj_nmem j hji).2, add_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        ite_eq_left_iff.mpr fun h ↦ absurd hi_mem.1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hi_mem.2 h,
        ← ENNReal.ofReal_add hw_pos.le hw_pos.le, ENNReal.toReal_ofReal (by positivity)]
      dsimp [w]; ring
    rw [maxCellLength_uniformPartition m]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hcell i).le) ?_
    exact (hcell 0).symm.le.trans (measureReal_cell_le_maxCellMeasure π P 0)
  let Ω : Set (Lp ℝ 2 π) := {x | ∀ᵐ θ ∂π, x θ ∈ K_pt}
  have hne : (truncConstraint Ω (piecewiseConstSubspace π P ℝ)).Nonempty := by
    refine ⟨0, mem_truncConstraint_iff.mpr ⟨?_, (piecewiseConstSubspace π P ℝ).zero_mem⟩⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 π] with θ hθ
    rw [hθ]; norm_num [K_pt]
  have hopt_Ω : optVal (expectedObj π f) Ω = 0 := by
    let xStar : ℝ → ℝ := fun θ ↦ if θ ∈ A then 0 else 1
    have hxStar_mem : MemLp xStar 2 π :=
      MemLp.of_bound (Measurable.ite (Finset.measurableSet A) measurable_const
        measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
          dsimp [xStar]; split_ifs <;> simp)
    let xStar_lp : Lp ℝ 2 π := hxStar_mem.toLp xStar
    have hxStar_Ω : xStar_lp ∈ Ω := by
      filter_upwards [hxStar_mem.coeFn_toLp] with θ hθ
      rw [hθ]; dsimp [xStar]; split_ifs <;> norm_num [K_pt]
    have hxStar_exp : expectedObj π f xStar_lp = 0 := by
      rw [expectedObj_def]
      have hae : (fun θ ↦ f (xStar_lp θ) θ) =ᵐ[π] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hxStar_mem.coeFn_toLp] with θ hθ
        rw [hθ]; simp [f, xStar]
      rw [integral_congr_ae hae, integral_zero]
    have hnonneg : ∀ y : Lp ℝ 2 π, 0 ≤ expectedObj π f y :=
      fun y ↦ integral_nonneg fun θ ↦ abs_nonneg _
    exact le_antisymm
      ((optVal_le_of_mem ⟨0, forall_mem_image.mpr fun y _ ↦ hnonneg y⟩ hxStar_Ω).trans_eq
        hxStar_exp)
      (le_csInf ⟨_, mem_image_of_mem _ hxStar_Ω⟩ (forall_mem_image.mpr fun y _ ↦ hnonneg y))
  have hpc_ge : ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace π P ℝ),
      (1 / 2 : ℝ) ≤ expectedObj π f x := fun x hx ↦ by
    have hxV := (mem_truncConstraint_iff.mp hx).2
    have hc_mem : ∀ i : Fin N, ∃ c : ℝ, x (a₀ i) = c ∧ x (a₁ i) = c := fun i ↦ by
      obtain ⟨c, hc⟩ := hxV i
      have hpos0 : 0 < π {a₀ i} := by
        rw [hπ_app (measurableSet_singleton _)]
        have h1 : ENNReal.ofReal w ≤
            (if a₀ i ∈ ({a₀ i} : Set ℝ) then ENNReal.ofReal w else 0) +
              (if a₁ i ∈ ({a₀ i} : Set ℝ) then ENNReal.ofReal w else 0) := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_singleton _) h]
          exact le_self_add
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw_pos)
          (h1.trans (Finset.single_le_sum (f := fun j ↦
            (if a₀ j ∈ ({a₀ i} : Set ℝ) then ENNReal.ofReal w else 0) +
              (if a₁ j ∈ ({a₀ i} : Set ℝ) then ENNReal.ofReal w else 0))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)))
      have hpos1 : 0 < π {a₁ i} := by
        rw [hπ_app (measurableSet_singleton _)]
        have h1 : ENNReal.ofReal w ≤
            (if a₀ i ∈ ({a₁ i} : Set ℝ) then ENNReal.ofReal w else 0) +
              (if a₁ i ∈ ({a₁ i} : Set ℝ) then ENNReal.ofReal w else 0) := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_singleton _) h]
          exact le_add_self
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw_pos)
          (h1.trans (Finset.single_le_sum (f := fun j ↦
            (if a₀ j ∈ ({a₁ i} : Set ℝ) then ENNReal.ofReal w else 0) +
              (if a₁ j ∈ ({a₁ i} : Set ℝ) then ENNReal.ofReal w else 0))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)))
      exact ⟨c, eq_of_ae_restrict_dirac_le (ha₀_Ioo i) hpos0 hc,
        eq_of_ae_restrict_dirac_le (ha₁_Ioo i) hpos1 hc⟩
    have hcell_int : ∀ i : Fin N, Integrable (fun θ ↦ f (x θ) θ) (cellMeas i) := fun i ↦
      (hint x).mono_measure (le_finset_sum_measure Finset.univ cellMeas (Finset.mem_univ i))
    have hi_dir0 : ∀ i : Fin N, Integrable (fun θ ↦ f (x θ) θ)
        (ENNReal.ofReal w • Measure.dirac (a₀ i)) := fun i ↦
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hi_dir1 : ∀ i : Fin N, Integrable (fun θ ↦ f (x θ) θ)
        (ENNReal.ofReal w • Measure.dirac (a₁ i)) := fun i ↦
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [expectedObj_def]
    dsimp [π]
    rw [integral_finset_sum_measure_fin Finset.univ cellMeas fun i _ ↦ hcell_int i]
    have hterm : ∀ i : Fin N, w ≤ ∫ θ, f (x θ) θ ∂(cellMeas i) := fun i ↦ by
      obtain ⟨c, h0, h1⟩ := hc_mem i
      dsimp [cellMeas]
      rw [integral_add_measure (hi_dir0 i) (hi_dir1 i), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw_pos.le]
      simp only [smul_eq_mul, f, ite_eq_left_iff.mpr fun h ↦ absurd (ha₀_A i) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (ha₁_nA i), h0, h1, sub_zero]
      have htri : (1 : ℝ) ≤ |c| + |c - 1| := by
        linarith [le_abs_self c, neg_le_abs c, le_abs_self (c - 1), neg_le_abs (c - 1)]
      nlinarith [hw_pos]
    calc (1 / 2 : ℝ) = ∑ _i : Fin N, w := by
          simp [Finset.sum_const, nsmul_eq_mul, w, hN_pos.ne']
      _ ≤ ∑ i : Fin N, ∫ θ, f (x θ) θ ∂(cellMeas i) := Finset.sum_le_sum fun i _ ↦ hterm i
  have hopt_trunc : (1 / 2 : ℝ) ≤ optVal (expectedObj π f)
      (truncConstraint Ω (piecewiseConstSubspace π P ℝ)) :=
    le_csInf (hne.image _) (forall_mem_image.mpr hpc_ge)
  have hC_lt : C * maxCellLength P < 1 / 2 := by
    rw [hmax_len, mul_one_div]
    have h1 : C / (N : ℝ) ≤ max C 0 / (N : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left C 0) hN_pos.le
    have h2 : max C 0 / (N : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hN_pos two_pos]; linarith
    exact h1.trans_lt h2
  refine ⟨π, hπ_prob, m, P, f, hsupp, hconv, hlip_pt, hlip, hsub_bd, hlen_pos, hlen_le,
    hmax_meas_eq, hne, hopt_Ω, hopt_trunc, ?_⟩
  linarith

end OptimumConvergenceCounterexamples

end Papers.arxiv_2207_02078

end
