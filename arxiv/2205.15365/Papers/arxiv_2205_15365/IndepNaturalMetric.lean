module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import Papers.arxiv_2205_15365.Distribution
public import Papers.arxiv_2205_15365.MeasureDensity
public import Papers.arxiv_2205_15365.MetricConstructions
public import Papers.arxiv_2205_15365.NaturalMetric

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous Asymptotic Distribution Criteria and Natural Metrics for Independent Sequences

Formalization of the first half of Section 7 (lines 924–994) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations and source correspondence

All items correspond to `main.tex` (Section 7, lines 924–994):
- Characterization of sequences admitting a continuous asymptotic distribution function via a
  dense set of continuity thresholds and vanishing small-interval upper asymptotic density
  (Point `\ref{cadf}`, lines 929–934):
  `exists_continuous_hasAsymptoticDistFun_iff_dense_and_tendsto`.
- Preservation of continuous asymptotic distribution functions under continuous piecewise strictly
  monotone maps on `[a, b]` (Point 29, lines 935–954):
  `exists_continuous_hasAsymptoticDistFun_comp_of_piecewiseStrictMono`.
- Dyadic interval partitions of `[a, b]`, multi-sequence dyadic decomposition systems, positive
  product densities, and natural metric construction for statistically independent sequences
  (Eqs. (`\ref{eee}`)–(`\ref{eeee}`) and Point `\ref{naturalmetric1}`, lines 956–989):
  `dyadicLeft`, `dyadicRight`, `dyadicInterval`, `indepDyadicCard`, `indepDyadicDecomp`,
  `indepDyadicDecomp_mem_asymptoticDensitySystem`, `asymptoticDensity_indepDyadicDecomp`,
  `asymptoticDensity_indepDyadicDecomp_pos`, `isDecompSystem_indepDyadicDecomp`,
  `indepSeqMetric`, `isNaturalMetric_indepSeqMetric`, `uniformContinuous_indepSeqMetric`,
  `isJointlyNaturallyContinuousFamily_of_statisticallyIndependent_of_injective_zero`,
  `isJointlyNaturallyContinuousFamily_of_statisticallyIndependent`.
- Measure-theoretic independence of the continuous extensions $\tilde{v}_k$ of statistically
  independent sequences under any natural measure (Point 31, lines 990–994):
  `iIndepFun_seqExt_of_statisticallyIndependent`, `iIndepFun_seqExt_indepSeqMetric`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2205_15365

/-! ### Point `\ref{cadf}`: Dense-Threshold Criterion for Continuous Asymptotic Distribution -/

private lemma mem_asymptoticDensitySystem_of_upperAsymptoticDensity_eq_zero {A : Set ℕ+}
    (h0 : upperAsymptoticDensity A = 0) :
    A ∈ asymptoticDensitySystem ∧ asymptoticDensity A = 0 :=
  ⟨(mem_asymptoticDensitySystem_iff_add_le_one A).mpr
    (by linarith [upperAsymptoticDensity_le_one Aᶜ]), by rw [asymptoticDensity_def, h0]⟩

private lemma mem_asymptoticDensitySystem_of_sandwich {A B C : Set ℕ+}
    (hA : A ∈ asymptoticDensitySystem) (hC : C ∈ asymptoticDensitySystem)
    (hAB : A ⊆ B) (hBC : B ⊆ C) (hEq : asymptoticDensity A = asymptoticDensity C) :
    B ∈ asymptoticDensitySystem ∧ asymptoticDensity B = asymptoticDensity A := by
  have hmem : B ∈ asymptoticDensitySystem :=
    (isDensityOn_asymptoticDensitySystem.mem_iff_approx B).mpr fun ε hε ↦
      ⟨A, hA, C, hC, hAB, hBC, by linarith⟩
  refine ⟨hmem, le_antisymm ?_ (upperAsymptoticDensity_mono hAB)⟩
  rw [hEq]; exact upperAsymptoticDensity_mono hBC

/-- Point `\ref{cadf}`: Given a dense subset `S ⊆ ℝ`, a bounded sequence `v : ℕ+ → ℝ` has a
continuous asymptotic distribution function if and only if `v ⁻¹' (-∞, x)` belongs to
`asymptoticDensitySystem` for every `x ∈ S` and
`lim_{η → 0⁺} d̄(v ⁻¹' (a - η, a + η)) = 0` for every `a : ℝ`. -/
theorem exists_continuous_hasAsymptoticDistFun_iff_dense_and_tendsto {v : ℕ+ → ℝ}
    (hbdd_lo : BddBelow (Set.range v)) (hbdd_hi : BddAbove (Set.range v))
    {S : Set ℝ} (hS : Dense S) :
    (∃ F : ℝ → ℝ, Continuous F ∧ HasAsymptoticDistFun v F) ↔
      (∀ x ∈ S, v ⁻¹' Set.Iio x ∈ asymptoticDensitySystem) ∧
        ∀ a : ℝ, Tendsto
          (fun η : ℝ ↦ upperAsymptoticDensity (v ⁻¹' Set.Ioo (a - η) (a + η)))
          (𝓝[>] 0) (𝓝 0) := by
  constructor
  · rintro ⟨F, hF_cont, hF⟩
    refine ⟨fun x _ ↦ (hF.2.2 x).1, fun a ↦ ?_⟩
    have h1 : Tendsto (fun η : ℝ ↦ F (a + η)) (𝓝[>] 0) (𝓝 (F a)) := by
      simpa [Function.comp_def] using ((hF_cont.comp
        (continuous_const.add continuous_id)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun η : ℝ ↦ F (a - η)) (𝓝[>] 0) (𝓝 (F a)) := by
      simpa [Function.comp_def] using ((hF_cont.comp
        (continuous_const.sub continuous_id)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h1.sub h2)
      (Filter.Eventually.of_forall fun _ ↦ upperAsymptoticDensity_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hsub : v ⁻¹' Set.Ioo (a - η) (a + η) ⊆
        v ⁻¹' Set.Iio (a + η) \ v ⁻¹' Set.Iio (a - η) := fun _ hn ↦ ⟨hn.2, not_lt.mpr hn.1.le⟩
    have hsdiff := mem_asymptoticDensitySystem_sdiff (hF.2.2 (a - η)).1 (hF.2.2 (a + η)).1
      (Set.preimage_mono (Set.Iio_subset_Iio (by linarith)))
    exact (upperAsymptoticDensity_mono hsub).trans_eq
      (hsdiff.2.trans (by rw [(hF.2.2 (a + η)).2, (hF.2.2 (a - η)).2]))
  · rintro ⟨h1, h2⟩
    have hη_small : ∀ a : ℝ, ∀ ε > 0, ∃ η > 0,
        upperAsymptoticDensity (v ⁻¹' Set.Ioo (a - η) (a + η)) < ε := fun a ε hε ↦ by
      obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h2 a) ε hε
      have hmem : δ / 2 ∈ Set.Ioi (0 : ℝ) := half_pos hδ
      have hlt := h hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hmem]; linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (upperAsymptoticDensity_nonneg _)] at hlt
      exact ⟨δ / 2, hmem, hlt⟩
    have hmem_all : ∀ a : ℝ, v ⁻¹' Set.Iio a ∈ asymptoticDensitySystem := fun a ↦ by
      rw [isDensityOn_asymptoticDensitySystem.mem_iff_approx]
      intro ε hε
      obtain ⟨η, hη, hlt⟩ := hη_small a ε hε
      obtain ⟨x₁, ⟨hx₁I, hx₁S⟩⟩ := dense_iff_inter_open.mp hS (Set.Ioo (a - η) a) isOpen_Ioo
        ⟨a - η / 2, by linarith, by linarith⟩
      obtain ⟨x₂, ⟨hx₂I, hx₂S⟩⟩ := dense_iff_inter_open.mp hS (Set.Ioo a (a + η)) isOpen_Ioo
        ⟨a + η / 2, by linarith, by linarith⟩
      have hsdiff := mem_asymptoticDensitySystem_sdiff (h1 x₁ hx₁S) (h1 x₂ hx₂S)
        (Set.preimage_mono (Set.Iio_subset_Iio (hx₁I.2.trans hx₂I.1).le))
      have hdiff_sub : v ⁻¹' Set.Iio x₂ \ v ⁻¹' Set.Iio x₁ ⊆ v ⁻¹' Set.Ioo (a - η) (a + η) :=
        fun _ ⟨hn2, hn1⟩ ↦ ⟨hx₁I.1.trans_le (not_lt.mp hn1), hn2.trans hx₂I.2⟩
      exact ⟨v ⁻¹' Set.Iio x₁, h1 x₁ hx₁S, v ⁻¹' Set.Iio x₂, h1 x₂ hx₂S,
        Set.preimage_mono (Set.Iio_subset_Iio hx₁I.2.le),
        Set.preimage_mono (Set.Iio_subset_Iio hx₂I.1.le),
        hsdiff.2.symm.trans_le (upperAsymptoticDensity_mono hdiff_sub) |>.trans_lt hlt⟩
    let F : ℝ → ℝ := fun a ↦ asymptoticDensity (v ⁻¹' Set.Iio a)
    have hF : HasAsymptoticDistFun v F := ⟨hbdd_lo, hbdd_hi, fun a ↦ ⟨hmem_all a, rfl⟩⟩
    refine ⟨F, continuous_iff_continuousAt.mpr fun a ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_,
      hF⟩
    obtain ⟨η, hη, hlt⟩ := hη_small a ε hε
    refine ⟨η / 2, half_pos hη, fun {x} hxa ↦ ?_⟩
    rw [Real.dist_eq] at hxa ⊢
    let u := min x a; let w := max x a
    have hdiff_eq : |F x - F a| = F w - F u := by
      rcases le_total x a with hle | hle
      · have hFu : F x ≤ F a := hF.hasWeakAsymptoticDistFun.2.2.1 hle
        simp [u, w, min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hFu)]
      · have hFa : F a ≤ F x := hF.hasWeakAsymptoticDistFun.2.2.1 hle
        simp [u, w, min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hFa)]
    have hsdiff := mem_asymptoticDensitySystem_sdiff (hmem_all u) (hmem_all w)
      (Set.preimage_mono (Set.Iio_subset_Iio min_le_max))
    have hsub_Ioo : v ⁻¹' Set.Iio w \ v ⁻¹' Set.Iio u ⊆ v ⁻¹' Set.Ioo (a - η) (a + η) := by
      intro n ⟨hnw, hnu⟩; rw [abs_lt] at hxa
      exact ⟨(lt_min (by linarith [hxa.1]) (by linarith)).trans_le (not_lt.mp hnu),
        (Set.mem_preimage.mp hnw).trans (max_lt (by linarith [hxa.2]) (by linarith))⟩
    rw [hdiff_eq]
    exact hsdiff.2.symm.trans_le (upperAsymptoticDensity_mono hsub_Ioo) |>.trans_lt hlt

/-! ### Point 29: Continuous Piecewise Strictly Monotone Compositions -/

private lemma upperAsymptoticDensity_preimage_singleton_eq_zero {v : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF : HasAsymptoticDistFun v F) (c : ℝ) :
    upperAsymptoticDensity (v ⁻¹' {c}) = 0 := by
  have htend := ((exists_continuous_hasAsymptoticDistFun_iff_dense_and_tendsto hF.1 hF.2.1
    dense_univ).mp ⟨F, hF_cont, hF⟩).2 c
  refine le_antisymm (ge_of_tendsto htend ?_) (upperAsymptoticDensity_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact upperAsymptoticDensity_mono fun _ (hn : v _ = c) ↦ ⟨by linarith, by linarith⟩

private lemma mem_asymptoticDensitySystem_preimage_ordConnected {v : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF : HasAsymptoticDistFun v F) {T : Set ℝ}
    (hlo : BddBelow T) (hhi : BddAbove T) (hord : T.OrdConnected) :
    v ⁻¹' T ∈ asymptoticDensitySystem := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact isQAlgebra_asymptoticDensitySystem.empty_mem
  let c := sInf T; let d := sSup T
  have hcd : c ≤ d := (csInf_le hlo hne.some_mem).trans (le_csSup hhi hne.some_mem)
  have hsing (x : ℝ) : v ⁻¹' {x} ∈ asymptoticDensitySystem ∧ asymptoticDensity (v ⁻¹' {x}) = 0 :=
    mem_asymptoticDensitySystem_of_upperAsymptoticDensity_eq_zero
      (upperAsymptoticDensity_preimage_singleton_eq_zero hF_cont hF x)
  have hIic (x : ℝ) : v ⁻¹' Set.Iic x ∈ asymptoticDensitySystem ∧
      asymptoticDensity (v ⁻¹' Set.Iic x) = F x := by
    have heq : v ⁻¹' Set.Iic x = v ⁻¹' Set.Iio x ∪ v ⁻¹' {x} := by ext n; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint (v ⁻¹' Set.Iio x) (v ⁻¹' {x}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_preimage.mp h1).ne h2
    rw [heq]
    exact ⟨isQAlgebra_asymptoticDensitySystem.union_mem_of_disjoint (hF.2.2 x).1 (hsing x).1 hdisj,
      by rw [isDensityOn_asymptoticDensitySystem.apply_union_of_disjoint (hF.2.2 x).1 (hsing x).1
        hdisj, (hF.2.2 x).2, (hsing x).2, add_zero]⟩
  have hIcc : v ⁻¹' Set.Icc c d ∈ asymptoticDensitySystem ∧
      asymptoticDensity (v ⁻¹' Set.Icc c d) = F d - F c := by
    have heq : v ⁻¹' Set.Icc c d = v ⁻¹' Set.Iic d \ v ⁻¹' Set.Iio c := by ext n; simp [and_comm]
    have hs := mem_asymptoticDensitySystem_sdiff (hF.2.2 c).1 (hIic d).1
      (Set.preimage_mono fun _ ht ↦ ht.le.trans hcd)
    rw [heq]; exact ⟨hs.1, hs.2.trans (by rw [(hIic d).2, (hF.2.2 c).2])⟩
  have hIoo : v ⁻¹' Set.Ioo c d ∈ asymptoticDensitySystem ∧
      asymptoticDensity (v ⁻¹' Set.Ioo c d) = F d - F c := by
    rcases hcd.eq_or_lt with h_eq | hlt
    · rw [h_eq]; simp only [Set.Ioo_self, Set.preimage_empty, sub_self]
      exact ⟨isQAlgebra_asymptoticDensitySystem.empty_mem, upperAsymptoticDensity_empty⟩
    · have heq : v ⁻¹' Set.Ioo c d = v ⁻¹' Set.Iio d \ v ⁻¹' Set.Iic c := by ext n; simp [and_comm]
      have hs := mem_asymptoticDensitySystem_sdiff (hIic c).1 (hF.2.2 d).1
        (Set.preimage_mono fun _ ht ↦ ht.trans_lt hlt)
      rw [heq]; exact ⟨hs.1, hs.2.trans (by rw [(hF.2.2 d).2, (hIic c).2])⟩
  have hIoo_sub_T : Set.Ioo c d ⊆ T := fun x ⟨hcx, hxd⟩ ↦ by
    obtain ⟨t₁, ht₁, ht₁x⟩ := exists_lt_of_csInf_lt hne hcx
    obtain ⟨t₂, ht₂, hxt₂⟩ := exists_lt_of_lt_csSup hne hxd
    exact hord.out ht₁ ht₂ ⟨ht₁x.le, hxt₂.le⟩
  exact (mem_asymptoticDensitySystem_of_sandwich hIoo.1 hIcc.1 (Set.preimage_mono hIoo_sub_T)
    (Set.preimage_mono fun x hx ↦ ⟨csInf_le hlo hx, le_csSup hhi hx⟩) (hIoo.2.trans hIcc.2.symm)).1

private lemma mem_asymptoticDensitySystem_biUnion_of_pairwiseDisjoint {ι : Type*} (s : Finset ι)
    {A : ι → Set ℕ+} (hA : ∀ i ∈ s, A i ∈ asymptoticDensitySystem)
    (hdisj : (s : Set ι).PairwiseDisjoint A) : (⋃ i ∈ s, A i) ∈ asymptoticDensitySystem := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isQAlgebra_asymptoticDensitySystem.empty_mem]
  | @insert i s his ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hdisj
    rw [Finset.set_biUnion_insert]
    exact isQAlgebra_asymptoticDensitySystem.union_mem_of_disjoint
      (hA i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)) hdisj.1)
      (Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj.2 j hj fun heq ↦ his (heq ▸ hj))

private lemma Icc_eq_singleton_union_biUnion_Ioc {m : ℕ} (pts : Fin (m + 1) → ℝ)
    (hmono : Monotone pts) :
    Set.Icc (pts 0) (pts (Fin.last m)) =
      {pts 0} ∪ ⋃ i : Fin m, Set.Ioc (pts (Fin.castSucc i)) (pts i.succ) := by
  induction m with
  | zero => simp [show (Fin.last 0 : Fin 1) = 0 from rfl]
  | succ m ih =>
    let pts' : Fin (m + 1) → ℝ := fun j ↦ pts (Fin.castSucc j)
    have hmono' : Monotone pts' := fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hsplit : Set.Icc (pts 0) (pts (Fin.last (m + 1))) =
        Set.Icc (pts' 0) (pts' (Fin.last m)) ∪
          Set.Ioc (pts (Fin.castSucc (Fin.last m))) (pts (Fin.last (m + 1))) :=
      (Set.Icc_union_Ioc_eq_Icc
        (hmono (Fin.zero_le _)) (hmono (Fin.castSucc_le_succ (Fin.last m)))).symm
    have hunion : (⋃ i : Fin (m + 1), Set.Ioc (pts (Fin.castSucc i)) (pts i.succ)) =
        (⋃ i : Fin m, Set.Ioc (pts' (Fin.castSucc i)) (pts' i.succ)) ∪
          Set.Ioc (pts (Fin.castSucc (Fin.last m))) (pts (Fin.last (m + 1))) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases Or.inr (fun j h ↦ Or.inl ⟨j, h⟩) i hi,
        fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨Fin.castSucc j, hj⟩) (fun hlast ↦ ⟨Fin.last m, hlast⟩)⟩
    rw [hsplit, ih pts' hmono', hunion, Set.union_assoc]; rfl

private lemma upperAsymptoticDensity_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set ℕ+) :
    upperAsymptoticDensity (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, upperAsymptoticDensity (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [upperAsymptoticDensity_empty]
  | @insert i s his ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    linarith [upperAsymptoticDensity_union_le (A i) (⋃ j ∈ s, A j)]

private lemma tendsto_finset_sum_zero {ι α : Type*} {L : Filter α} (s : Finset ι)
    (u : ι → α → ℝ) (hu : ∀ i ∈ s, Tendsto (u i) L (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, u i a) L (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    simpa using (hu i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- Point 29: Let `f` be continuous on `[a, b]` and strictly monotone (increasing or decreasing) on
each subinterval `[pts i, pts (i + 1)]` of a partition `a = pts 0 < pts 1 < ... < pts m = b`. If a
sequence `v : ℕ+ → ℝ` in `[a, b]` has a continuous asymptotic distribution function `F`, then the
composed sequence `n ↦ f (v n)` also has a continuous asymptotic distribution function. -/
theorem exists_continuous_hasAsymptoticDistFun_comp_of_piecewiseStrictMono
    {a b : ℝ} {m : ℕ} {pts : Fin (m + 1) → ℝ}
    (hpts_zero : pts 0 = a) (hpts_last : pts (Fin.last m) = b) (hpts_mono : StrictMono pts)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_mono : ∀ i : Fin m,
      StrictMonoOn f (Set.Icc (pts (Fin.castSucc i)) (pts i.succ)) ∨
        StrictAntiOn f (Set.Icc (pts (Fin.castSucc i)) (pts i.succ)))
    {v : ℕ+ → ℝ} (hv : ∀ n, v n ∈ Set.Icc a b)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF : HasAsymptoticDistFun v F) :
    ∃ G : ℝ → ℝ, Continuous G ∧ HasAsymptoticDistFun (fun n ↦ f (v n)) G := by
  have himg_compact : IsCompact (f '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hf_cont
  have hrange_sub : Set.range (fun n ↦ f (v n)) ⊆ f '' Set.Icc a b := by
    rintro _ ⟨n, rfl⟩; exact ⟨v n, hv n, rfl⟩
  rw [exists_continuous_hasAsymptoticDistFun_iff_dense_and_tendsto
    (himg_compact.bddBelow.mono hrange_sub) (himg_compact.bddAbove.mono hrange_sub) dense_univ]
  have hpart : Set.Icc a b = {a} ∪ ⋃ i : Fin m, Set.Ioc (pts (Fin.castSucc i)) (pts i.succ) :=
    hpts_zero ▸ hpts_last ▸ Icc_eq_singleton_union_biUnion_Ioc pts hpts_mono.monotone
  have hK_sub : ∀ i : Fin m, Set.Icc (pts (Fin.castSucc i)) (pts i.succ) ⊆ Set.Icc a b :=
    fun i _ hx ↦ ⟨hpts_zero ▸ (hpts_mono.monotone (Fin.zero_le _)).trans hx.1,
      hpts_last ▸ hx.2.trans (hpts_mono.monotone (Fin.le_last _))⟩
  refine ⟨fun y _ ↦ ?_, fun y₀ ↦ ?_⟩
  · let A₀ : Set ℕ+ := v ⁻¹' {x ∈ ({a} : Set ℝ) | f x < y}
    let A : Fin m → Set ℕ+ :=
      fun i ↦ v ⁻¹' {x ∈ Set.Ioc (pts (Fin.castSucc i)) (pts i.succ) | f x < y}
    have hpre_eq : (fun n ↦ f (v n)) ⁻¹' Set.Iio y = A₀ ∪ ⋃ i ∈ Finset.univ, A i := by
      ext n; have hvn := hpart ▸ hv n
      simp only [A₀, A, Finset.mem_univ, Set.iUnion_true, Set.mem_preimage, Set.mem_Iio,
        Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hlt ↦ hvn.elim (fun ha ↦ Or.inl ⟨ha, hlt⟩)
        (fun hu ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hu; Or.inr ⟨i, hi, hlt⟩),
        by rintro (⟨_, hlt⟩ | ⟨_, _, hlt⟩) <;> exact hlt⟩
    have hA₀_mem : A₀ ∈ asymptoticDensitySystem := by
      by_cases hfa : f a < y
      · have heq : {x ∈ ({a} : Set ℝ) | f x < y} = {a} :=
          Set.ext fun x ↦ ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hx ▸ hfa⟩⟩
        change v ⁻¹' {x ∈ ({a} : Set ℝ) | f x < y} ∈ asymptoticDensitySystem; rw [heq]
        exact (mem_asymptoticDensitySystem_of_upperAsymptoticDensity_eq_zero
          (upperAsymptoticDensity_preimage_singleton_eq_zero hF_cont hF a)).1
      · have heq : {x ∈ ({a} : Set ℝ) | f x < y} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨rfl, hlt⟩ ↦ hfa hlt
        change v ⁻¹' {x ∈ ({a} : Set ℝ) | f x < y} ∈ asymptoticDensitySystem; rw [heq]
        exact isQAlgebra_asymptoticDensitySystem.empty_mem
    have hA_mem : ∀ i ∈ (Finset.univ : Finset (Fin m)), A i ∈ asymptoticDensitySystem := by
      intro i _
      let T := {x ∈ Set.Ioc (pts (Fin.castSucc i)) (pts i.succ) | f x < y}
      refine mem_asymptoticDensitySystem_preimage_ordConnected hF_cont hF
        ⟨pts (Fin.castSucc i), fun _ hx ↦ hx.1.1.le⟩ ⟨pts i.succ, fun _ hx ↦ hx.1.2⟩
        ⟨fun x₁ hx₁ x₂ hx₂ z hz ↦ ⟨⟨hx₁.1.1.trans_le hz.1, hz.2.trans hx₂.1.2⟩, ?_⟩⟩
      have hx₁K : x₁ ∈ Set.Icc (pts (Fin.castSucc i)) (pts i.succ) := ⟨hx₁.1.1.le, hx₁.1.2⟩
      have hx₂K : x₂ ∈ Set.Icc (pts (Fin.castSucc i)) (pts i.succ) := ⟨hx₂.1.1.le, hx₂.1.2⟩
      have hzK : z ∈ Set.Icc (pts (Fin.castSucc i)) (pts i.succ) :=
        ⟨hx₁K.1.trans hz.1, hz.2.trans hx₂K.2⟩
      exact (hf_mono i).elim (fun hinc ↦ (hinc.monotoneOn hzK hx₂K hz.2).trans_lt hx₂.2)
        (fun hdec ↦ (hdec.antitoneOn hx₁K hzK hz.1).trans_lt hx₁.2)
    have hA_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint A := by
      have hlt_disj : ∀ {i j : Fin m}, i < j → Disjoint (A i) (A j) := fun {i j} hlt ↦
        Set.disjoint_left.mpr fun _ hni hnj ↦ absurd (hnj.1.1.trans_le
          (hni.1.2.trans (hpts_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)))) (lt_irrefl _)
      exact fun _ _ _ _ hij ↦ (lt_or_gt_of_ne hij).elim hlt_disj fun hgt ↦ (hlt_disj hgt).symm
    have hA₀_disj : Disjoint A₀ (⋃ i ∈ Finset.univ, A i) := Set.disjoint_left.mpr
      fun n ⟨hna, _⟩ hnu ↦ by
        obtain ⟨i, _, hni, _⟩ := Set.mem_iUnion₂.mp hnu
        have ha_le : a ≤ pts (Fin.castSucc i) := hpts_zero ▸ hpts_mono.monotone (Fin.zero_le _)
        have hvn_eq : v n = a := hna; linarith [hni.1]
    rw [hpre_eq]
    exact isQAlgebra_asymptoticDensitySystem.union_mem_of_disjoint hA₀_mem
      (mem_asymptoticDensitySystem_biUnion_of_pairwiseDisjoint Finset.univ hA_mem hA_disj) hA₀_disj
  · have huc_F : UniformContinuousOn F (Set.Icc (a - 1) (b + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn
    have hpiece : ∀ i : Fin m, Tendsto (fun η : ℝ ↦ upperAsymptoticDensity
        (v ⁻¹' (Set.Icc (pts (Fin.castSucc i)) (pts i.succ) ∩
          f ⁻¹' Set.Ioo (y₀ - η) (y₀ + η)))) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
      let K := Set.Icc (pts (Fin.castSucc i)) (pts i.succ)
      have hfK_cont : ContinuousOn f K := hf_cont.mono (hK_sub i)
      have hfK_inj : Set.InjOn f K := (hf_mono i).elim StrictMonoOn.injOn StrictAntiOn.injOn
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ₁, hδ₁, hF_δ₁⟩ := Metric.uniformContinuousOn_iff.mp huc_F ε hε
      let δ := min (δ₁ / 3) (1 / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
      let L : Set (ℝ × ℝ) := (K ×ˢ K) ∩ {p | δ ≤ |p.1 - p.2|}
      have hL_compact : IsCompact L := (isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
      let g : ℝ × ℝ → ℝ := fun p ↦ max |f p.1 - y₀| |f p.2 - y₀|
      have hg_cont : ContinuousOn g L := (continuous_fst.max continuous_snd).comp_continuousOn
        ((((hfK_cont.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ L) ↦ hp.1.1).sub
          continuousOn_const).abs).prodMk
          (((hfK_cont.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ L) ↦ hp.1.2).sub
            continuousOn_const).abs))
      have hη₀_exists : ∃ η₀ > 0, ∀ x ∈ K, ∀ z ∈ K,
          |f x - y₀| < η₀ → |f z - y₀| < η₀ → |x - z| < δ := by
        rcases L.eq_empty_or_nonempty with hL_emp | hL_ne
        · exact ⟨1, zero_lt_one, fun x hx z hz _ _ ↦ by
            by_contra hge
            have hmem : (x, z) ∈ L := ⟨⟨hx, hz⟩, not_lt.mp hge⟩
            rw [hL_emp] at hmem; exact hmem⟩
        · obtain ⟨p₀, hp₀L, hp₀_min⟩ := hL_compact.exists_isMinOn hL_ne hg_cont
          have hp₀_pos : 0 < g p₀ := by
            by_contra hle
            have hf1 : f p₀.1 = y₀ := sub_eq_zero.mp (abs_eq_zero.mp
              (le_antisymm ((le_max_left _ _).trans (not_lt.mp hle)) (abs_nonneg _)))
            have hf2 : f p₀.2 = y₀ := sub_eq_zero.mp (abs_eq_zero.mp
              (le_antisymm ((le_max_right _ _).trans (not_lt.mp hle)) (abs_nonneg _)))
            have heq : p₀.1 = p₀.2 := hfK_inj hp₀L.1.1 hp₀L.1.2 (hf1.trans hf2.symm)
            have hge : δ ≤ |p₀.1 - p₀.2| := hp₀L.2; rw [heq, sub_self, abs_zero] at hge; linarith
          exact ⟨g p₀, hp₀_pos, fun x hx z hz hfx hfz ↦ by
            by_contra hge
            have hmem : (x, z) ∈ L := ⟨⟨hx, hz⟩, not_lt.mp hge⟩
            have hle : g p₀ ≤ g (x, z) := hp₀_min hmem
            exact (max_lt hfx hfz).not_ge hle⟩
      obtain ⟨η₀, hη₀, hdiam⟩ := hη₀_exists
      refine ⟨η₀, hη₀, fun {η} (hη_pos : 0 < η) hη_lt ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hη_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (upperAsymptoticDensity_nonneg _)]
      let Aη := K ∩ f ⁻¹' Set.Ioo (y₀ - η) (y₀ + η)
      rcases Aη.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀K, hx₀f⟩
      · change upperAsymptoticDensity (v ⁻¹' Aη) < ε
        rw [hemp, Set.preimage_empty, upperAsymptoticDensity_empty]; exact hε
      · have hx₀_ab : x₀ ∈ Set.Icc a b := hK_sub i hx₀K
        have hsub : v ⁻¹' Aη ⊆ v ⁻¹' Set.Iio (x₀ + δ) \ v ⁻¹' Set.Iio (x₀ - δ) := fun n ⟨hnK, hnf⟩ ↦
          let hdist := abs_lt.mp (hdiam (v n) hnK x₀ hx₀K
            (abs_lt.mpr ⟨by linarith [hnf.1], by linarith [hnf.2]⟩)
            (abs_lt.mpr ⟨by linarith [hx₀f.1], by linarith [hx₀f.2]⟩))
          show v n < x₀ + δ ∧ ¬ v n < x₀ - δ from
            ⟨by linarith [hdist.2], not_lt.mpr (by linarith [hdist.1])⟩
        have hsdiff := mem_asymptoticDensitySystem_sdiff (hF.2.2 (x₀ - δ)).1 (hF.2.2 (x₀ + δ)).1
          (Set.preimage_mono (Set.Iio_subset_Iio (by linarith)))
        have hδ1 : δ ≤ 1 / 2 := min_le_right _ _; have hδ2 : δ ≤ δ₁ / 3 := min_le_left _ _
        have hF_lt := hF_δ₁ (x₀ + δ) ⟨by linarith [hx₀_ab.1], by linarith [hx₀_ab.2]⟩
          (x₀ - δ) ⟨by linarith [hx₀_ab.1], by linarith [hx₀_ab.2]⟩
          (by rw [Real.dist_eq, show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring,
            abs_of_pos (by positivity)]; linarith)
        rw [Real.dist_eq] at hF_lt
        exact (upperAsymptoticDensity_mono hsub).trans_eq
          (hsdiff.2.trans (by rw [(hF.2.2 (x₀ + δ)).2, (hF.2.2 (x₀ - δ)).2]))
          |>.trans (le_abs_self _) |>.trans_lt hF_lt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_finset_sum_zero Finset.univ _ fun i _ ↦ hpiece i)
      (Filter.Eventually.of_forall fun _ ↦ upperAsymptoticDensity_nonneg _)
      (Filter.Eventually.of_forall fun η ↦ ?_)
    have hsub : (fun n ↦ f (v n)) ⁻¹' Set.Ioo (y₀ - η) (y₀ + η) ⊆
        v ⁻¹' {a} ∪ ⋃ i ∈ (Finset.univ : Finset (Fin m)),
          v ⁻¹' (Set.Icc (pts (Fin.castSucc i)) (pts i.succ) ∩
            f ⁻¹' Set.Ioo (y₀ - η) (y₀ + η)) := fun n hn ↦
      (hpart ▸ hv n).elim Or.inl fun hu ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        Or.inr (Set.mem_biUnion (Finset.mem_univ i) ⟨⟨hi.1.le, hi.2⟩, hn⟩)
    exact (upperAsymptoticDensity_mono hsub).trans ((upperAsymptoticDensity_union_le _ _).trans
      (by rw [upperAsymptoticDensity_preimage_singleton_eq_zero hF_cont hF a, zero_add];
          exact upperAsymptoticDensity_biUnion_le Finset.univ _))

/-! ### Dyadic Decompositions and Point `\ref{naturalmetric1}` -/

/-- Left endpoint $a + \frac{i}{2^{m+1}} (b - a)$ of the `i`-th dyadic subinterval of `[a, b]` at
level `m`. -/
def dyadicLeft (a b : ℝ) (m : ℕ) (i : Fin (2 ^ (m + 1))) : ℝ :=
  a + (i.1 : ℝ) / (2 : ℝ) ^ (m + 1) * (b - a)

/-- Definitional unfolding of `dyadicLeft`. -/
lemma dyadicLeft_def (a b : ℝ) (m : ℕ) (i : Fin (2 ^ (m + 1))) :
    dyadicLeft a b m i = a + (i.1 : ℝ) / (2 : ℝ) ^ (m + 1) * (b - a) := by rfl

/-- Right endpoint $a + \frac{i + 1}{2^{m+1}} (b - a)$ of the `i`-th dyadic subinterval of `[a, b]`
at level `m`. -/
def dyadicRight (a b : ℝ) (m : ℕ) (i : Fin (2 ^ (m + 1))) : ℝ :=
  a + ((i.1 : ℝ) + 1) / (2 : ℝ) ^ (m + 1) * (b - a)

/-- Definitional unfolding of `dyadicRight`. -/
lemma dyadicRight_def (a b : ℝ) (m : ℕ) (i : Fin (2 ^ (m + 1))) :
    dyadicRight a b m i = a + ((i.1 : ℝ) + 1) / (2 : ℝ) ^ (m + 1) * (b - a) := by rfl

/-- The `i`-th dyadic subinterval of `[a, b]` at level `m`: half-open `[l, r)` for
`i < 2 ^ (m + 1) - 1`, and closed `[l, b]` for the last index `i = 2 ^ (m + 1) - 1`. -/
def dyadicInterval (a b : ℝ) (m : ℕ) (i : Fin (2 ^ (m + 1))) : Set ℝ :=
  if i.1 + 1 = 2 ^ (m + 1) then Set.Icc (dyadicLeft a b m i) b
  else Set.Ico (dyadicLeft a b m i) (dyadicRight a b m i)

/-- Definitional unfolding of `dyadicInterval`. -/
lemma dyadicInterval_def (a b : ℝ) (m : ℕ) (i : Fin (2 ^ (m + 1))) :
    dyadicInterval a b m i =
      if i.1 + 1 = 2 ^ (m + 1) then Set.Icc (dyadicLeft a b m i) b
      else Set.Ico (dyadicLeft a b m i) (dyadicRight a b m i) := by rfl

/-- Number of cells `(2 ^ (m + 1)) ^ (m + 1)` at level `m` of the multi-sequence dyadic
decomposition. -/
@[expose, reducible]
def indepDyadicCard (m : ℕ) : ℕ := Fintype.card (Fin (m + 1) → Fin (2 ^ (m + 1)))

/-- Definitional unfolding of `indepDyadicCard`. -/
lemma indepDyadicCard_def (m : ℕ) :
    indepDyadicCard m = Fintype.card (Fin (m + 1) → Fin (2 ^ (m + 1))) := by rfl

/-- Level-`m` dyadic cylinder set `E^{(m)}_{i_0, ..., i_m} = ⋂_{k=0}^m v_k ⁻¹' I^{(m)}_{i_k}`
(Eq. `\ref{eee}`). -/
def indepDyadicDecomp (a b : ℝ) (v : ℕ → ℕ+ → ℝ) (m : ℕ)
    (idx : Fin (indepDyadicCard m)) : Set ℕ+ :=
  ⋂ k : Fin (m + 1), (v k.1) ⁻¹' dyadicInterval a b m
    ((Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx k)

/-- Definitional unfolding of `indepDyadicDecomp`. -/
lemma indepDyadicDecomp_def (a b : ℝ) (v : ℕ → ℕ+ → ℝ) (m : ℕ)
    (idx : Fin (indepDyadicCard m)) :
    indepDyadicDecomp a b v m idx = ⋂ k : Fin (m + 1), (v k.1) ⁻¹' dyadicInterval a b m
      ((Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx k) := by rfl

private lemma dyadic_endpoints_bounds {a b : ℝ} (hab : a < b) (m : ℕ)
    (i : Fin (2 ^ (m + 1))) :
    a ≤ dyadicLeft a b m i ∧ dyadicLeft a b m i < dyadicRight a b m i ∧
      dyadicRight a b m i ≤ b ∧
      dyadicRight a b m i - dyadicLeft a b m i = (b - a) / (2 : ℝ) ^ (m + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hi_le : (i.1 : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast i.2
  rw [dyadicLeft_def, dyadicRight_def]
  refine ⟨?_, ?_, ?_, by ring⟩
  · have : 0 ≤ (i.1 : ℝ) / (2 : ℝ) ^ (m + 1) * (b - a) := by positivity
    linarith
  · have hdiff : (a + ((i.1 : ℝ) + 1) / (2 : ℝ) ^ (m + 1) * (b - a)) -
        (a + (i.1 : ℝ) / (2 : ℝ) ^ (m + 1) * (b - a)) = (b - a) / (2 : ℝ) ^ (m + 1) := by ring
    linarith [div_pos hba hpow]
  · have hdiv_le : ((i.1 : ℝ) + 1) / (2 : ℝ) ^ (m + 1) ≤ 1 := (div_le_one hpow).mpr hi_le
    nlinarith

private lemma dyadicRight_eq_of_last (a b : ℝ) (m : ℕ) (i : Fin (2 ^ (m + 1)))
    (hlast : i.1 + 1 = 2 ^ (m + 1)) : dyadicRight a b m i = b := by
  have hpow : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hcast : (i.1 : ℝ) + 1 = (2 : ℝ) ^ (m + 1) := by exact_mod_cast hlast
  rw [dyadicRight_def, hcast, div_self hpow, one_mul, add_sub_cancel]

private lemma Ico_subset_dyadicInterval_and_subset_Icc (a b : ℝ) (m : ℕ)
    (i : Fin (2 ^ (m + 1))) :
    Set.Ico (dyadicLeft a b m i) (dyadicRight a b m i) ⊆ dyadicInterval a b m i ∧
      dyadicInterval a b m i ⊆ Set.Icc (dyadicLeft a b m i) (dyadicRight a b m i) := by
  rw [dyadicInterval_def]
  split_ifs with hlast
  · rw [dyadicRight_eq_of_last a b m i hlast]
    exact ⟨Set.Ico_subset_Icc_self, Subset.rfl⟩
  · exact ⟨Subset.rfl, Set.Ico_subset_Icc_self⟩

private lemma dyadicInterval_disjoint_of_lt {a b : ℝ} (hab : a < b) (m : ℕ)
    {i j : Fin (2 ^ (m + 1))} (hlt : i < j) :
    Disjoint (dyadicInterval a b m i) (dyadicInterval a b m j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hnot_last : i.1 + 1 ≠ 2 ^ (m + 1) := by omega
  rw [dyadicInterval_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_last] at hxi
  have hxj_Icc := (Ico_subset_dyadicInterval_and_subset_Icc a b m j).2 hxj
  have hright_le_left : dyadicRight a b m i ≤ dyadicLeft a b m j := by
    rw [dyadicRight_def, dyadicLeft_def]
    have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    nlinarith [div_le_div_of_nonneg_right h1 hpow.le]
  linarith [hxi.2, hxj_Icc.1]

private lemma dyadicInterval_pairwiseDisjoint {a b : ℝ} (hab : a < b) (m : ℕ) :
    Set.univ.PairwiseDisjoint (dyadicInterval a b m) := fun _ _ _ _ hij ↦
  (lt_or_gt_of_ne hij).elim (dyadicInterval_disjoint_of_lt hab m)
    fun hgt ↦ (dyadicInterval_disjoint_of_lt hab m hgt).symm

private lemma exists_mem_dyadicInterval {a b : ℝ} (hab : a < b) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : ∃ i : Fin (2 ^ (m + 1)), x ∈ dyadicInterval a b m i := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpow_nat : 0 < 2 ^ (m + 1) := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rcases hx.2.eq_or_lt with rfl | hxb
  · let ilast : Fin (2 ^ (m + 1)) := ⟨2 ^ (m + 1) - 1, Nat.sub_lt hpow_nat zero_lt_one⟩
    have hlast : ilast.1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpow_nat
    refine ⟨ilast, ?_⟩
    rw [dyadicInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
    have hbnd := dyadic_endpoints_bounds hab m ilast
    exact ⟨hbnd.2.1.le.trans hbnd.2.2.1, le_rfl⟩
  · let t : ℝ := (x - a) / (b - a) * (2 : ℝ) ^ (m + 1)
    have ht_nn : 0 ≤ t := by
      have : 0 ≤ x - a := sub_nonneg.mpr hx.1
      positivity
    have ht_lt : t < ((2 ^ (m + 1) : ℕ) : ℝ) := by
      have hdiv : (x - a) / (b - a) < 1 := (div_lt_one hba).mpr (sub_lt_sub_right hxb a)
      push_cast; nlinarith
    let q : ℕ := ⌊t⌋₊
    have hq_lt : q < 2 ^ (m + 1) := (Nat.floor_lt ht_nn).mpr ht_lt
    let i : Fin (2 ^ (m + 1)) := ⟨q, hq_lt⟩
    refine ⟨i, (Ico_subset_dyadicInterval_and_subset_Icc a b m i).1 ⟨?_, ?_⟩⟩
    · have h1 : (q : ℝ) ≤ t := Nat.floor_le ht_nn
      have h2 : (q : ℝ) / (2 : ℝ) ^ (m + 1) ≤ (x - a) / (b - a) := by
        rw [div_le_iff₀ hpow]; simpa [t] using h1
      rw [dyadicLeft_def]
      have h3 := mul_le_mul_of_nonneg_right h2 hba.le
      rw [div_mul_cancel₀ _ hba.ne'] at h3
      linarith
    · have h1 : t < (q : ℝ) + 1 := Nat.lt_floor_add_one t
      have h2 : (x - a) / (b - a) < ((q : ℝ) + 1) / (2 : ℝ) ^ (m + 1) := by
        rw [lt_div_iff₀ hpow]; simpa [t] using h1
      rw [dyadicRight_def]
      have h3 := mul_lt_mul_of_pos_right h2 hba
      rw [div_mul_cancel₀ _ hba.ne'] at h3
      linarith

private lemma fin_div_two_lt {m : ℕ} (j : Fin (2 ^ (m + 2))) : j.1 / 2 < 2 ^ (m + 1) := by
  have hlt : j.1 < 2 * 2 ^ (m + 1) := j.2.trans_eq (pow_succ' 2 (m + 1))
  omega

private lemma dyadicInterval_succ_subset_div_two {a b : ℝ} (hab : a < b) (m : ℕ)
    (j : Fin (2 ^ (m + 2))) :
    dyadicInterval a b (m + 1) j ⊆ dyadicInterval a b m ⟨j.1 / 2, fin_div_two_lt j⟩ := by
  let ip : Fin (2 ^ (m + 1)) := ⟨j.1 / 2, fin_div_two_lt j⟩
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
  have hp : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
  have h2q_le : (2 * ip.1 : ℝ) ≤ (j.1 : ℝ) := by
    have : 2 * (j.1 / 2) ≤ j.1 := Nat.mul_div_le j.1 2
    exact_mod_cast this
  have hj_le_2q : (j.1 : ℝ) + 1 ≤ (2 * (ip.1 + 1) : ℝ) := by
    have : j.1 + 1 ≤ 2 * (j.1 / 2 + 1) := by omega
    exact_mod_cast this
  have hleft : dyadicLeft a b m ip ≤ dyadicLeft a b (m + 1) j := by
    rw [dyadicLeft_def, dyadicLeft_def]
    have hdiv : (ip.1 : ℝ) / (2 : ℝ) ^ (m + 1) = (2 * ip.1 : ℝ) / (2 : ℝ) ^ (m + 2) := by
      rw [hp]; field_simp
    rw [hdiv]
    nlinarith [div_le_div_of_nonneg_right h2q_le hpow.le]
  have hright : dyadicRight a b (m + 1) j ≤ dyadicRight a b m ip := by
    rw [dyadicRight_def, dyadicRight_def]
    have hdiv : ((ip.1 : ℝ) + 1) / (2 : ℝ) ^ (m + 1) =
        (2 * (ip.1 + 1) : ℝ) / (2 : ℝ) ^ (m + 2) := by
      rw [hp]; field_simp
    rw [hdiv]
    nlinarith [div_le_div_of_nonneg_right hj_le_2q hpow.le]
  rw [dyadicInterval_def]
  split_ifs with hj_last
  · have hip_last : ip.1 + 1 = 2 ^ (m + 1) := by
      have hj_eq : j.1 + 1 = 2 * 2 ^ (m + 1) := hj_last.trans (pow_succ' 2 (m + 1))
      change j.1 / 2 + 1 = 2 ^ (m + 1)
      omega
    rw [dyadicInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd hip_last h]
    exact fun x hx ↦ ⟨hleft.trans hx.1, hx.2⟩
  · exact (Set.Ico_subset_Ico hleft hright).trans
      (Ico_subset_dyadicInterval_and_subset_Icc a b m ip).1

private lemma iInter_preimage_Ico_density_of_joint_prod {k : ℕ} {u : Fin k → ℕ+ → ℝ}
    {G : (Fin k → ℝ) → ℝ} (hG : HasJointAsymptoticDistFun u G)
    {G_marg : Fin k → ℝ → ℝ} (hprod : ∀ x : Fin k → ℝ, G x = ∏ j, G_marg j (x j))
    {c d : Fin k → ℝ} (hcd : ∀ j, c j ≤ d j) :
    (⋂ j, (u j) ⁻¹' Set.Ico (c j) (d j)) ∈ asymptoticDensitySystem ∧
      asymptoticDensity (⋂ j, (u j) ⁻¹' Set.Ico (c j) (d j)) =
        ∏ j, (G_marg j (d j) - G_marg j (c j)) := by
  let E (s : Finset (Fin k)) (e : Fin k → ℝ) : Set ℕ+ :=
    {n | (∀ j ∈ s, u j n ∈ Set.Ico (c j) (d j)) ∧ (∀ j ∉ s, u j n < e j)}
  have h_ind : ∀ (s : Finset (Fin k)) (e : Fin k → ℝ),
      E s e ∈ asymptoticDensitySystem ∧
        asymptoticDensity (E s e) =
          (∏ j ∈ s, (G_marg j (d j) - G_marg j (c j))) * ∏ j ∉ s, G_marg j (e j) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      intro e
      have hE : E ∅ e = ⋂ j, (u j) ⁻¹' Set.Iio (e j) := by ext n; simp [E]
      rw [hE]; simpa [hprod e] using hG.2 e
    | @insert j₀ s hj₀ ih =>
      intro e
      let ed := Function.update e j₀ (d j₀)
      let ec := Function.update e j₀ (c j₀)
      have hed := ih ed; have hec := ih ec
      have hsub : E s ec ⊆ E s ed := fun n ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ by
        by_cases hjj : j = j₀
        · subst hjj
          have hjc : u j n < c j := by simpa [ec] using h2 j hj
          simpa [ed] using hjc.trans_le (hcd j)
        · simpa [ed, ec, hjj] using h2 j hj⟩
      have hsdiff_eq : E s ed \ E s ec = E (insert j₀ s) e := by
        ext n; simp only [E, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          refine ⟨?_, fun j hj ↦ ?_⟩
          · rintro j (rfl | hj)
            · refine ⟨?_, by simpa [ed] using h2 j hj₀⟩
              by_contra hlt; apply hnot
              refine ⟨h1, fun i hi ↦ ?_⟩
              by_cases hii : i = j
              · subst hii; simpa [ec] using not_le.mp hlt
              · simpa [ed, ec, hii] using h2 i hi
            · exact h1 j hj
          · have hjj : j ≠ j₀ := fun h ↦ hj (Or.inl h)
            simpa [ed, hjj] using h2 j fun h ↦ hj (Or.inr h)
        · rintro ⟨h1, h2⟩
          have hj0 := h1 j₀ (Or.inl rfl)
          refine ⟨⟨fun j hj ↦ h1 j (Or.inr hj), fun j hj ↦ ?_⟩, fun ⟨_, h2c⟩ ↦ ?_⟩
          · by_cases hjj : j = j₀
            · subst hjj; simpa [ed] using hj0.2
            · simpa [ed, hjj] using h2 j (by simp [hjj, hj])
          · have hc := h2c j₀ hj₀; simp only [ec, Function.update_self] at hc
            exact hj0.1.not_gt hc
      have hsdiff := mem_asymptoticDensitySystem_sdiff hec.1 hed.1 hsub
      rw [hsdiff_eq] at hsdiff
      refine ⟨hsdiff.1, ?_⟩
      rw [hsdiff.2, hed.2, hec.2]
      have huniv : Finset.univ \ s = insert j₀ (Finset.univ \ insert j₀ s) := by
        ext j; by_cases h : j = j₀ <;> simp [h, hj₀]
      have hupd (val : ℝ) : ∏ j ∉ s, G_marg j (Function.update e j₀ val j) =
          G_marg j₀ val * ∏ j ∉ insert j₀ s, G_marg j (e j) := by
        change (∏ j ∈ Finset.univ \ s, G_marg j (Function.update e j₀ val j)) =
          G_marg j₀ val * ∏ j ∈ Finset.univ \ insert j₀ s, G_marg j (e j)
        rw [huniv, Finset.prod_insert (by simp)]
        congr 1; · simp
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjj : j ≠ j₀ := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (by simp [heq])
          simp [hjj]
      rw [hupd (d j₀), hupd (c j₀), Finset.prod_insert hj₀]
      ring
  have hE_univ : E Finset.univ (fun _ ↦ 0) = ⋂ j, (u j) ⁻¹' Set.Ico (c j) (d j) := by
    ext n; simp [E]
  simpa [hE_univ] using h_ind Finset.univ (fun _ ↦ 0)

/-- Eq. (`\ref{eeee}`), membership: Every dyadic cylinder cell `indepDyadicDecomp a b v m idx`
belongs to `asymptoticDensitySystem`. -/
theorem indepDyadicDecomp_mem_asymptoticDensitySystem {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (m : ℕ) (idx : Fin (indepDyadicCard m)) :
    indepDyadicDecomp a b v m idx ∈ asymptoticDensitySystem ∧
      asymptoticDensity (indepDyadicDecomp a b v m idx) =
        ∏ k : Fin (m + 1),
          (F k.1 (dyadicRight a b m
              ((Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx k)) -
            F k.1 (dyadicLeft a b m
              ((Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx k))) := by
  let tuple := (Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx
  have hj := hasJointAsymptoticDistFun_prod_of_areStatisticallyIndependent hab
    (fun k : Fin (m + 1) ↦ hv k.1) (fun k : Fin (m + 1) ↦ hF k.1)
    (fun k : Fin (m + 1) ↦ hF_cont k.1) (hind (m + 1))
  have hrect := iInter_preimage_Ico_density_of_joint_prod hj (fun _ ↦ rfl)
    (c := fun k ↦ dyadicLeft a b m (tuple k)) (d := fun k ↦ dyadicRight a b m (tuple k))
    fun k ↦ (dyadic_endpoints_bounds hab m (tuple k)).2.1.le
  let R : Set ℕ+ := ⋂ k : Fin (m + 1),
    (v k.1) ⁻¹' Set.Ico (dyadicLeft a b m (tuple k)) (dyadicRight a b m (tuple k))
  let Z : Set ℕ+ := ⋃ k : Fin (m + 1), (v k.1) ⁻¹' {b}
  have hZ_zero : upperAsymptoticDensity Z = 0 := by
    have hle : upperAsymptoticDensity Z ≤
        ∑ k : Fin (m + 1), upperAsymptoticDensity ((v k.1) ⁻¹' {b}) := by
      simpa [Z] using upperAsymptoticDensity_biUnion_le Finset.univ
        (fun k : Fin (m + 1) ↦ (v k.1) ⁻¹' {b})
    have hsum : (∑ k : Fin (m + 1), upperAsymptoticDensity ((v k.1) ⁻¹' {b})) = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        upperAsymptoticDensity_preimage_singleton_eq_zero (hF_cont k.1) (hF k.1) b
    exact le_antisymm (hle.trans_eq hsum) (upperAsymptoticDensity_nonneg _)
  have hZR_zero : upperAsymptoticDensity (Z \ R) = 0 :=
    le_antisymm ((upperAsymptoticDensity_mono Set.sdiff_subset).trans_eq hZ_zero)
      (upperAsymptoticDensity_nonneg _)
  have hZR_mem := mem_asymptoticDensitySystem_of_upperAsymptoticDensity_eq_zero hZR_zero
  have hdisj : Disjoint R (Z \ R) := Set.disjoint_sdiff_right
  have hC_mem : R ∪ (Z \ R) ∈ asymptoticDensitySystem :=
    isQAlgebra_asymptoticDensitySystem.union_mem_of_disjoint hrect.1 hZR_mem.1 hdisj
  have hC_eq : asymptoticDensity R = asymptoticDensity (R ∪ (Z \ R)) := by
    rw [isDensityOn_asymptoticDensitySystem.apply_union_of_disjoint hrect.1 hZR_mem.1 hdisj,
      hZR_mem.2, add_zero]
  have hR_sub : R ⊆ indepDyadicDecomp a b v m idx := by
    rw [indepDyadicDecomp_def]
    exact Set.iInter_mono fun k ↦ Set.preimage_mono
      (Ico_subset_dyadicInterval_and_subset_Icc a b m (tuple k)).1
  have hsub_RZ : indepDyadicDecomp a b v m idx ⊆ R ∪ (Z \ R) := by
    intro n hn
    by_cases hnR : n ∈ R
    · exact Or.inl hnR
    · refine Or.inr ⟨?_, hnR⟩
      have hnot : ¬ ∀ k : Fin (m + 1),
          v k.1 n ∈ Set.Ico (dyadicLeft a b m (tuple k)) (dyadicRight a b m (tuple k)) := by
        simpa [R] using hnR
      push Not at hnot
      obtain ⟨k, hk_not⟩ := hnot
      have hk_mem : v k.1 n ∈ dyadicInterval a b m (tuple k) := by
        rw [indepDyadicDecomp_def] at hn
        exact Set.mem_iInter.mp hn k
      have hk_Icc := (Ico_subset_dyadicInterval_and_subset_Icc a b m (tuple k)).2 hk_mem
      have hge_right : dyadicRight a b m (tuple k) ≤ v k.1 n :=
        not_lt.mp fun hlt ↦ hk_not ⟨hk_Icc.1, hlt⟩
      have heq_b : v k.1 n = b := le_antisymm (hv k.1 n).2 (by
        rw [dyadicInterval_def] at hk_mem
        split_ifs at hk_mem with hlast
        · rwa [dyadicRight_eq_of_last a b m (tuple k) hlast] at hge_right
        · exact absurd hk_mem hk_not)
      exact Set.mem_iUnion.mpr ⟨k, heq_b⟩
  have hsand := mem_asymptoticDensitySystem_of_sandwich hrect.1 hC_mem hR_sub hsub_RZ hC_eq
  exact ⟨hsand.1, hsand.2.trans hrect.2⟩

/-- Eq. (`\ref{eeee}`), value: The asymptotic density of `indepDyadicDecomp a b v m idx` equals
the product of the marginal increments of `F k`. -/
theorem asymptoticDensity_indepDyadicDecomp {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (m : ℕ) (idx : Fin (indepDyadicCard m)) :
    asymptoticDensity (indepDyadicDecomp a b v m idx) =
      ∏ k : Fin (m + 1),
        (F k.1 (dyadicRight a b m
            ((Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx k)) -
          F k.1 (dyadicLeft a b m
            ((Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx k))) :=
  (indepDyadicDecomp_mem_asymptoticDensitySystem hab hv hF_cont hF hind m idx).2

/-- Eq. (`\ref{eeee}`), positivity: When each `F k` is strictly increasing on `[a, b]`, every
dyadic cylinder cell has strictly positive asymptotic density. -/
theorem asymptoticDensity_indepDyadicDecomp_pos {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (m : ℕ) (idx : Fin (indepDyadicCard m)) :
    0 < asymptoticDensity (indepDyadicDecomp a b v m idx) := by
  rw [asymptoticDensity_indepDyadicDecomp hab hv hF_cont hF hind m idx]
  refine Finset.prod_pos fun k _ ↦ ?_
  let i := (Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx k
  have hbnd := dyadic_endpoints_bounds hab m i
  have hl_mem : dyadicLeft a b m i ∈ Set.Icc a b := ⟨hbnd.1, hbnd.2.1.le.trans hbnd.2.2.1⟩
  have hr_mem : dyadicRight a b m i ∈ Set.Icc a b := ⟨hbnd.1.trans hbnd.2.1.le, hbnd.2.2.1⟩
  exact sub_pos.mpr (hF_mono k.1 hl_mem hr_mem hbnd.2.1)

/-- The multi-sequence dyadic partitions `indepDyadicDecomp a b v` form a decomposition system
whenever `v 0` is injective and the sequences are statistically independent with continuous
strictly increasing asymptotic distribution functions on `[a, b]`. -/
theorem isDecompSystem_indepDyadicDecomp {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv0_inj : Function.Injective (v 0)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    IsDecompSystem indepDyadicCard (indepDyadicDecomp a b v) where
  pairwiseDisjoint m idx₁ _ idx₂ _ hne := by
    rw [Function.onFun, Set.disjoint_left]
    intro n hn₁ hn₂
    let e := Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))
    have h_eq : e.symm idx₁ = e.symm idx₂ := by
      funext k
      by_contra hk_ne
      rw [indepDyadicDecomp_def] at hn₁ hn₂
      exact Set.disjoint_left.mp (dyadicInterval_pairwiseDisjoint hab m
        (Set.mem_univ _) (Set.mem_univ _) hk_ne) (Set.mem_iInter.mp hn₁ k)
        (Set.mem_iInter.mp hn₂ k)
    exact hne (e.symm.injective h_eq)
  iUnion_eq_univ m := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    choose t ht using fun k : Fin (m + 1) ↦ exists_mem_dyadicInterval hab m (hv k.1 n)
    let e := Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))
    refine ⟨e t, ?_⟩
    rw [indepDyadicDecomp_def, e.symm_apply_apply]
    exact Set.mem_iInter.mpr ht
  mem_asymptoticDensitySystem m idx :=
    (indepDyadicDecomp_mem_asymptoticDensitySystem hab hv hF_cont hF hind m idx).1
  asymptoticDensity_pos m idx :=
    asymptoticDensity_indepDyadicDecomp_pos hab hv hF_cont hF hF_mono hind m idx
  refines m idx := by
    classical
    let em := Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))
    let em1 := Fintype.equivFin (Fin (m + 2) → Fin (2 ^ (m + 2)))
    let tuple := em.symm idx
    let s : Finset (Fin (indepDyadicCard (m + 1))) := Finset.univ.filter fun idx' ↦
      ∀ k : Fin (m + 1), (em1.symm idx' (Fin.castSucc k)).1 / 2 = (tuple k).1
    refine ⟨s, Subset.antisymm (fun n hn ↦ ?_) (Set.iUnion₂_subset fun idx' hidx' n hn ↦ ?_)⟩
    · choose t' ht' using fun k : Fin (m + 2) ↦ exists_mem_dyadicInterval hab (m + 1) (hv k.1 n)
      let idx' : Fin (indepDyadicCard (m + 1)) := em1 t'
      have hn' : n ∈ indepDyadicDecomp a b v (m + 1) idx' := by
        rw [indepDyadicDecomp_def, em1.symm_apply_apply]; exact Set.mem_iInter.mpr ht'
      have hmem_s : idx' ∈ s := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun k ↦ ?_⟩
        rw [em1.symm_apply_apply]
        let j := t' (Fin.castSucc k)
        let ip : Fin (2 ^ (m + 1)) := ⟨j.1 / 2, fin_div_two_lt j⟩
        have h1 : v k.1 n ∈ dyadicInterval a b m ip :=
          dyadicInterval_succ_subset_div_two hab m j (ht' (Fin.castSucc k))
        have h2 : v k.1 n ∈ dyadicInterval a b m (tuple k) := by
          rw [indepDyadicDecomp_def] at hn; exact Set.mem_iInter.mp hn k
        have heq_fin : ip = tuple k := by
          by_contra hne
          exact Set.disjoint_left.mp (dyadicInterval_pairwiseDisjoint hab m
            (Set.mem_univ _) (Set.mem_univ _) hne) h1 h2
        exact congrArg Fin.val heq_fin
      exact Set.mem_biUnion hmem_s hn'
    · rw [Finset.mem_filter] at hidx'
      rw [indepDyadicDecomp_def] at hn ⊢
      refine Set.mem_iInter.mpr fun k ↦ ?_
      have hk := Set.mem_iInter.mp hn (Fin.castSucc k)
      let j := em1.symm idx' (Fin.castSucc k)
      have hsub := dyadicInterval_succ_subset_div_two hab m j hk
      have hip_eq : (⟨j.1 / 2, fin_div_two_lt j⟩ : Fin (2 ^ (m + 1))) = tuple k :=
        Fin.ext (hidx'.2 k)
      rwa [hip_eq] at hsub
  inter_subsingleton j n₁ hn₁ n₂ hn₂ := by
    apply hv0_inj
    suffices h0 : |v 0 n₁ - v 0 n₂| ≤ 0 from sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm h0 (abs_nonneg _)))
    have htend : Tendsto (fun m : ℕ ↦ (b - a) * (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul (b - a)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦ ?_
    have hm1 := Set.mem_iInter.mp hn₁ m
    have hm2 := Set.mem_iInter.mp hn₂ m
    rw [indepDyadicDecomp_def] at hm1 hm2
    let i0 := (Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm (j m) 0
    have h1 := (Ico_subset_dyadicInterval_and_subset_Icc a b m i0).2 (Set.mem_iInter.mp hm1 0)
    have h2 := (Ico_subset_dyadicInterval_and_subset_Icc a b m i0).2 (Set.mem_iInter.mp hm2 0)
    simp only [Fin.val_zero] at h1 h2
    have hlen := (dyadic_endpoints_bounds hab m i0).2.2.2
    have hpow_eq : (b - a) / (2 : ℝ) ^ (m + 1) = (b - a) * (1 / 2 : ℝ) ^ (m + 1) := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [← hpow_eq, ← hlen, abs_le]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- The natural metric $\mathfrak{d}$ on `ℕ+` induced by the multi-sequence dyadic decomposition
system for statistically independent sequences on `[a, b]`. -/
@[expose, instance_reducible]
def indepSeqMetric {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv0_inj : Function.Injective (v 0)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) : MetricSpace ℕ+ :=
  partitionMetric indepDyadicCard (indepDyadicDecomp a b v)
    (isDecompSystem_indepDyadicDecomp hab hv0_inj hv hF_cont hF hF_mono hind)

/-- Definitional unfolding of `indepSeqMetric`. -/
lemma indepSeqMetric_def {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv0_inj : Function.Injective (v 0)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    indepSeqMetric hab hv0_inj hv hF_cont hF hF_mono hind =
      partitionMetric indepDyadicCard (indepDyadicDecomp a b v)
        (isDecompSystem_indepDyadicDecomp hab hv0_inj hv hF_cont hF hF_mono hind) := rfl

/-- The metric `indepSeqMetric` is a natural metric on `ℕ+`. -/
theorem isNaturalMetric_indepSeqMetric {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv0_inj : Function.Injective (v 0)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    IsNaturalMetric (indepSeqMetric hab hv0_inj hv hF_cont hF hF_mono hind) :=
  isNaturalMetric_partitionMetric indepDyadicCard (indepDyadicDecomp a b v)
    (isDecompSystem_indepDyadicDecomp hab hv0_inj hv hF_cont hF hF_mono hind)

/-- Every sequence `v k` in the family is uniformly continuous with respect to `indepSeqMetric`. -/
theorem uniformContinuous_indepSeqMetric {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv0_inj : Function.Injective (v 0)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) (k : ℕ) :
    @UniformContinuous ℕ+ ℝ
      (indepSeqMetric hab hv0_inj hv hF_cont hF hF_mono hind).toUniformSpace _ (v k) := by
  let hE := isDecompSystem_indepDyadicDecomp hab hv0_inj hv hF_cont hF hF_mono hind
  let d := indepSeqMetric hab hv0_inj hv hF_cont hF hF_mono hind
  let _ := d
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  have htend : Tendsto (fun M : ℕ ↦ (b - a) * (1 / 2 : ℝ) ^ (M + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul (b - a)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  let m := max k M
  refine ⟨1 / (2 : ℝ) ^ (m + 1), by positivity, fun {n₁ n₂} hdist ↦ ?_⟩
  obtain ⟨idx, hn₁_mem⟩ := hE.exists_mem m n₁
  have hn₂_mem : n₂ ∈ indepDyadicDecomp a b v m idx :=
    partitionMetric_mem_of_dist_lt indepDyadicCard (indepDyadicDecomp a b v) hE hdist hn₁_mem
  let kfin : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le (le_max_left k M)⟩
  let ik := (Fintype.equivFin (Fin (m + 1) → Fin (2 ^ (m + 1)))).symm idx kfin
  rw [indepDyadicDecomp_def] at hn₁_mem hn₂_mem
  have h1 := (Ico_subset_dyadicInterval_and_subset_Icc a b m ik).2 (Set.mem_iInter.mp hn₁_mem kfin)
  have h2 := (Ico_subset_dyadicInterval_and_subset_Icc a b m ik).2 (Set.mem_iInter.mp hn₂_mem kfin)
  have hlen := (dyadic_endpoints_bounds hab m ik).2.2.2
  have hdiff_le : |v k n₁ - v k n₂| ≤ (b - a) / (2 : ℝ) ^ (m + 1) := by
    rw [← hlen, abs_le]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hm_le : (b - a) / (2 : ℝ) ^ (m + 1) ≤ (b - a) * (1 / 2 : ℝ) ^ (M + 1) := by
    have hpow_le : (2 : ℝ) ^ (M + 1) ≤ (2 : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (le_max_right k M))
    calc (b - a) / (2 : ℝ) ^ (m + 1)
        ≤ (b - a) / (2 : ℝ) ^ (M + 1) := div_le_div_of_nonneg_left hba.le (by positivity) hpow_le
      _ = (b - a) * (1 / 2 : ℝ) ^ (M + 1) := by rw [one_div, inv_pow, div_eq_mul_inv]
  rw [Real.dist_eq]
  exact (hdiff_le.trans hm_le).trans_lt (hM M le_rfl)

/-- Point `\ref{naturalmetric1}` (assuming only `v 0` is injective): Statistically independent
sequences in `[a, b]` (`a < b`) with continuous strictly increasing asymptotic distribution
functions are jointly naturally continuous. -/
theorem isJointlyNaturallyContinuousFamily_of_statisticallyIndependent_of_injective_zero
    {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv0_inj : Function.Injective (v 0)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    IsJointlyNaturallyContinuousFamily v :=
  ⟨indepSeqMetric hab hv0_inj hv hF_cont hF hF_mono hind,
    isNaturalMetric_indepSeqMetric hab hv0_inj hv hF_cont hF hF_mono hind,
    uniformContinuous_indepSeqMetric hab hv0_inj hv hF_cont hF hF_mono hind⟩

/-- Point `\ref{naturalmetric1}`: One-to-one statistically independent sequences in `[a, b]`
(`a < b`) with continuous strictly increasing asymptotic distribution functions are jointly
naturally continuous. -/
theorem isJointlyNaturallyContinuousFamily_of_statisticallyIndependent
    {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv_inj : ∀ k, Function.Injective (v k)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    IsJointlyNaturallyContinuousFamily v :=
  isJointlyNaturallyContinuousFamily_of_statisticallyIndependent_of_injective_zero
    hab (hv_inj 0) hv hF_cont hF hF_mono hind

/-! ### Point 31: Independence of Continuous Extensions $\tilde{v}_k$ -/

/-- Point 31: Let `d` be a totally bounded metric on `ℕ+` with a natural measure `P` on its
completion. If sequences `v k` in `[a, b]` (`a < b`) are `d`-uniformly continuous, have continuous
asymptotic distribution functions `F k`, and are statistically independent, then their continuous
extensions `seqExt X (v k)` are independent random variables under `P`. -/
theorem iIndepFun_seqExt_of_statisticallyIndependent
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv : ∀ k n, v k n ∈ Set.Icc a b)
    (hv_uc : ∀ k, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v k))
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    iIndepFun (fun k : ℕ ↦ seqExt X (v k)) P := by
  intro _ _ _ _ X
  have _ : IsProbabilityMeasure P := hP.1
  have hv_seq : ∀ k, IsSeqUniformlyContinuous X.emb (v k) := fun k ↦
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v k)).mpr (hv_uc k)
  have hF_meas : ∀ k, HasMeasureDistFun X (v k) (F k) := fun k x ↦ by
    have hcdf : ∀ t : ℝ, P.real (seqExt X (v k) ⁻¹' Set.Iio t) = F k t :=
      (hasAsymptoticDistFun_iff_cdf_seqExt_eq d hd P hP (hv_uc k) (hF_cont k)).mp (hF k)
    have hcont : ContinuousAt (fun t ↦ P.real (seqExt X (v k) ⁻¹' Set.Iio t)) x := by
      rw [show (fun t ↦ P.real (seqExt X (v k) ⁻¹' Set.Iio t)) = F k from funext hcdf]
      exact (hF_cont k).continuousAt
    have hm := measureDensityMeasurable_preimage_Iio_of_continuousAt X (hv_seq k) hcont
    exact ⟨hm.1, hm.2.trans (hcdf x)⟩
  have hm_indep : ∀ m : ℕ, iIndepFun (fun j : Fin m ↦ seqExt X (v j.1)) P := fun m ↦ by
    refine iIndepFun_seqExt_of_areMeasureIndependent X (fun j ↦ hv_seq j.1)
      (fun j ↦ hF_meas j.1) (fun j ↦ hF_cont j.1) fun x ↦ ?_
    have h_inter_meas : (⋂ j : Fin m, (v j.1) ⁻¹' Set.Iio (x j)) ∈ measureDensityMeasurable X :=
      measureDensityMeasurable_iInter X fun j ↦ (hF_meas j.1 (x j)).1
    have hd_eq := mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable X hP.2.1 h_inter_meas
    have hj := hasJointAsymptoticDistFun_prod_of_areStatisticallyIndependent hab
      (fun j : Fin m ↦ hv j.1) (fun j : Fin m ↦ hF j.1) (fun j : Fin m ↦ hF_cont j.1) (hind m)
    calc measureDensity X (⋂ j : Fin m, (v j.1) ⁻¹' Set.Iio (x j))
        = asymptoticDensity (⋂ j : Fin m, (v j.1) ⁻¹' Set.Iio (x j)) := hd_eq.2.symm
      _ = ∏ j : Fin m, F j.1 (x j) := (hj.2 x).2
      _ = ∏ j : Fin m, measureDensity X ((v j.1) ⁻¹' Set.Iio (x j)) :=
          Finset.prod_congr rfl fun j _ ↦ ((hF_meas j.1 (x j)).2).symm
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  let m : ℕ := S.sup id + 1
  let S' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 ∈ S
  have hfin_eq := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hm_indep m)) S'
    (sets := fun j : Fin m ↦ sets j.1) fun j hj ↦ hsets j.1 (Finset.mem_filter.mp hj).2
  have hinter_eq : (⋂ i ∈ S, seqExt X (v i) ⁻¹' sets i) =
      ⋂ j ∈ S', seqExt X (v j.1) ⁻¹' sets j.1 := by
    ext α
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h j hj; exact h j.1 hj
    · intro h i hi
      have hi_lt : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      exact h ⟨i, hi_lt⟩ hi
  have hprod_eq : (∏ j ∈ S', P (seqExt X (v j.1) ⁻¹' sets j.1)) =
      ∏ i ∈ S, P (seqExt X (v i) ⁻¹' sets i) := by
    refine Finset.prod_bij (fun j _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    have hi_lt : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    exact ⟨⟨i, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [hinter_eq, hfin_eq, hprod_eq]

/-- Point 31 specialized to `indepSeqMetric`: For any natural measure `P` on the completion of
`indepSeqMetric`, the continuous extensions `seqExt X (v k)` are independent random variables. -/
theorem iIndepFun_seqExt_indepSeqMetric {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv_inj : ∀ k, Function.Injective (v k)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (P : @Measure
      (@UniformSpace.Completion ℕ+
        (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).toUniformSpace)
      (completionMeasurableSpace (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)))
    (hP : IsNaturalMeasure (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind) P) :
    let d := indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind
    let hd := (isNaturalMetric_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).1
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    iIndepFun (fun k : ℕ ↦ seqExt X (v k)) P :=
  let d := indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind
  let hd := (isNaturalMetric_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).1
  iIndepFun_seqExt_of_statisticallyIndependent d hd P hP hab hv
    (uniformContinuous_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)
    hF_cont hF hind

end Papers.arxiv_2205_15365
