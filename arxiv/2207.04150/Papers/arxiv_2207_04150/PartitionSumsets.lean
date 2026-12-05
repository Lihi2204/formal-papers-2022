module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v1),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import PaperLib.GroupTheory.Amenable.SubgroupDensity
public import PaperLib.Topology.Algebra.Group.BohrCompactification
public import Papers.arxiv_2207_04150.Background
public import Papers.arxiv_2207_04150.RadonNikodym
public import Papers.arxiv_2207_04150.SecondCorrespondence

import PaperLib.Combinatorics.BohrRank.CompactBrauer
import PaperLib.Combinatorics.BohrRank.CompactSumsets
import PaperLib.Dynamics.Ergodic.SpatialKroneckerFactor
import PaperLib.Topology.Algebra.Group.DenseGroupRotation

/-!
# Bohr Sets in Partition Sumsets `φ₁(A_i) + φ₂(A_i) - φ₂(A_i)` (§8, Theorem 1.4, Theorem C)

Formalization of Section 8, Theorem 1.4 and its remarks, and Theorem C (`\label{th:ll}` (i)–(ii)) of
Griesmer–Le–Lê, *Bohr sets in sumsets II: countable abelian groups* (`arXiv:2207.04150v1`;
`main.tex`).

## Main declarations
* `prop_partition`, `lem_existence_mean_pullback`, `lem_H_G_mean`, `lem_H_G_nu_mu_counterexample`,
  `lem_H_G_nu_mu_repaired`, `lem_H_G_nu_mu_bohr`, `claim_S_support_subset_conv`: Section 8
  auxiliary results (`\label{prop:partition}`, `\label{lem:H_G_nu_mu}` with counterexample on `ℤ
  → ZMod 3`
  and exact `[K : K_H] / [G : H]` scaling law, and the double-integral convolution bound).
* `th_main_partition`, `th_main_partition_rado`, `th_main_partition_of_isEquiv_left`,
  `th_main_partition_of_isEquiv_right`, `not_th_main_partition_without_finiteIndex_second`:
  Theorem 1.4 (`\label{th:main-partition}`, valid for arbitrary discrete abelian groups without
  countability) and its accompanying remarks.
* `th_ll_part_i`, `exists_forall_finiteIndex_containsBohrSet_sub_add_image`, `th_ll_part_ii`:
  Theorem C (`\label{th:ll}` (i)–(ii)) of Le–Lê, including the uniform-cell quantification
  `∃ i, ∀ s ≠ 0` in part (ii).

## Source correspondence
`main.tex` lines 353–361, lines 422–448
(`\label{th:main-partition}` and remarks), and Section 8 (lines 1706–2169).

## Formalization notes
Lemma 8.4 (`\label{lem:H_G_nu_mu}`, lines 1963–2010) asserts `ρ_B^ν = ρ_B^μ` on `K_H = cl(τ(H))`
for an arbitrary compact dense image `K`, omitting the factor `[K : K_H] / [G : H]`. On `G = ℤ`,
`H = 2ℤ`, `K = ZMod 3`, `[K : K_H] = 1 ≠ 2 = [G : H]` (`lem_H_G_nu_mu_counterexample`). The exact
formula holds with factor `[K : K_H] / [G : H]` (`lem_H_G_nu_mu_repaired`), which equals `1` on
`K = AddBohrCompactification G` (`lem_H_G_nu_mu_bohr`). The sign discrepancy from Note 2 cancels
with equation `(eq:p2p1)` in Section 8 so Theorem 1.4 holds verbatim.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open TopologicalAddGroup hiding setIndicatorUCB
open scoped BoundedContinuousFunction BigOperators ENNReal Pointwise

universe u

/-! ### Private Auxiliary Helpers -/

private lemma haarRealConv_congr_ae {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f₁ f₂ g₁ g₂ : K → ℝ} (hf : f₁ =ᵐ[addHaarProb K] f₂) (hg : g₁ =ᵐ[addHaarProb K] g₂) (x : K) :
    haarRealConv f₁ g₁ x = haarRealConv f₂ g₂ x := by
  rw [haarRealConv_def, haarRealConv_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, (measurePreserving_sub_left_addHaarProb K x).quasiMeasurePreserving.ae hg]
    with y hfy hgy
  rw [hfy, hgy]

private lemma memLp_Icc_two {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp f 2 μ :=
  MemLp.of_bound hf_meas.aestronglyMeasurable 1 <| Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc x).1]; exact (hf_Icc x).2

private lemma integrable_of_Icc {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f μ :=
  (memLp_Icc_two hf_meas hf_Icc).integrable one_le_two

private lemma mul_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

private lemma haarRealConv_mem_Icc {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f g : K → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg_Icc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (x : K) :
    haarRealConv f g x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨haarRealConv_nonneg (Eventually.of_forall fun y ↦ (hf_Icc y).1)
      (Eventually.of_forall fun y ↦ (hg_Icc y).1) x, by
    rw [haarRealConv_def]
    exact (integral_mono (integrable_of_Icc (hf_meas.mul
        (hg_meas.comp (continuous_const.sub continuous_id).measurable))
        fun y ↦ mul_Icc (hf_Icc y) (hg_Icc _)) (integrable_const (1 : ℝ))
      fun y ↦ (mul_Icc (hf_Icc y) (hg_Icc _)).2).trans (by simp)⟩

private lemma integral_brauer_inner_eq {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ρ : K → ℝ) (a w b : K) :
    ∫ u, ρ a * ρ (w + u) * ρ (u + b) ∂(addHaarProb K) =
      ρ a * haarRealConv ρ (fun t ↦ ρ (-t)) (w - b) := by
  have h1 : (fun u ↦ ρ a * ρ (w + u) * ρ (u + b)) =
      fun u ↦ ρ a * (ρ (w + u) * ρ (u + b)) := funext fun _ ↦ mul_assoc _ _ _
  rw [h1, integral_const_mul]; congr 1; symm
  rw [haarRealConv_def, ← integral_addHaarProb_add_left w]
  refine integral_congr_ae <| Eventually.of_forall fun u ↦ ?_
  dsimp only; rw [show -(w - b - (w + u)) = u + b by abel]

private lemma range_id_eq_top (G : Type*) [AddCommGroup G] : (AddMonoidHom.id G).range = ⊤ :=
  (AddSubgroup.eq_top_iff' _).mpr fun g ↦ ⟨g, rfl⟩

private lemma mapDiscrete_id (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] :
    AddBohrCompactification.mapDiscrete (AddMonoidHom.id G) =
      ContinuousAddMonoidHom.id (AddBohrCompactification G) :=
  AddBohrCompactification.hom_ext <| ContinuousAddMonoidHom.ext fun g ↦ by simp

private lemma integrable_sum_of {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : (fun x ↦ f a x + ∑ i ∈ t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := rfl
    simp_rw [Finset.sum_insert ha, hadd]
    exact h1.add h2

private lemma integral_sum_of {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have h2 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha, ih h2] using integral_add h1 (integrable_sum_of t h2)

/-! ### Section 1: Auxiliary Lemmas for Partition Sumsets (§8) -/

section PartitionAux

/-- **Proposition 8.1 (`\label{prop:partition}`, `main.tex` L1736–1742)**: compact Brauer integral
theorem of Le–Lê (`\cite[Proposition 3.4]{ll}`): for `r, m₁, m₂ > 0`, there exist uniform
`k : ℕ`, `η > 0` such that for every compact Hausdorff Borel additive abelian group `K`, commuting
finite-index endomorphisms `φ₁, φ₂ : K →ₜ+ K` of indices `≤ m₁, m₂`, and measurable
`ρ : Fin r → K → [0, 1]` with `1 ≤ ∑ i, ρ i` a.e., some `i` has a Bohr-`(k, η)` set inside
`{w | 0 < ∬ ρ_i(φ₂ v) ρ_i(w + u) ρ_i(u + φ₁ v) du dv}`. -/
theorem prop_partition {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex],
        φ₁.comp φ₂ = φ₂.comp φ₁ →
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        ∀ (ρ : Fin r → K → ℝ),
          (∀ i, AEStronglyMeasurable (ρ i) (addHaarProb K)) →
          (∀ i, ∀ᵐ x ∂(addHaarProb K), ρ i x ∈ Set.Icc (0 : ℝ) 1) →
          (∀ᵐ x ∂(addHaarProb K), (1 : ℝ) ≤ ∑ i, ρ i x) →
          ∃ i : Fin r, ContainsBohrSetOfRank k η
            {w : K | 0 < ∫ v, ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v)
              ∂(addHaarProb K) ∂(addHaarProb K)} :=
  exists_containsBohrSetOfRank_brauer_integral.{u} hr hm₁ hm₂

/-- **Lemma 8.2 (`\label{lem:existence_mean_pullback}`, `main.tex` L1745–1811)**: every
left-invariant mean on a quotient `H = φ(G)` of a discrete abelian group pulls back to a
left-invariant mean on `G`. -/
theorem lem_existence_mean_pullback {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    {φ : G →+ H} (hφ : Surjective φ) {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    ∃ ν : Mean (Multiplicative G), ν.IsLeftInvariant ∧ pushforwardAddMean φ ν = μ :=
  exists_pushforwardAddMean_eq hφ hμ

/-- **Lemma 8.3 (`\label{lem:H_G_mean}`, `main.tex` L1842–1896)**: an invariant mean `μ` on a
finite-index subgroup `H ≤ G` extends uniquely to an invariant mean `ν` on `G` satisfying
`ν(f) = μ(f|_H) / [G : H]` for functions supported on `H`, and extremality of `μ` implies
extremality of `ν`. -/
theorem lem_H_G_mean {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (H : AddSubgroup G) [H.FiniteIndex] {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    ∃! ν : Mean (Multiplicative G), ν.IsLeftInvariant ∧
      (∀ f : UCB (Multiplicative G),
        (∀ x : Multiplicative G, x.toAdd ∉ H → (f : Multiplicative G →ᵇ ℝ) x = 0) →
          ν f = μ (UCB.restrictAddSubgroup H f) / (H.index : ℝ)) ∧
      (μ.IsExtremalLeftInvariant → ν.IsExtremalLeftInvariant) :=
  ⟨extendSubgroupMean H μ,
    ⟨isLeftInvariant_extendSubgroupMean H hμ,
      fun _ hf ↦ extendSubgroupMean_apply_of_vanish_compl H hμ hf,
      fun hm ↦ isExtremalLeftInvariant_extendSubgroupMean H hm⟩,
    fun _ ⟨hν, hval, _⟩ ↦ eq_extendSubgroupMean_of_vanish_compl H hν hval⟩

/-- **Formalization note 3 counterexample (`\label{lem:H_G_nu_mu}`, `main.tex` L1963–2010)**:
on `G = ℤ`, `H = 2ℤ`, and `K = ZMod 3` (where `[K : K_H] = 1 ≠ 2 = [G : H]`), the unscaled
equality `ρ_H^ν = ρ_H^μ` fails almost everywhere. -/
theorem lem_H_G_nu_mu_counterexample :
    let τ : ℤ →ₜ+ ZMod 3 := ⟨Int.castAddHom (ZMod 3), continuous_of_discreteTopology⟩
    let H : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)
    have _ : H.FiniteIndex := ⟨by
      have hidx : H.index = 2 := by simp [H]
      exact hidx ▸ two_ne_zero⟩
    ∃ (μ : Mean (Multiplicative H)), μ.IsLeftInvariant ∧
      ¬ (setRnDensity τ (extendSubgroupMean H μ) (H : Set ℤ) =ᵐ[addHaarProb (ZMod 3)]
        fun x ↦ by
          classical exact if hx : x ∈ closureImageAddSubgroup τ H then
            setRnDensity (restrictClosureImageHom τ H) μ (Subtype.val ⁻¹' (H : Set ℤ)) ⟨x, hx⟩
          else 0) :=
  exists_setRnDensity_extendSubgroupMean_ne_unscaled

/-- **Repaired Lemma 8.4 (`\label{lem:H_G_nu_mu}`, `main.tex` L1963–2010)**: exact Radon–Nikodym
scaling law `ρ_B^ν = ([K : K_H] / [G : H]) · ρ_B^μ` on `K_H = closure (τ '' H)` (and `0` outside)
for any dense-range `τ : G →ₜ+ K` and finite-index `H ≤ G`. -/
theorem lem_H_G_nu_mu_repaired {G K : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ) (H : AddSubgroup G) [H.FiniteIndex]
    {B : Set G} (hBH : B ⊆ (H : Set G)) {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    setRnDensity τ (extendSubgroupMean H μ) B =ᵐ[addHaarProb K]
      fun x ↦ by
        classical exact
          if hx : x ∈ closureImageAddSubgroup τ H then
            (((closureImageAddSubgroup τ H).toAddSubgroup.index : ℝ) / (H.index : ℝ)) *
              setRnDensity (restrictClosureImageHom τ H) μ (Subtype.val ⁻¹' B) ⟨x, hx⟩
          else 0 :=
  setRnDensity_extendSubgroupMean_ae_eq hτ H hBH hμ

/-- **Bohr-compactification specialization of Lemma 8.4**: on
`K = AddBohrCompactification G`, `[K : K_H] = [G : H]`, so `ρ_B^ν = ρ_B^μ` (extended by `0` outside
`K_H`) almost everywhere. -/
theorem lem_H_G_nu_mu_bohr {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (H : AddSubgroup G) [H.FiniteIndex] {B : Set G} (hBH : B ⊆ (H : Set G))
    {μ : Mean (Multiplicative H)} (hμ : μ.IsLeftInvariant) :
    setRnDensity (AddBohrCompactification.of G) (extendSubgroupMean H μ) B =ᵐ[
        addHaarProb (AddBohrCompactification G)]
      fun x ↦ by
        classical exact
          if hx : x ∈ closureImageAddSubgroup (AddBohrCompactification.of G) H then
            (setRnDensity (restrictClosureImageHom (AddBohrCompactification.of G) H) μ
              (Subtype.val ⁻¹' B) ⟨x, hx⟩)
          else 0 :=
  setRnDensity_extendSubgroupMean_ae_eq_bohr H hBH hμ

/-- **Claim 8.5 (`main.tex` L2077–2095)**: for commuting finite-index continuous endomorphisms
`φ₁, φ₂ : K →ₜ+ K` and measurable `[0, 1]`-valued `f, g, h : K → ℝ`,
`S(w) := ∬ f(φ₁(φ₂ v)) g(w + φ₂ u) h(-φ₂ u - φ₂(φ₁ v)) du dv` is bounded above by
`[K : φ₂(K)] · [K : (φ₁ ∘ φ₂)(K)] · (f * (g * h))(w)`. -/
theorem claim_S_support_subset_conv {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
    [φ₂.toAddMonoidHom.range.FiniteIndex] (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁)
    {f g h : K → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg_Icc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hh_Icc : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (w : K) :
    ∫ v, ∫ u, f (φ₁ (φ₂ v)) * g (w + φ₂ u) * h (-φ₂ u - φ₂ (φ₁ v))
      ∂(addHaarProb K) ∂(addHaarProb K) ≤
      (φ₂.toAddMonoidHom.range.index : ℝ) *
        ((φ₁.comp φ₂).toAddMonoidHom.range.index : ℝ) *
          haarRealConv f (haarRealConv g h) w := by
  let m := addHaarProb K
  let m₂ : ℝ := (φ₂.toAddMonoidHom.range.index : ℝ)
  let m₁₂ : ℝ := ((φ₁.comp φ₂).toAddMonoidHom.range.index : ℝ)
  have _ : (φ₁.comp φ₂).toAddMonoidHom.range.FiniteIndex := finiteIndex_comp φ₁ φ₂
  have hcomm_pt : ∀ v : K, φ₂ (φ₁ v) = φ₁ (φ₂ v) := fun v ↦ (DFunLike.congr_fun hcomm v).symm
  let S : Set K := (φ₂.toAddMonoidHom.range : Set K)
  have hS_meas : MeasurableSet S := (isClosed_range_of_continuous φ₂).measurableSet
  let p : K → ℝ := S.indicator fun y ↦ g (w + y)
  have hp_meas : Measurable p :=
    (hg_meas.comp (continuous_const.add continuous_id).measurable).indicator hS_meas
  have hp_Icc : ∀ y, p y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    dsimp only [p]; by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]; exact hg_Icc (w + y)
    · rw [Set.indicator_of_notMem hy]; exact ⟨le_rfl, zero_le_one⟩
  have hinner_eq : ∀ z : K,
      ∫ u, g (w + φ₂ u) * h (-φ₂ u - z) ∂m = m₂ * haarRealConv p h (-z) := fun z ↦ by
    have hq_meas : Measurable fun y : K ↦ g (w + y) * h (-y - z) :=
      (hg_meas.comp (continuous_const.add continuous_id).measurable).mul
        (hh_meas.comp (continuous_neg.sub continuous_const).measurable)
    rw [integral_comp_eq_index_mul_setIntegral φ₂ hq_meas.aestronglyMeasurable,
      ← integral_indicator hS_meas, haarRealConv_def]
    congr 1; refine integral_congr_ae <| Eventually.of_forall fun y ↦ ?_
    have hsub : -y - z = -z - y := by abel
    dsimp only [p]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hsub]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  have hconv_le : ∀ z : K, haarRealConv p h (-z) ≤ haarRealConv g h (w - z) := fun z ↦ by
    have hrhs : haarRealConv g h (w - z) = ∫ y, g (w + y) * h (-z - y) ∂m := by
      rw [haarRealConv_def, ← integral_addHaarProb_add_left w]
      refine integral_congr_ae <| Eventually.of_forall fun y ↦ ?_
      dsimp only; rw [show w - z - (w + y) = -z - y by abel]
    rw [haarRealConv_def, hrhs]
    refine integral_mono (integrable_of_Icc (hp_meas.mul
        (hh_meas.comp (continuous_const.sub continuous_id).measurable))
        fun y ↦ mul_Icc (hp_Icc y) (hh_Icc _))
      (integrable_of_Icc ((hg_meas.comp (continuous_const.add continuous_id).measurable).mul
        (hh_meas.comp (continuous_const.sub continuous_id).measurable))
        fun y ↦ mul_Icc (hg_Icc _) (hh_Icc _)) fun y ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hh_Icc _).1
    dsimp only [p]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; exact (hg_Icc _).1
  have hph_cont : Continuous fun z : K ↦ haarRealConv p h (-z) :=
    (continuous_haarRealConv (memLp_Icc_two hp_meas hp_Icc) (memLp_Icc_two hh_meas hh_Icc)).comp
      continuous_neg
  have hgh_cont : Continuous fun z : K ↦ haarRealConv g h (w - z) :=
    (continuous_haarRealConv (memLp_Icc_two hg_meas hg_Icc) (memLp_Icc_two hh_meas hh_Icc)).comp
      (continuous_const.sub continuous_id)
  have hrewrite : (fun v ↦ ∫ u, f (φ₁ (φ₂ v)) * g (w + φ₂ u) * h (-φ₂ u - φ₂ (φ₁ v)) ∂m) =
      fun v ↦ m₂ * (f ((φ₁.comp φ₂) v) * haarRealConv p h (-((φ₁.comp φ₂) v))) := funext fun v ↦ by
    have hpull : (fun u ↦ f (φ₁ (φ₂ v)) * g (w + φ₂ u) * h (-φ₂ u - φ₂ (φ₁ v))) =
        fun u ↦ f (φ₁ (φ₂ v)) * (g (w + φ₂ u) * h (-φ₂ u - φ₁ (φ₂ v))) := funext fun u ↦ by
      rw [hcomm_pt v, mul_assoc]
    rw [hpull, integral_const_mul, hinner_eq (φ₁ (φ₂ v))]
    change f (φ₁ (φ₂ v)) * (m₂ * haarRealConv p h (-(φ₁ (φ₂ v)))) =
      m₂ * (f (φ₁ (φ₂ v)) * haarRealConv p h (-(φ₁ (φ₂ v))))
    ring
  rw [hrewrite, integral_const_mul]
  have hint_lhs :
      Integrable (fun v ↦ f ((φ₁.comp φ₂) v) * haarRealConv p h (-((φ₁.comp φ₂) v))) m :=
    integrable_of_Icc ((hf_meas.comp (φ₁.comp φ₂).continuous.measurable).mul
      (hph_cont.comp (φ₁.comp φ₂).continuous).measurable)
      fun v ↦ mul_Icc (hf_Icc _) (haarRealConv_mem_Icc hp_meas hh_meas hp_Icc hh_Icc _)
  have hint_mid :
      Integrable (fun v ↦ f ((φ₁.comp φ₂) v) * haarRealConv g h (w - (φ₁.comp φ₂) v)) m :=
    integrable_of_Icc ((hf_meas.comp (φ₁.comp φ₂).continuous.measurable).mul
      (hgh_cont.comp (φ₁.comp φ₂).continuous).measurable)
      fun v ↦ mul_Icc (hf_Icc _) (haarRealConv_mem_Icc hg_meas hh_meas hg_Icc hh_Icc _)
  have hint_rhs : Integrable (fun z ↦ f z * haarRealConv g h (w - z)) m :=
    integrable_of_Icc (hf_meas.mul hgh_cont.measurable)
      fun z ↦ mul_Icc (hf_Icc _) (haarRealConv_mem_Icc hg_meas hh_meas hg_Icc hh_Icc _)
  calc m₂ * ∫ v, f ((φ₁.comp φ₂) v) * haarRealConv p h (-((φ₁.comp φ₂) v)) ∂m
      ≤ m₂ * ∫ v, f ((φ₁.comp φ₂) v) * haarRealConv g h (w - (φ₁.comp φ₂) v) ∂m :=
        mul_le_mul_of_nonneg_left (integral_mono hint_lhs hint_mid fun v ↦
          mul_le_mul_of_nonneg_left (hconv_le _) (hf_Icc _).1) (Nat.cast_nonneg _)
    _ ≤ m₂ * (m₁₂ * ∫ z, f z * haarRealConv g h (w - z) ∂m) :=
        mul_le_mul_of_nonneg_left (integral_comp_le_index_mul (φ₁.comp φ₂)
          (Eventually.of_forall fun z ↦ mul_nonneg (hf_Icc z).1
            (haarRealConv_mem_Icc hg_meas hh_meas hg_Icc hh_Icc _).1) hint_rhs) (Nat.cast_nonneg _)
    _ = m₂ * m₁₂ * haarRealConv f (haarRealConv g h) w := by rw [haarRealConv_def]; ring

end PartitionAux

/-! ### Section 2: Theorem 1.4 and Remarks -/

section MainPartition

private lemma closureImageAddSubgroup_range_eq_rangeClosedAddSubgroup {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (φ : G →+ G) :
    closureImageAddSubgroup (AddBohrCompactification.of G) φ.range =
      rangeClosedAddSubgroup (AddBohrCompactification.mapDiscrete φ) := by
  let τ := AddBohrCompactification.of G
  let φT := AddBohrCompactification.mapDiscrete φ
  have himg : τ '' (φ.range : Set G) = Set.range (φT ∘ τ) := by
    ext y; constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, AddBohrCompactification.mapDiscrete_of φ g⟩
    · rintro ⟨g, rfl⟩; exact ⟨φ g, ⟨g, rfl⟩, (AddBohrCompactification.mapDiscrete_of φ g).symm⟩
  refine SetLike.ext fun x ↦ ?_
  rw [mem_closureImageAddSubgroup_iff, mem_rangeClosedAddSubgroup_iff]
  constructor
  · intro hx
    have hsub : closure (τ '' (φ.range : Set G)) ⊆ (φT.toAddMonoidHom.range : Set _) :=
      (isClosed_range_of_continuous φT).closure_subset_iff.mpr (by
        rw [himg]; rintro _ ⟨g, rfl⟩; exact ⟨τ g, rfl⟩)
    exact hsub hx
  · rintro ⟨y, rfl⟩
    have hcl : φT y ∈ closure (φT '' Set.range τ) :=
      image_closure_subset_closure_image φT.continuous
        ⟨y, (AddBohrCompactification.denseRange_of G).closure_eq ▸ Set.mem_univ y, rfl⟩
    change φT y ∈ closure (τ '' (φ.range : Set G))
    rwa [himg, Set.range_comp]

private lemma mapDiscrete_finiteIndex_and_index_eq {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (φ : G →+ G) [φ.range.FiniteIndex] :
    (AddBohrCompactification.mapDiscrete φ).toAddMonoidHom.range.FiniteIndex ∧
      (AddBohrCompactification.mapDiscrete φ).toAddMonoidHom.range.index = φ.range.index := by
  have heq : (closureImageAddSubgroup (AddBohrCompactification.of G) φ.range).toAddSubgroup =
      (AddBohrCompactification.mapDiscrete φ).toAddMonoidHom.range := by
    ext x
    have h := congrArg (fun L : ClosedAddSubgroup (AddBohrCompactification G) ↦ x ∈ L)
      (closureImageAddSubgroup_range_eq_rangeClosedAddSubgroup φ)
    change (x ∈ (closureImageAddSubgroup (AddBohrCompactification.of G) φ.range).toAddSubgroup) =
      (x ∈ rangeClosedAddSubgroup (AddBohrCompactification.mapDiscrete φ)) at h
    rw [h, mem_rangeClosedAddSubgroup_iff, AddMonoidHom.mem_range]
    rfl
  have hfi := finiteIndex_closureImageAddSubgroup (AddBohrCompactification.denseRange_of G) φ.range
  have hidx := index_closureImageAddSubgroup_bohr φ.range
  rw [heq] at hfi hidx; exact ⟨hfi, hidx⟩

private lemma setRnDensity_congr_closedAddSubgroup {H K : Type*}
    [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {L₁ L₂ : ClosedAddSubgroup K} (hL : L₁ = L₂)
    (τ₁ : H →ₜ+ L₁) (τ₂ : H →ₜ+ L₂) (hτ : ∀ x : H, (τ₁ x : K) = (τ₂ x : K))
    (μ : Mean (Multiplicative H)) (S : Set H) (x : K) (hx₁ : x ∈ L₁) :
    setRnDensity τ₁ μ S ⟨x, hx₁⟩ = setRnDensity τ₂ μ S ⟨x, hL ▸ hx₁⟩ := by
  subst hL
  have hτ_eq : τ₁ = τ₂ := ContinuousAddMonoidHom.ext fun y ↦ Subtype.ext (hτ y)
  rw [hτ_eq]

private lemma setRnDensity_le_extendSubgroupMean_comp_ae {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (φ : G →+ G) [φ.range.FiniteIndex]
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    setRnDensity (AddBohrCompactification.of G) ν A ≤ᵐ[addHaarProb (AddBohrCompactification G)]
      fun x ↦ setRnDensity (AddBohrCompactification.of G)
        (extendSubgroupMean φ.range (pushforwardAddMean φ.rangeRestrict ν)) (φ '' A)
        (AddBohrCompactification.mapDiscrete φ x) := by
  let τ := AddBohrCompactification.of G
  let φT := AddBohrCompactification.mapDiscrete φ
  let μ := pushforwardAddMean φ.rangeRestrict ν
  have hμ : μ.IsLeftInvariant := hν.pushforwardAddMean φ.rangeRestrict_surjective
  have _ : φT.toAddMonoidHom.range.FiniteIndex := (mapDiscrete_finiteIndex_and_index_eq φ).1
  have hsub := closureImageAddSubgroup_range_eq_rangeClosedAddSubgroup φ
  have h1 := ae_comp_of_finiteIndex φT
    (lem_H_G_nu_mu_bohr φ.range (Set.image_subset_range φ A) hμ)
  have h2 := cor_right_containment_bohr φ hν A
  filter_upwards [h1, h2] with x hx1 hx2
  have hx_mem : φT x ∈ closureImageAddSubgroup τ φ.range := by
    rw [hsub, mem_rangeClosedAddSubgroup_iff]; exact ⟨x, rfl⟩
  dsimp only [Function.comp_apply] at hx1
  rw [hx1]
  split_ifs with hmem
  · have heq := setRnDensity_congr_closedAddSubgroup hsub (restrictClosureImageHom τ φ.range)
      (restrictRangeDenseHom τ φ φT (AddBohrCompactification.mapDiscrete_of φ))
      (fun y ↦ by rw [restrictClosureImageHom_apply, restrictRangeDenseHom_apply])
      μ (Subtype.val ⁻¹' (φ '' A)) (φT x) hmem
    exact hx2.2.trans_eq heq.symm
  · exact (hmem hx_mem).elim

private lemma subset_sumset_of_brauer_integral {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (φ₁ φ₂ : G →+ G) [φ₁.range.FiniteIndex] [φ₂.range.FiniteIndex]
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (hμ₂ : (pushforwardAddMean φ₂.rangeRestrict ν).IsExtremalLeftInvariant) (A : Set G) :
    AddBohrCompactification.of G ⁻¹'
      (AddBohrCompactification.mapDiscrete φ₂ ''
        {w : AddBohrCompactification G |
          0 < ∫ v, ∫ u,
            setRnDensity (AddBohrCompactification.of G) ν A
              (AddBohrCompactification.mapDiscrete φ₂ v) *
            setRnDensity (AddBohrCompactification.of G) ν A (w + u) *
            setRnDensity (AddBohrCompactification.of G) ν A
              (u + AddBohrCompactification.mapDiscrete φ₁ v)
            ∂(addHaarProb (AddBohrCompactification G))
            ∂(addHaarProb (AddBohrCompactification G))}) ⊆
      φ₁ '' A + φ₂ '' A - φ₂ '' A := by
  let K := AddBohrCompactification G
  let τ : G →ₜ+ K := AddBohrCompactification.of G
  let m : Measure K := addHaarProb K
  let φT₁ := AddBohrCompactification.mapDiscrete φ₁
  let φT₂ := AddBohrCompactification.mapDiscrete φ₂
  have _ : φT₁.toAddMonoidHom.range.FiniteIndex := (mapDiscrete_finiteIndex_and_index_eq φ₁).1
  have _ : φT₂.toAddMonoidHom.range.FiniteIndex := (mapDiscrete_finiteIndex_and_index_eq φ₂).1
  have hcommT : φT₁.comp φT₂ = φT₂.comp φT₁ := AddBohrCompactification.hom_ext <|
    ContinuousAddMonoidHom.ext fun g ↦ by
      have hg : φ₁ (φ₂ g) = φ₂ (φ₁ g) := DFunLike.congr_fun hcomm g
      simp [φT₁, φT₂, hg]
  let ν₁ := extendSubgroupMean φ₁.range (pushforwardAddMean φ₁.rangeRestrict ν)
  let ν₂ := extendSubgroupMean φ₂.range (pushforwardAddMean φ₂.rangeRestrict ν)
  have hν₁ : ν₁.IsLeftInvariant :=
    isLeftInvariant_extendSubgroupMean _ (hν.pushforwardAddMean φ₁.rangeRestrict_surjective)
  have hν₂ : ν₂.IsExtremalLeftInvariant := isExtremalLeftInvariant_extendSubgroupMean _ hμ₂
  let ρ := setRnDensity τ ν A
  let f := setRnDensity τ ν₁ (φ₁ '' A)
  let g := setRnDensity τ ν₂ (φ₂ '' A)
  let h : K → ℝ := fun z ↦ g (-z)
  have h_ae : setRnDensity τ ν₂.invConj (-(φ₂ '' A)) =ᵐ[m] h :=
    setRnDensity_neg_invConj_ae (AddBohrCompactification.denseRange_of G) hν₂.isLeftInvariant _
  have hf_ge : ρ ≤ᵐ[m] fun x ↦ f (φT₁ x) := setRnDensity_le_extendSubgroupMean_comp_ae φ₁ hν A
  have hg_ge : ρ ≤ᵐ[m] fun x ↦ g (φT₂ x) := setRnDensity_le_extendSubgroupMean_comp_ae φ₂ hν A
  have hR_le_S : ∀ w : K,
      ∫ v, ∫ u, ρ (φT₂ v) * ρ (w + u) * ρ (u + φT₁ v) ∂m ∂m ≤
        ∫ v, ∫ u, f (φT₁ (φT₂ v)) * g (φT₂ w + φT₂ u) * h (-φT₂ u - φT₂ (φT₁ v)) ∂m ∂m := by
    intro w
    have hρ_m := measurable_setRnDensity τ ν A
    have hρ_I := setRnDensity_mem_Icc τ ν A
    have hf_m := measurable_setRnDensity τ ν₁ (φ₁ '' A)
    have hf_I := setRnDensity_mem_Icc τ ν₁ (φ₁ '' A)
    have hg_m := measurable_setRnDensity τ ν₂ (φ₂ '' A)
    have hg_I := setRnDensity_mem_Icc τ ν₂ (φ₂ '' A)
    have hh_m : Measurable h := hg_m.comp continuous_neg.measurable
    have hh_I : ∀ z, h z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ hg_I (-z)
    have hint_L : Integrable (fun v ↦ ∫ u, ρ (φT₂ v) * ρ (w + u) * ρ (u + φT₁ v) ∂m) m := by
      have hbrauer : ∀ v : K, ∫ u, ρ (φT₂ v) * ρ (w + u) * ρ (u + φT₁ v) ∂m =
          ρ (φT₂ v) * haarRealConv ρ (fun t ↦ ρ (-t)) (w - φT₁ v) :=
        fun v ↦ integral_brauer_inner_eq ρ (φT₂ v) w (φT₁ v)
      simp_rw [hbrauer]
      have hF_c : Continuous fun v : K ↦ haarRealConv ρ (fun t ↦ ρ (-t)) (w - φT₁ v) :=
        (continuous_haarRealConv (memLp_Icc_two hρ_m hρ_I)
          ((memLp_Icc_two hρ_m hρ_I).comp_measurePreserving
            (Measure.measurePreserving_neg _))).comp (continuous_const.sub φT₁.continuous)
      exact integrable_of_Icc ((hρ_m.comp φT₂.continuous.measurable).mul hF_c.measurable)
        fun v ↦ mul_Icc (hρ_I _) (haarRealConv_mem_Icc hρ_m (hρ_m.comp continuous_neg.measurable)
          hρ_I (fun y ↦ hρ_I (-y)) _)
    have hint_R : Integrable (fun v ↦
        ∫ u, f (φT₁ (φT₂ v)) * g (φT₂ w + φT₂ u) * h (-φT₂ u - φT₂ (φT₁ v)) ∂m) m := by
      let S : Set K := (φT₂.toAddMonoidHom.range : Set K)
      have hS_m : MeasurableSet S := (isClosed_range_of_continuous φT₂).measurableSet
      let p : K → ℝ := S.indicator fun y ↦ g (φT₂ w + y)
      have hp_m : Measurable p :=
        (hg_m.comp (continuous_const.add continuous_id).measurable).indicator hS_m
      have hp_I : ∀ y, p y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
        dsimp only [p]; by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy]; exact hg_I (φT₂ w + y)
        · rw [Set.indicator_of_notMem hy]; exact ⟨le_rfl, zero_le_one⟩
      have hinner : ∀ v : K,
          ∫ u, f (φT₁ (φT₂ v)) * g (φT₂ w + φT₂ u) * h (-φT₂ u - φT₂ (φT₁ v)) ∂m =
            (φT₂.toAddMonoidHom.range.index : ℝ) *
              (f (φT₁ (φT₂ v)) * haarRealConv p h (-(φT₂ (φT₁ v)))) := fun v ↦ by
        have hq_m : Measurable fun y : K ↦ g (φT₂ w + y) * h (-y - φT₂ (φT₁ v)) :=
          (hg_m.comp (continuous_const.add continuous_id).measurable).mul
            (hh_m.comp (continuous_neg.sub continuous_const).measurable)
        rw [show (fun u ↦ f (φT₁ (φT₂ v)) * g (φT₂ w + φT₂ u) * h (-φT₂ u - φT₂ (φT₁ v))) =
            fun u ↦ f (φT₁ (φT₂ v)) * (g (φT₂ w + φT₂ u) * h (-φT₂ u - φT₂ (φT₁ v)))
            from funext fun u ↦ mul_assoc _ _ _, integral_const_mul,
          integral_comp_eq_index_mul_setIntegral φT₂ hq_m.aestronglyMeasurable,
          ← integral_indicator hS_m, haarRealConv_def]
        have heq : ∫ y, S.indicator (fun y ↦ g (φT₂ w + y) * h (-y - φT₂ (φT₁ v))) y ∂m =
            ∫ y, p y * h (-(φT₂ (φT₁ v)) - y) ∂m :=
          integral_congr_ae <| Eventually.of_forall fun y ↦ by
            have hsub : -y - φT₂ (φT₁ v) = -(φT₂ (φT₁ v)) - y := by abel
            dsimp only [p]
            by_cases hy : y ∈ S
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hsub]
            · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
        rw [heq]; ring
      simp_rw [hinner]
      exact (integrable_of_Icc
        ((hf_m.comp (φT₁.comp φT₂).continuous.measurable).mul
          (((continuous_haarRealConv (memLp_Icc_two hp_m hp_I)
            (memLp_Icc_two hh_m hh_I)).comp continuous_neg).comp
              (φT₂.comp φT₁).continuous).measurable)
        fun v ↦ mul_Icc (hf_I _) (haarRealConv_mem_Icc hp_m hh_m hp_I hh_I _)).const_mul _
    refine integral_mono_ae hint_L hint_R ?_
    filter_upwards [(quasiMeasurePreserving_of_finiteIndex φT₂).ae hf_ge] with v hv
    refine integral_mono_ae
      (integrable_of_Icc ((measurable_const.mul
        (hρ_m.comp (continuous_const.add continuous_id).measurable)).mul
        (hρ_m.comp (continuous_id.add continuous_const).measurable))
        fun u ↦ mul_Icc (mul_Icc (hρ_I _) (hρ_I _)) (hρ_I _))
      (integrable_of_Icc ((measurable_const.mul
        (hg_m.comp (continuous_const.add φT₂.continuous).measurable)).mul
        (hh_m.comp (φT₂.continuous.neg.sub continuous_const).measurable))
        fun u ↦ mul_Icc (mul_Icc (hf_I _) (hg_I _)) (hh_I _)) ?_
    filter_upwards [(measurePreserving_add_left m w).quasiMeasurePreserving.ae hg_ge,
      (measurePreserving_add_right m (φT₁ v)).quasiMeasurePreserving.ae hg_ge] with u hu1 hu2
    have h_eq : h (-φT₂ u - φT₂ (φT₁ v)) = g (φT₂ (u + φT₁ v)) := by
      dsimp only [h]; rw [map_add]; congr 1; abel
    rw [h_eq, ← map_add]
    exact mul_le_mul (mul_le_mul hv hu1 (hρ_I _).1 (hf_I _).1) hu2 (hρ_I _).1
      (mul_nonneg (hf_I _).1 (hg_I _).1)
  rintro x ⟨w, hw_pos, hwx⟩
  have hS_pos : 0 < haarRealConv f (haarRealConv g h) (τ x) := by
    have hbound := (hR_le_S w).trans <|
      claim_S_support_subset_conv φT₁ φT₂ hcommT
        (measurable_setRnDensity τ ν₁ (φ₁ '' A)) (measurable_setRnDensity τ ν₂ (φ₂ '' A))
        ((measurable_setRnDensity τ ν₂ (φ₂ '' A)).comp continuous_neg.measurable)
        (setRnDensity_mem_Icc τ ν₁ (φ₁ '' A)) (setRnDensity_mem_Icc τ ν₂ (φ₂ '' A))
        (fun z ↦ setRnDensity_mem_Icc τ ν₂ (φ₂ '' A) (-z)) (φT₂ w)
    rw [hwx] at hbound
    exact pos_of_mul_pos_right (lt_of_lt_of_le hw_pos hbound) (by positivity)
  have hconv_orig : haarRealConv f (haarRealConv g h) (τ x) =
      haarRealConv (setRnDensity τ ν₁ (φ₁ '' A))
        (haarRealConv (setRnDensity τ ν₂ (φ₂ '' A))
          (setRnDensity τ ν₂.invConj (-(φ₂ '' A)))) (τ x) :=
    haarRealConv_congr_ae EventuallyEq.rfl
      (Eventually.of_forall fun z ↦ haarRealConv_congr_ae EventuallyEq.rfl h_ae.symm z) (τ x)
  rw [hconv_orig] at hS_pos
  exact prop_correspondence_principle_bohr_repaired (φ₁ '' A) (φ₂ '' A) hν₁ hν₂ hS_pos

/-- **Theorem 1.4 (`\label{th:main-partition}`, `main.tex` L422–429, L2046–2169)**:
for any `r, m₁, m₂ > 0`, there exist `k : ℕ` and `η > 0` depending only on `r, m₁, m₂` such that
for EVERY discrete additive abelian group `G` (without countability assumptions), EVERY pair of
commuting endomorphisms `φ₁, φ₂ : G →+ G` with finite-index images of indices `≤ m₁, m₂`, and
EVERY finite cover `G = ⋃ i : Fin r, A i`, there exists `i : Fin r` such that
`φ₁ '' A i + φ₂ '' A i - φ₂ '' A i` contains a Bohr-`(k, η)` set. -/
theorem th_main_partition {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {G : Type u} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
        (φ₁ φ₂ : G →+ G) [φ₁.range.FiniteIndex] [φ₂.range.FiniteIndex],
        φ₁.comp φ₂ = φ₂.comp φ₁ →
        φ₁.range.index ≤ m₁ →
        φ₂.range.index ≤ m₂ →
        ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' A i + φ₂ '' A i - φ₂ '' A i) := by
  obtain ⟨k₀, η₀, hη₀, hpart⟩ := prop_partition.{u} hr hm₁ hm₂
  refine ⟨bohrImageRankBound k₀ η₀ m₂, Real.sqrt 2, Real.sqrt_pos.mpr two_pos, ?_⟩
  intro G _ _ _ φ₁ φ₂ _ _ hcomm hm₁_le hm₂_le A hcover
  obtain ⟨μ, hμ_ext, -⟩ :=
    Mean.exists_isExtremalLeftInvariant_apply_eq_sSup (0 : UCB (Multiplicative φ₂.range))
  obtain ⟨ν, hν, hpush⟩ :=
    lem_existence_mean_pullback φ₂.rangeRestrict_surjective hμ_ext.isLeftInvariant
  let K := AddBohrCompactification G
  let τ : G →ₜ+ K := AddBohrCompactification.of G
  let φT₁ := AddBohrCompactification.mapDiscrete φ₁
  let φT₂ := AddBohrCompactification.mapDiscrete φ₂
  have hfi₁ := mapDiscrete_finiteIndex_and_index_eq φ₁
  have hfi₂ := mapDiscrete_finiteIndex_and_index_eq φ₂
  have _ : φT₁.toAddMonoidHom.range.FiniteIndex := hfi₁.1
  have _ : φT₂.toAddMonoidHom.range.FiniteIndex := hfi₂.1
  have hcommT : φT₁.comp φT₂ = φT₂.comp φT₁ := AddBohrCompactification.hom_ext <|
    ContinuousAddMonoidHom.ext fun g ↦ by
      have hg : φ₁ (φ₂ g) = φ₂ (φ₁ g) := DFunLike.congr_fun hcomm g
      simp [φT₁, φT₂, hg]
  obtain ⟨i, hi_bohr⟩ := hpart φT₁ φT₂ hcommT (hfi₁.2.le.trans hm₁_le) (hfi₂.2.le.trans hm₂_le)
    (fun j ↦ setRnDensity τ ν (A j))
    (fun j ↦ (measurable_setRnDensity τ ν (A j)).aestronglyMeasurable)
    (fun j ↦ Eventually.of_forall (setRnDensity_mem_Icc τ ν (A j)))
    (cor_sum_rho_1_cover (AddBohrCompactification.denseRange_of G) hν hcover)
  have himg := hi_bohr.image_of_finiteIndex φT₂ (hfi₂.2.le.trans hm₂_le)
  refine ⟨i, (himg.preimage τ.toAddMonoidHom τ.continuous).mono le_rfl
    (Real.sqrt_pos.mpr two_pos) le_rfl ?_⟩
  exact subset_sumset_of_brauer_integral φ₁ φ₂ hcomm hν (hpush ▸ hμ_ext) (A i)

private lemma not_containsBohrSet_singleton_zero_of_infinite {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [Infinite G] : ¬ ContainsBohrSet ({0} : Set G) := by
  rintro ⟨k, η, hB⟩
  obtain ⟨S, -, hScov⟩ := exists_finset_translates_cover_of_containsBohrSetOfRank hB
  have hSuniv : (S : Set G) = Set.univ := by simpa [Set.add_singleton] using hScov
  exact Set.infinite_univ (hSuniv ▸ S.finite_toSet)

/-- **Remark after Theorem 1.4 (`main.tex` L435)**: partition regularity of
`φ₁(x) + φ₂(y) - φ₂(z) = 0` over `G \ {0}` in any infinite discrete abelian group `G`. -/
theorem th_main_partition_rado {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Infinite G] (φ₁ φ₂ : G →+ G) [φ₁.range.FiniteIndex]
    [φ₂.range.FiniteIndex] (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) {r : ℕ} {A : Fin r → Set G}
    (h0 : ∀ i, (0 : G) ∉ A i) (hcover : ∀ g : G, g ≠ 0 → ∃ i : Fin r, g ∈ A i) :
    ∃ (i : Fin r) (x y z : G),
      x ∈ A i ∧ y ∈ A i ∧ z ∈ A i ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ φ₁ x + φ₂ y - φ₂ z = 0 := by
  obtain ⟨k, η, -, hmain⟩ := th_main_partition (Nat.succ_pos r)
    (AddSubgroup.index_pos (H := φ₁.range)) (AddSubgroup.index_pos (H := φ₂.range))
  let A' : Fin (r + 1) → Set G := Fin.cons ({0} : Set G) A
  have hcov' : (⋃ j : Fin (r + 1), A' j) = Set.univ := Set.eq_univ_iff_forall.mpr fun g ↦ by
    by_cases hg : g = 0
    · exact Set.mem_iUnion.mpr ⟨0, by simp [A', hg]⟩
    · obtain ⟨i, hi⟩ := hcover g hg
      exact Set.mem_iUnion.mpr ⟨i.succ, by simpa [A'] using hi⟩
  obtain ⟨j, hj⟩ := hmain φ₁ φ₂ hcomm le_rfl le_rfl A' hcov'
  refine Fin.cases ?_ (fun i hi ↦ ?_) j hj
  · intro hbohr0
    have hzero : φ₁ '' A' 0 + φ₂ '' A' 0 - φ₂ '' A' 0 = {0} := by ext g; simp [A']
    rw [hzero] at hbohr0
    exact (not_containsBohrSet_singleton_zero_of_infinite ⟨k, η, hbohr0⟩).elim
  · have hmem0 : (0 : G) ∈ φ₁ '' A i + φ₂ '' A i - φ₂ '' A i :=
      ContainsBohrSet.zero_mem ⟨k, η, by simpa [A'] using hi⟩
    rcases hmem0 with ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, hxyz⟩
    exact ⟨i, x, y, z, hx, hy, hz, fun h ↦ h0 i (h ▸ hx), fun h ↦ h0 i (h ▸ hy),
      fun h ↦ h0 i (h ▸ hz), hxyz⟩

private lemma finiteIndex_and_index_comp_equiv {G : Type*} [AddCommGroup G]
    (e : G ≃+ G) (φ : G →+ G) [φ.range.FiniteIndex] :
    (e.toAddMonoidHom.comp φ).range.FiniteIndex ∧
      (e.toAddMonoidHom.comp φ).range.index = φ.range.index := by
  let H₁ := (e.toAddMonoidHom.comp φ).range
  let H₂ := φ.range
  let f₁ : G ⧸ H₁ →+ G ⧸ H₂ := QuotientAddGroup.map H₁ H₂ e.symm.toAddMonoidHom <| by
    rintro _ ⟨x, rfl⟩; exact ⟨x, by simp⟩
  let f₂ : G ⧸ H₂ →+ G ⧸ H₁ := QuotientAddGroup.map H₂ H₁ e.toAddMonoidHom <| by
    rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩
  let qEquiv : G ⧸ H₁ ≃ G ⧸ H₂ :=
    { toFun := f₁, invFun := f₂
      left_inv := fun q ↦ QuotientAddGroup.induction_on q fun x ↦ by
        change QuotientAddGroup.mk (e (e.symm x)) = QuotientAddGroup.mk x; simp
      right_inv := fun q ↦ QuotientAddGroup.induction_on q fun x ↦ by
        change QuotientAddGroup.mk (e.symm (e x)) = QuotientAddGroup.mk x; simp }
  have _ : Finite (G ⧸ H₂) := AddSubgroup.finite_quotient_of_finiteIndex
  have _ : Finite (G ⧸ H₁) := Finite.of_equiv (G ⧸ H₂) qEquiv.symm
  refine ⟨AddSubgroup.finiteIndex_of_finite_quotient, ?_⟩
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card, Nat.card_congr qEquiv]

/-- **Remark after Theorem 1.4 (`main.tex` L443, left automorphism)**: commutativity of `φ₁, φ₂`
can be dropped when `φ₁` is an automorphism of `G`. -/
theorem th_main_partition_of_isEquiv_left {r m₂ : ℕ} (hr : 0 < r) (hm₂ : 0 < m₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {G : Type u} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
        (φ₁ : G ≃+ G) (φ₂ : G →+ G) [φ₂.range.FiniteIndex],
        φ₂.range.index ≤ m₂ →
        ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' A i + φ₂ '' A i - φ₂ '' A i) := by
  obtain ⟨k, η, hη, hmain⟩ := th_main_partition.{u} hr one_pos hm₂
  refine ⟨k, η, hη, ?_⟩
  intro G _ _ _ φ₁ φ₂ _ hm₂_le A hcover
  let ψ₁ : G →+ G := AddMonoidHom.id G
  let ψ₂ : G →+ G := φ₁.symm.toAddMonoidHom.comp φ₂
  have hfi₁ : ψ₁.range.FiniteIndex := by rw [range_id_eq_top]; infer_instance
  have hidx₁ : ψ₁.range.index ≤ 1 := by rw [range_id_eq_top, AddSubgroup.index_top]
  have hfi₂ := finiteIndex_and_index_comp_equiv φ₁.symm φ₂
  have _ : ψ₁.range.FiniteIndex := hfi₁
  have _ : ψ₂.range.FiniteIndex := hfi₂.1
  obtain ⟨i, hi⟩ := hmain ψ₁ ψ₂ rfl hidx₁ (hfi₂.2.le.trans hm₂_le) A hcover
  obtain ⟨B, hB, hBsub⟩ := containsBohrSetOfRank_iff_exists_subset.mp hi
  let e : G ≃ₜ+ G :=
    { toAddEquiv := φ₁, continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine ⟨i, containsBohrSetOfRank_iff_exists_subset.mpr ⟨e '' B, hB.addEquiv_image e, ?_⟩⟩
  rintro _ ⟨x, hxB, rfl⟩
  rcases hBsub hxB with ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, rfl⟩
  have heq : e (ψ₁ a₁ + ψ₂ a₂ - ψ₂ a₃) = φ₁ a₁ + φ₂ a₂ - φ₂ a₃ := by
    simp [e, ψ₁, ψ₂, map_sub, map_add]
  rw [heq]; exact Set.sub_mem_sub (Set.add_mem_add ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩) ⟨a₃, ha₃, rfl⟩

/-- **Remark after Theorem 1.4 (`main.tex` L443, right automorphism)**: commutativity of `φ₁, φ₂`
can be dropped when `φ₂` is an automorphism of `G`. -/
theorem th_main_partition_of_isEquiv_right {r m₁ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {G : Type u} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
        (φ₁ : G →+ G) (φ₂ : G ≃+ G) [φ₁.range.FiniteIndex],
        φ₁.range.index ≤ m₁ →
        ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' A i + φ₂ '' A i - φ₂ '' A i) := by
  obtain ⟨k, η, hη, hmain⟩ := th_main_partition.{u} hr hm₁ one_pos
  refine ⟨k, η, hη, ?_⟩
  intro G _ _ _ φ₁ φ₂ _ hm₁_le A hcover
  let ψ₁ : G →+ G := φ₂.symm.toAddMonoidHom.comp φ₁
  let ψ₂ : G →+ G := AddMonoidHom.id G
  have hfi₁ := finiteIndex_and_index_comp_equiv φ₂.symm φ₁
  have hfi₂ : ψ₂.range.FiniteIndex := by rw [range_id_eq_top]; infer_instance
  have hidx₂ : ψ₂.range.index ≤ 1 := by rw [range_id_eq_top, AddSubgroup.index_top]
  have _ : ψ₁.range.FiniteIndex := hfi₁.1
  have _ : ψ₂.range.FiniteIndex := hfi₂
  obtain ⟨i, hi⟩ := hmain ψ₁ ψ₂ rfl (hfi₁.2.le.trans hm₁_le) hidx₂ A hcover
  obtain ⟨B, hB, hBsub⟩ := containsBohrSetOfRank_iff_exists_subset.mp hi
  let e : G ≃ₜ+ G :=
    { toAddEquiv := φ₂, continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine ⟨i, containsBohrSetOfRank_iff_exists_subset.mpr ⟨e '' B, hB.addEquiv_image e, ?_⟩⟩
  rintro _ ⟨x, hxB, rfl⟩
  rcases hBsub hxB with ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, rfl⟩
  have heq : e (ψ₁ a₁ + ψ₂ a₂ - ψ₂ a₃) = φ₁ a₁ + φ₂ a₂ - φ₂ a₃ := by
    simp [e, ψ₁, ψ₂, map_sub, map_add]
  rw [heq]; exact Set.sub_mem_sub (Set.add_mem_add ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩) ⟨a₃, ha₃, rfl⟩

/-- **Remark after Theorem 1.4 (`main.tex` L439)**: the finite-index hypothesis on `φ₂` cannot be
omitted: on `G = ℤ` with `φ₁ = id`, `φ₂ = 0`, and the 3-cell partition `{0} ∪ {n > 0} ∪ {n < 0}`,
no cell satisfies `ContainsBohrSet (φ₁ '' A i + φ₂ '' A i - φ₂ '' A i)`. -/
theorem not_th_main_partition_without_finiteIndex_second :
    let φ₁ : ℤ →+ ℤ := AddMonoidHom.id ℤ
    let φ₂ : ℤ →+ ℤ := 0
    ∃ A : Fin 3 → Set ℤ, (⋃ i, A i) = Set.univ ∧ φ₁.comp φ₂ = φ₂.comp φ₁ ∧
      φ₁.range.FiniteIndex ∧
      ∀ i : Fin 3, ¬ ContainsBohrSet (φ₁ '' A i + φ₂ '' A i - φ₂ '' A i) := by
  intro φ₁ φ₂
  let A : Fin 3 → Set ℤ := ![{0}, {n : ℤ | 0 < n}, {n : ℤ | n < 0}]
  have hcov : (⋃ i, A i) = Set.univ := Set.eq_univ_iff_forall.mpr fun n ↦ by
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · exact Set.mem_iUnion.mpr ⟨2, hlt⟩
    · exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨1, hgt⟩
  have hfi₁ : φ₁.range.FiniteIndex := by rw [range_id_eq_top]; infer_instance
  refine ⟨A, hcov, by ext; simp [φ₁, φ₂], hfi₁, fun i hB ↦ ?_⟩
  have h0_img : ∀ j : Fin 3, φ₂ '' A j = {0} := fun j ↦ by
    have hne : (A j).Nonempty := by
      fin_cases j
      · exact ⟨0, by simp [A]⟩
      · exact ⟨1, by simp [A]⟩
      · exact ⟨-1, by simp [A]⟩
    ext x; simp only [Set.mem_image, Set.mem_singleton_iff, φ₂, AddMonoidHom.zero_apply]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨y, hy⟩ := hne; ⟨y, hy, h.symm⟩⟩
  have hsimp : φ₁ '' A i + φ₂ '' A i - φ₂ '' A i = A i := by
    rw [h0_img i]; ext x; simp [φ₁]
  rw [hsimp] at hB
  fin_cases i
  · exact not_containsBohrSet_singleton_zero_of_infinite hB
  · exact lt_irrefl (0 : ℤ) hB.zero_mem
  · exact lt_irrefl (0 : ℤ) hB.zero_mem

end MainPartition

/-! ### Section 3: Theorem C (`\label{th:ll}` (i)–(ii)) (§1.1) -/

section TheoremLL

/-- **Theorem C (`\label{th:ll}` (i), `main.tex` L353–355, Le–Lê `\cite[Theorem 1.4(i)]{ll}`)**:
for nonzero `s₁, s₂ : ℤ` and `r > 0`, there exist `k : ℕ`, `η > 0` depending only on `s₁, s₂, r`
such that for every cover `ℤ = ⋃ i : Fin r, A i`, some `s₁ • A i + s₂ • A i - s₂ • A i` contains a
Bohr-`(k, η)` set. -/
theorem th_ll_part_i {s₁ s₂ : ℤ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) {r : ℕ} (hr : 0 < r) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ (A : Fin r → Set ℤ), (⋃ i, A i) = Set.univ →
        ∃ i : Fin r, ContainsBohrSetOfRank k η
          ((fun n : ℤ ↦ s₁ * n) '' A i + (fun n : ℤ ↦ s₂ * n) '' A i -
            (fun n : ℤ ↦ s₂ * n) '' A i) := by
  obtain ⟨k, η, hη, hmain⟩ :=
    th_main_partition.{0} hr (Int.natAbs_pos.mpr hs₁) (Int.natAbs_pos.mpr hs₂)
  refine ⟨k, η, hη, fun A hcover ↦ ?_⟩
  let φ₁ : ℤ →+ ℤ := AddMonoidHom.mulLeft s₁
  let φ₂ : ℤ →+ ℤ := AddMonoidHom.mulLeft s₂
  have hrng (s : ℤ) : (AddMonoidHom.mulLeft s).range = AddSubgroup.zmultiples s := by
    ext x; simp [AddSubgroup.mem_zmultiples_iff, mul_comm]
  have hidx₁ : φ₁.range.index = s₁.natAbs := by simp [φ₁, hrng]
  have hidx₂ : φ₂.range.index = s₂.natAbs := by simp [φ₂, hrng]
  have _ : φ₁.range.FiniteIndex := ⟨hidx₁ ▸ Int.natAbs_ne_zero.mpr hs₁⟩
  have _ : φ₂.range.FiniteIndex := ⟨hidx₂ ▸ Int.natAbs_ne_zero.mpr hs₂⟩
  have hcomm : φ₁.comp φ₂ = φ₂.comp φ₁ := AddMonoidHom.ext fun n ↦ by
    change s₁ * (s₂ * n) = s₂ * (s₁ * n); ring
  exact hmain φ₁ φ₂ hcomm hidx₁.le hidx₂.le A hcover

private lemma containsBohrSet_of_continuous_pos_at_zero {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    {R : K → ℝ} (hR_cont : Continuous R) (hR0 : 0 < R 0) :
    ContainsBohrSet {w : K | 0 < R w} := by
  classical
  let RC : C(K, ℂ) := ⟨fun w ↦ (R w : ℂ), Complex.continuous_ofReal.comp hR_cont⟩
  set δ : ℝ := R 0 / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  have hmem : RC ∈ closure
      ((Submodule.span ℂ (Set.range
        (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ)))) : Set C(K, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, MeasureTheory.continuousMap_span_dense_in_C]
    exact trivial
  obtain ⟨p, hp_span, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  rw [dist_eq_norm] at hdist
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp_span
  let Λ : Finset (PontryaginDual (Multiplicative K)) := c.support
  set M : ℝ := ∑ γ ∈ Λ, ‖c γ‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set η : ℝ := δ / (M + 1)
  have hη : 0 < η := div_pos hδ (by linarith)
  refine ⟨Λ.card, η, hη, Λ, le_rfl, fun w hw ↦ ?_⟩
  have hpw : ∀ z : K, (c.sum fun γ a ↦ a • haarCharacterCMap γ) z =
      ∑ γ ∈ Λ, c γ * (γ (Multiplicative.ofAdd z) : ℂ) := fun z ↦ by
    simp [Finsupp.sum, Λ, ContinuousMap.coe_sum, haarCharacterCMap_apply]
  have hdiff_p : ‖(c.sum fun γ a ↦ a • haarCharacterCMap γ) w -
      (c.sum fun γ a ↦ a • haarCharacterCMap γ) 0‖ < δ := by
    rw [hpw w, hpw 0, ← Finset.sum_sub_distrib]
    calc ‖∑ γ ∈ Λ, (c γ * (γ (Multiplicative.ofAdd w) : ℂ) -
            c γ * (γ (Multiplicative.ofAdd (0 : K)) : ℂ))‖
        ≤ ∑ γ ∈ Λ, ‖c γ * ((γ (Multiplicative.ofAdd w) : ℂ) - 1)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun γ _ ↦ ?_)
          congr 1; simp [mul_sub]
      _ = ∑ γ ∈ Λ, ‖c γ‖ * ‖(γ (Multiplicative.ofAdd w) : ℂ) - 1‖ := by simp_rw [norm_mul]
      _ ≤ ∑ γ ∈ Λ, ‖c γ‖ * η := Finset.sum_le_sum fun γ hγ ↦
          mul_le_mul_of_nonneg_left ((mem_bohrSet.mp hw γ hγ).le) (norm_nonneg _)
      _ = M * η := (Finset.sum_mul _ _ _).symm
      _ < (M + 1) * η := by nlinarith
      _ = δ := mul_div_cancel₀ δ (by linarith)
  have hnorm_w : ‖RC w - (c.sum fun γ a ↦ a • haarCharacterCMap γ) w‖ < δ :=
    (ContinuousMap.norm_coe_le_norm (RC - c.sum fun γ a ↦ a • haarCharacterCMap γ) w).trans_lt
      hdist
  have hnorm_0 : ‖(c.sum fun γ a ↦ a • haarCharacterCMap γ) 0 - RC 0‖ < δ := by
    rw [norm_sub_rev]
    exact (ContinuousMap.norm_coe_le_norm (RC - c.sum fun γ a ↦ a • haarCharacterCMap γ)
      0).trans_lt hdist
  have hR_diff : |R w - R 0| < R 0 := by
    have htri : ‖RC w - RC 0‖ < 3 * δ := by
      have heq : RC w - RC 0 =
          (RC w - (c.sum fun γ a ↦ a • haarCharacterCMap γ) w) +
          ((c.sum fun γ a ↦ a • haarCharacterCMap γ) w -
            (c.sum fun γ a ↦ a • haarCharacterCMap γ) 0) +
          ((c.sum fun γ a ↦ a • haarCharacterCMap γ) 0 - RC 0) := by ring
      rw [heq]
      linarith [norm_add_le
        ((RC w - (c.sum fun γ a ↦ a • haarCharacterCMap γ) w) +
          ((c.sum fun γ a ↦ a • haarCharacterCMap γ) w -
            (c.sum fun γ a ↦ a • haarCharacterCMap γ) 0))
        ((c.sum fun γ a ↦ a • haarCharacterCMap γ) 0 - RC 0),
        norm_add_le (RC w - (c.sum fun γ a ↦ a • haarCharacterCMap γ) w)
          ((c.sum fun γ a ↦ a • haarCharacterCMap γ) w -
            (c.sum fun γ a ↦ a • haarCharacterCMap γ) 0)]
    have hcoe : ‖RC w - RC 0‖ = |R w - R 0| := by
      change ‖(R w : ℂ) - (R 0 : ℂ)‖ = _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hcoe, hδ_def] at htri; linarith
  change 0 < R w; linarith [(abs_lt.mp hR_diff).1]

private lemma isExtremalLeftInvariant_pushforwardAddMean_id_rangeRestrict {G : Type*}
    [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {ν : Mean (Multiplicative G)} (hν : ν.IsExtremalLeftInvariant) :
    (pushforwardAddMean (AddMonoidHom.id G).rangeRestrict ν).IsExtremalLeftInvariant := by
  let φ := (AddMonoidHom.id G).rangeRestrict
  let ψ : (AddMonoidHom.id G).range →+ G := (AddMonoidHom.id G).range.subtype
  have hcomp_id (μ : Mean (Multiplicative (AddMonoidHom.id G).range)) :
      pushforwardAddMean φ (pushforwardAddMean ψ μ) = μ := Mean.ext fun f ↦ by
    rw [pushforwardAddMean_apply, pushforwardAddMean_apply]
    congr 1; exact UCB.ext fun x ↦ by
      rw [UCB.compRightAlgHomOfDiscrete_apply, UCB.compRightAlgHomOfDiscrete_apply]
      congr 1
  have hcomp_G (μ : Mean (Multiplicative G)) :
      pushforwardAddMean ψ (pushforwardAddMean φ μ) = μ := Mean.ext fun f ↦ by
    rw [pushforwardAddMean_apply, pushforwardAddMean_apply]
    congr 1; exact UCB.ext fun x ↦ by
      rw [UCB.compRightAlgHomOfDiscrete_apply, UCB.compRightAlgHomOfDiscrete_apply]
      congr 1
  refine Mean.isExtremalLeftInvariant_iff.2
    ⟨hν.isLeftInvariant.pushforwardAddMean (AddMonoidHom.id G).rangeRestrict_surjective,
      fun μ₁ μ₂ hμ₁ hμ₂ t ht hcomb ↦ ?_⟩
  have hψ_surj : Surjective ψ := fun g ↦ ⟨⟨g, ⟨g, rfl⟩⟩, rfl⟩
  have hcombG : ∀ f : UCB (Multiplicative G),
      ν f = t * pushforwardAddMean ψ μ₁ f + (1 - t) * pushforwardAddMean ψ μ₂ f := fun f ↦ by
    have h := hcomb (UCB.compRightAlgHomOfDiscrete (fun x ↦ Multiplicative.ofAdd (ψ x.toAdd)) f)
    have hL : pushforwardAddMean φ ν
        (UCB.compRightAlgHomOfDiscrete (fun x ↦ Multiplicative.ofAdd (ψ x.toAdd)) f) = ν f := by
      have heq := congrArg (fun m : Mean (Multiplicative G) ↦ m f) (hcomp_G ν)
      simpa only [pushforwardAddMean_apply] using heq
    have hR1 : μ₁
        (UCB.compRightAlgHomOfDiscrete (fun x ↦ Multiplicative.ofAdd (ψ x.toAdd)) f) =
        pushforwardAddMean ψ μ₁ f := by
      rw [pushforwardAddMean_apply]
    have hR2 : μ₂
        (UCB.compRightAlgHomOfDiscrete (fun x ↦ Multiplicative.ofAdd (ψ x.toAdd)) f) =
        pushforwardAddMean ψ μ₂ f := by
      rw [pushforwardAddMean_apply]
    rwa [hL, hR1, hR2] at h
  obtain ⟨heq₁, heq₂⟩ := (Mean.isExtremalLeftInvariant_iff.1 hν).2
    (hμ₁.pushforwardAddMean hψ_surj) (hμ₂.pushforwardAddMean hψ_surj) ht hcombG
  exact ⟨by rw [← hcomp_id μ₁, heq₁], by rw [← hcomp_id μ₂, heq₂]⟩

/-- **General discrete abelian form of Theorem C (`\label{th:ll}` (ii))**: for any discrete
abelian group `G` and finite cover `G = ⋃ i : Fin r, A i`, there exists a SINGLE cell `i : Fin r`
such that for EVERY finite-index endomorphism `φ : G →+ G`, `A i - A i + φ '' A i` contains a
Bohr set. -/
theorem exists_forall_finiteIndex_containsBohrSet_sub_add_image
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {r : ℕ} (hr : 0 < r) {A : Fin r → Set G} (hcover : (⋃ i, A i) = Set.univ) :
    ∃ i : Fin r, ∀ (φ : G →+ G), φ.range.FiniteIndex →
      ContainsBohrSet (A i - A i + φ '' A i) := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨ν, hν_ext, -⟩ :=
    Mean.exists_isExtremalLeftInvariant_apply_eq_sSup (0 : UCB (Multiplicative G))
  let K := AddBohrCompactification G
  let τ : G →ₜ+ K := AddBohrCompactification.of G
  let m : Measure K := addHaarProb K
  let ρ : Fin r → K → ℝ := fun i ↦ setRnDensity τ ν (A i)
  have hpigeon : ∃ i : Fin r, ∀ U : Set K, IsOpen U → (0 : K) ∈ U → 0 < ∫ z in U, ρ i z ∂m := by
    by_contra hall; push Not at hall
    choose U hU_open hU_zero hU_le using hall
    let W : Set K := ⋂ i : Fin r, U i
    have hW_open : IsOpen W := isOpen_iInter_of_finite hU_open
    have hW_zero : (0 : K) ∈ W := Set.mem_iInter.mpr hU_zero
    have hmW_pos : 0 < m.real W :=
      ENNReal.toReal_pos (addHaarProb_pos_of_isOpen K hW_open ⟨0, hW_zero⟩).ne' (measure_ne_top _ _)
    have hsum_ae := cor_sum_rho_1_cover (AddBohrCompactification.denseRange_of G)
      hν_ext.isLeftInvariant hcover
    have hρ_int : ∀ i ∈ (Finset.univ : Finset (Fin r)), Integrable (ρ i) (m.restrict W) :=
      fun i _ ↦ ((memLp_setRnDensity τ ν (A i) 2).integrable one_le_two).integrableOn
    have hle0 : m.real W ≤ 0 := calc
      m.real W = ∫ _ in W, (1 : ℝ) ∂m := by simp
      _ ≤ ∫ z in W, (∑ i : Fin r, ρ i z) ∂m :=
          integral_mono_ae (integrable_const (1 : ℝ)) (integrable_sum_of _ hρ_int)
            (ae_restrict_of_ae hsum_ae)
      _ = ∑ i : Fin r, ∫ z in W, ρ i z ∂m := integral_sum_of _ hρ_int
      _ ≤ ∑ i : Fin r, ∫ z in U i, ρ i z ∂m := Finset.sum_le_sum fun i _ ↦
          setIntegral_mono_set
            ((memLp_setRnDensity τ ν (A i) 2).integrable one_le_two).integrableOn
            (Eventually.of_forall fun z ↦ (setRnDensity_mem_Icc τ ν (A i) z).1)
            (Eventually.of_forall fun _ hz ↦ Set.mem_iInter.mp hz i)
      _ ≤ ∑ _i : Fin r, (0 : ℝ) := Finset.sum_le_sum fun i _ ↦ hU_le i
      _ = 0 := Finset.sum_const_zero
    linarith
  obtain ⟨i, hi_pos⟩ := hpigeon
  refine ⟨i, fun φ hφ_fi ↦ ?_⟩
  let f := ρ i
  have hf_m : Measurable f := measurable_setRnDensity τ ν (A i)
  have hf_I : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1 := setRnDensity_mem_Icc τ ν (A i)
  have hf_int : Integrable f m := integrable_of_Icc hf_m hf_I
  let F : K → ℝ := haarRealConv f (fun z ↦ f (-z))
  have hF_c : Continuous F := continuous_haarRealConv (memLp_Icc_two hf_m hf_I)
    ((memLp_Icc_two hf_m hf_I).comp_measurePreserving (Measure.measurePreserving_neg _))
  have hF_I : ∀ z : K, F z ∈ Set.Icc (0 : ℝ) 1 :=
    haarRealConv_mem_Icc hf_m (hf_m.comp continuous_neg.measurable) hf_I (fun y ↦ hf_I (-y))
  have hF0_pos : 0 < F 0 := by
    have hc_pos : 0 < ∫ z, f z ∂m := by simpa using hi_pos Set.univ isOpen_univ (Set.mem_univ 0)
    set c : ℝ := ∫ z, f z ∂m
    have hsq_int : Integrable (fun z ↦ f z * f z) m :=
      integrable_of_Icc (hf_m.mul hf_m) fun z ↦ mul_Icc (hf_I z) (hf_I z)
    have hvar : 0 ≤ ∫ z, (f z - c) ^ 2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ z, (f z - c) ^ 2 ∂m = (∫ z, f z * f z ∂m) - c ^ 2 := by
      have h1 : (fun z ↦ (f z - c) ^ 2) = fun z ↦ (f z * f z - 2 * c * f z) + c ^ 2 :=
        funext fun z ↦ by ring
      have hsub_i : Integrable (fun z ↦ f z * f z - 2 * c * f z) m :=
        hsq_int.sub (hf_int.const_mul (2 * c))
      rw [h1, integral_add hsub_i (integrable_const (c ^ 2)),
        integral_sub hsq_int (hf_int.const_mul (2 * c)), integral_const_mul, integral_const]
      have hmuniv : m.real Set.univ = 1 := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [hmuniv, smul_eq_mul]
      change (∫ z, f z * f z ∂m) - 2 * c * c + 1 * c ^ 2 = (∫ z, f z * f z ∂m) - c ^ 2
      ring
    have hF0_eq : F 0 = ∫ z, f z * f z ∂m := by
      dsimp only [F]; rw [haarRealConv_def]
      refine integral_congr_ae <| Eventually.of_forall fun z ↦ ?_
      change f z * f (-(0 - z)) = f z * f z
      rw [zero_sub, neg_neg]
    rw [hF0_eq]; nlinarith
  let φT₁ := AddBohrCompactification.mapDiscrete φ
  let R : K → ℝ := fun w ↦ ∫ v, f v * F (w - φT₁ v) ∂m
  have hR_int : ∀ w : K, Integrable (fun v ↦ f v * F (w - φT₁ v)) m := fun w ↦
    integrable_of_Icc (hf_m.mul (hF_c.comp (continuous_const.sub φT₁.continuous)).measurable)
      fun v ↦ mul_Icc (hf_I v) (hF_I _)
  have hR_cont : Continuous R := continuous_iff_continuousAt.mpr fun w₀ ↦ by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let U : Set (K × K) := {p : K × K | |F (p.1 - φT₁ p.2) - F (w₀ - φT₁ p.2)| < ε / 2}
    have hU_open : IsOpen U := isOpen_lt
      (((hF_c.comp (continuous_fst.sub (φT₁.continuous.comp continuous_snd))).sub
        (hF_c.comp (continuous_const.sub (φT₁.continuous.comp continuous_snd)))).abs)
      continuous_const
    have hU_sub : ({w₀} : Set K) ×ˢ (Set.univ : Set K) ⊆ U := by
      rintro ⟨w, v⟩ ⟨hw, _⟩; have hw' : w = w₀ := hw; simp [U, hw', hε]
    obtain ⟨N₁, N₂, hN₁_open, _, hw₀N₁, hN₂_univ, hprod⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hU_open hU_sub
    filter_upwards [hN₁_open.mem_nhds (hw₀N₁ rfl)] with w hw
    rw [Real.dist_eq]
    have hsub_int : R w - R w₀ = ∫ v, f v * (F (w - φT₁ v) - F (w₀ - φT₁ v)) ∂m := by
      rw [← integral_sub (hR_int w) (hR_int w₀)]
      exact integral_congr_ae <| Eventually.of_forall fun v ↦ (mul_sub _ _ _).symm
    have hbound : |R w - R w₀| ≤ ε / 2 := by
      rw [hsub_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hconst_int : (∫ _ : K, ε / 2 ∂m) = ε / 2 := by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hint_sub : Integrable (fun v ↦ ‖f v * (F (w - φT₁ v) - F (w₀ - φT₁ v))‖) m := by
        have hfn : (fun v ↦ ‖f v * (F (w - φT₁ v) - F (w₀ - φT₁ v))‖) =
            fun v ↦ ‖((fun v ↦ f v * F (w - φT₁ v)) - fun v ↦ f v * F (w₀ - φT₁ v)) v‖ :=
          funext fun v ↦ by simp [mul_sub]
        rw [hfn]; exact ((hR_int w).sub (hR_int w₀)).norm
      refine (integral_mono hint_sub (integrable_const (ε / 2)) fun v ↦ ?_).trans_eq hconst_int
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf_I v).1]
      have hlt : |F (w - φT₁ v) - F (w₀ - φT₁ v)| < ε / 2 :=
        hprod (Set.mk_mem_prod hw (hN₂_univ (Set.mem_univ v)))
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf_I v).2).trans hlt.le
    linarith
  have hR0_pos : 0 < R 0 := by
    let V : Set K := (fun v : K ↦ -φT₁ v) ⁻¹' (F ⁻¹' Set.Ioi (F 0 / 2))
    have hV_open : IsOpen V := (isOpen_Ioi.preimage hF_c).preimage φT₁.continuous.neg
    have hV_zero : (0 : K) ∈ V := by change F 0 / 2 < F (-φT₁ 0); simp; linarith
    have h1 : (F 0 / 2) * ∫ v in V, f v ∂m ≤ ∫ v in V, f v * F (0 - φT₁ v) ∂m := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hf_int.integrableOn.const_mul _) (hR_int 0).integrableOn
        hV_open.measurableSet fun v hv ↦ ?_
      rw [zero_sub, mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_lt hv) (hf_I v).1
    have h2 : ∫ v in V, f v * F (0 - φT₁ v) ∂m ≤ R 0 :=
      setIntegral_le_integral (hR_int 0) (Eventually.of_forall fun v ↦
        mul_nonneg (hf_I v).1 (hF_I _).1)
    exact lt_of_lt_of_le (mul_pos (half_pos hF0_pos) (hi_pos V hV_open hV_zero)) (h1.trans h2)
  obtain ⟨k, η, hB_bohr⟩ := containsBohrSet_of_continuous_pos_at_zero hR_cont hR0_pos
  have hid_fi : (AddMonoidHom.id G).range.FiniteIndex := by rw [range_id_eq_top]; infer_instance
  have hsub := subset_sumset_of_brauer_integral φ (AddMonoidHom.id G) rfl
    hν_ext.isLeftInvariant (isExtremalLeftInvariant_pushforwardAddMean_id_rangeRestrict hν_ext)
      (A i)
  refine ⟨k, η, (hB_bohr.preimage τ.toAddMonoidHom τ.continuous).mono le_rfl hB_bohr.1 le_rfl ?_⟩
  intro g hg
  have hg' : g ∈ φ '' A i + (AddMonoidHom.id G) '' A i - (AddMonoidHom.id G) '' A i := by
    refine hsub ?_
    rw [Set.mem_preimage, mapDiscrete_id G]
    refine ⟨τ g, ?_, rfl⟩
    change 0 < ∫ v, ∫ u, f v * f (τ g + u) * f (u + φT₁ v) ∂m ∂m
    have hbrauer : ∀ v : K, ∫ u, f v * f (τ g + u) * f (u + φT₁ v) ∂m =
        f v * F (τ g - φT₁ v) := fun v ↦ integral_brauer_inner_eq f v (τ g) (φT₁ v)
    simp_rw [hbrauer]
    exact hg
  rcases hg' with ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, rfl⟩
  change φ a₁ + a₂ - a₃ ∈ A i - A i + φ '' A i
  rw [show φ a₁ + a₂ - a₃ = (a₂ - a₃) + φ a₁ by abel]
  exact Set.add_mem_add (Set.sub_mem_sub ha₂ ha₃) ⟨a₁, ha₁, rfl⟩

/-- **Theorem C (`\label{th:ll}` (ii), `main.tex` L356, Le–Lê `\cite[Theorem 1.4(ii)]{ll}`)**:
for every finite cover `ℤ = ⋃ i : Fin r, A i`, there exists a SINGLE cell `i : Fin r` such that
for EVERY nonzero integer `s`, `A i - A i + s • A i` contains a Bohr set. -/
theorem th_ll_part_ii {r : ℕ} (hr : 0 < r) {A : Fin r → Set ℤ}
    (hcover : (⋃ i, A i) = Set.univ) :
    ∃ i : Fin r, ∀ s : ℤ, s ≠ 0 →
      ContainsBohrSet (A i - A i + (fun n : ℤ ↦ s * n) '' A i) := by
  obtain ⟨i, hi⟩ := exists_forall_finiteIndex_containsBohrSet_sub_add_image hr hcover
  refine ⟨i, fun s hs ↦ ?_⟩
  let φ : ℤ →+ ℤ := AddMonoidHom.mulLeft s
  have hidx : φ.range.index = s.natAbs := by
    have hrng : φ.range = AddSubgroup.zmultiples s := by
      ext x; simp [φ, AddSubgroup.mem_zmultiples_iff, mul_comm]
    simp [hrng]
  exact hi φ ⟨hidx ▸ Int.natAbs_ne_zero.mpr hs⟩

end TheoremLL

end Papers.arxiv_2207_04150
