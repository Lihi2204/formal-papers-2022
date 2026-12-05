module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Fedor Petrov, "A
   combinatorial proof of the Burdzy-Pitman conjecture", arXiv:2204.07219,
   https://arxiv.org/abs/2204.07219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07219.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Positivity

/-!
# Coherent and Independent Random Pairs (`arXiv:2204.07219`, Sections 1 & 3)

Structural theory of coherent random pairs $\mathcal{C}$, coherent independent random pairs
$\mathcal{C}_{\mathcal{I}}$, and finite-valued coherent independent random pairs
$\mathcal{C}_{\mathcal{I}}(n)$ from Stanisław Cichomski and Fedor Petrov, *"A combinatorial proof
of the Burdzy–Pitman conjecture"* (`BiPv2.tex`, Sections 1 and 3):

- Basic API for `IsCoherentPair`, `IsCoherentIndepPair`, and `IsFiniteCoherentIndepPair`;
- `isCoherentIndepPair_iff_exists_indep`: equivalence with independent sub-$\sigma$-algebras
  $\mathcal{G}, \mathcal{H} \le m\Omega$ (`BiPv2.tex`, lines 69–78 & 169);
- `IsFiniteCoherentIndepPair.exists_positive_partition`: positive-probability atom decomposition
  with densities $\rho_{i,j} \in [0, 1]$ (`BiPv2.tex`, lines 169–178, `\label{sumxi}`,
  `\label{sumyj}`);
- `IsCoherentIndepPair.exists_isFiniteCoherentIndepPair_ae_abs_sub_le` (Proposition 3.1,
  `\label{xnyn}`, `BiPv2.tex`, line 158): uniform $1 / n$ a.e. discretization;
- `measureReal_abs_sub_ge_le_of_forall_isFiniteCoherentIndepPair` (Proposition 3.2,
  `\label{finite}`, `BiPv2.tex`, lines 161–166): reduction from $\mathcal{C}_{\mathcal{I}}$ to
  $\bigcup_{n \ge 1} \mathcal{C}_{\mathcal{I}}(n)$.
-/

public section

namespace Papers.arxiv_2204_07219

open Function MeasureTheory ProbabilityTheory
open scoped MeasureTheory

/-! ### Basic API for coherent random pairs -/

/-- The underlying measure of a coherent pair is a probability measure. -/
theorem IsCoherentPair.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentPair P X Y) : IsProbabilityMeasure P := h.1

/-- Pointwise conditional expectations of a common event indicator with respect to two
sub-σ-algebras on a probability space form a coherent pair. -/
theorem IsCoherentPair.of_condExp_eq {Ω : Type*} {𝒢 ℋ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (hℋ : ℋ ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) {X Y : Ω → ℝ}
    (hX : X = P[A.indicator (1 : Ω → ℝ) | 𝒢]) (hY : Y = P[A.indicator (1 : Ω → ℝ) | ℋ]) :
    IsCoherentPair P X Y :=
  ⟨inferInstance, 𝒢, ℋ, h𝒢, hℋ, A, hA, Filter.EventuallyEq.of_eq hX, Filter.EventuallyEq.of_eq hY⟩

/-- Coherence of a random pair is symmetric in its two coordinates. -/
theorem IsCoherentPair.symm {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentPair P X Y) : IsCoherentPair P Y X := by
  rcases h with ⟨hP, 𝒢, ℋ, h𝒢, hℋ, A, hA, hX, hY⟩
  exact ⟨hP, ℋ, 𝒢, hℋ, h𝒢, A, hA, hY, hX⟩

/-- Coherence of a random pair is preserved under almost-everywhere equality in each coordinate. -/
theorem IsCoherentPair.congr {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y X' Y' : Ω → ℝ} (h : IsCoherentPair P X Y) (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    IsCoherentPair P X' Y' := by
  rcases h with ⟨hP, 𝒢, ℋ, h𝒢, hℋ, A, hA, hX₀, hY₀⟩
  exact ⟨hP, 𝒢, ℋ, h𝒢, hℋ, A, hA, hX.symm.trans hX₀, hY.symm.trans hY₀⟩

/-- The first coordinate of a coherent pair is `P`-almost everywhere measurable. -/
theorem IsCoherentPair.aemeasurable_left {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentPair P X Y) : AEMeasurable X P := by
  rcases h with ⟨_, 𝒢, _, h𝒢, _, A, _, hX, _⟩
  exact (stronglyMeasurable_condExp.mono h𝒢).measurable.aemeasurable.congr hX.symm

/-- The second coordinate of a coherent pair is `P`-almost everywhere measurable. -/
theorem IsCoherentPair.aemeasurable_right {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentPair P X Y) : AEMeasurable Y P :=
  h.symm.aemeasurable_left

private lemma condExp_indicator_one_ae_mem_Icc {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∀ᵐ ω ∂P, (P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h_nonneg : 0 ≤ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h_le_one : P[A.indicator (1 : Ω → ℝ) | 𝒢] ≤ᵐ[P] (fun _ ↦ (1 : ℝ)) := by
    rw [← condExp_const (μ := P) h𝒢 (1 : ℝ)]
    refine condExp_mono ((integrable_const (1 : ℝ)).indicator hA) (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  filter_upwards [h_nonneg, h_le_one] with ω h₀ h₁
  exact ⟨h₀, h₁⟩

/-- Both coordinates of a coherent pair take values in `[0, 1]` almost everywhere. -/
theorem IsCoherentPair.ae_mem_Icc {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentPair P X Y) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1 ∧ Y ω ∈ Set.Icc (0 : ℝ) 1 := by
  have := h.isProbabilityMeasure
  rcases h with ⟨_, 𝒢, ℋ, h𝒢, hℋ, A, hA, hX, hY⟩
  filter_upwards [hX, hY, condExp_indicator_one_ae_mem_Icc h𝒢 hA,
    condExp_indicator_one_ae_mem_Icc hℋ hA] with ω hXω hYω hXmem hYmem
  exact ⟨hXω.symm ▸ hXmem, hYω.symm ▸ hYmem⟩

/-! ### Coherent and independent random pairs -/

/-- A coherent independent pair is coherent. -/
theorem IsCoherentIndepPair.isCoherentPair {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentIndepPair P X Y) : IsCoherentPair P X Y := h.1

/-- The underlying measure of a coherent independent pair is a probability measure. -/
theorem IsCoherentIndepPair.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentIndepPair P X Y) : IsProbabilityMeasure P :=
  h.1.isProbabilityMeasure

/-- The coordinates of a coherent independent pair are independent random variables. -/
theorem IsCoherentIndepPair.indepFun {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentIndepPair P X Y) : IndepFun X Y P := h.2

/-- Being coherent and independent is symmetric in the two coordinates. -/
theorem IsCoherentIndepPair.symm {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : IsCoherentIndepPair P X Y) : IsCoherentIndepPair P Y X :=
  ⟨h.1.symm, h.2.symm⟩

/-- Being coherent and independent is preserved under almost-everywhere equality. -/
theorem IsCoherentIndepPair.congr {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y X' Y' : Ω → ℝ} (h : IsCoherentIndepPair P X Y) (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    IsCoherentIndepPair P X' Y' :=
  ⟨h.1.congr hX hY, h.2.congr hX hY⟩

/-- On a probability space `(Ω, mΩ, P)`, a pair `(X, Y)` is coherent and independent if and only if
there exist *independent* sub-σ-algebras `𝒢, ℋ ≤ mΩ` and a measurable event `A` such that `X` and
`Y` agree `P`-almost everywhere with `P[A.indicator 1 | 𝒢]` and `P[A.indicator 1 | ℋ]`. -/
theorem isCoherentIndepPair_iff_exists_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) :
    IsCoherentIndepPair P X Y ↔
      ∃ (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω),
        MeasurableSet[mΩ] A ∧ Indep 𝒢 ℋ P ∧
        X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] ∧
        Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] := by
  constructor
  · rintro ⟨⟨_, 𝒢₀, ℋ₀, h𝒢₀, hℋ₀, A, hA, hX, hY⟩, hIndepXY⟩
    let X₀ : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | 𝒢₀]
    let Y₀ : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | ℋ₀]
    let 𝒢 : MeasurableSpace Ω := MeasurableSpace.comap X₀ inferInstance
    let ℋ : MeasurableSpace Ω := MeasurableSpace.comap Y₀ inferInstance
    have hX₀_meas : @Measurable Ω ℝ 𝒢₀ _ X₀ := stronglyMeasurable_condExp.measurable
    have hY₀_meas : @Measurable Ω ℝ ℋ₀ _ Y₀ := stronglyMeasurable_condExp.measurable
    have h𝒢_le : 𝒢 ≤ 𝒢₀ := hX₀_meas.comap_le
    have hℋ_le : ℋ ≤ ℋ₀ := hY₀_meas.comap_le
    have h𝒢 : 𝒢 ≤ mΩ := h𝒢_le.trans h𝒢₀
    have hℋ : ℋ ≤ mΩ := hℋ_le.trans hℋ₀
    have hIndep : Indep 𝒢 ℋ P := (IndepFun_iff_Indep X₀ Y₀ P).mp (hIndepXY.congr hX hY)
    have hX_tower : X₀ =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] :=
      (condExp_of_stronglyMeasurable h𝒢 (comap_measurable X₀).stronglyMeasurable
        integrable_condExp) ▸ condExp_condExp_of_le h𝒢_le h𝒢₀
    have hY_tower : Y₀ =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] :=
      (condExp_of_stronglyMeasurable hℋ (comap_measurable Y₀).stronglyMeasurable
        integrable_condExp) ▸ condExp_condExp_of_le hℋ_le hℋ₀
    exact ⟨𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, hX.trans hX_tower, hY.trans hY_tower⟩
  · rintro ⟨𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, hX, hY⟩
    refine ⟨⟨inferInstance, 𝒢, ℋ, h𝒢, hℋ, A, hA, hX, hY⟩, ?_⟩
    let X₀ : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | 𝒢]
    let Y₀ : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | ℋ]
    have hX₀_meas : @Measurable Ω ℝ 𝒢 _ X₀ := stronglyMeasurable_condExp.measurable
    have hY₀_meas : @Measurable Ω ℝ ℋ _ Y₀ := stronglyMeasurable_condExp.measurable
    exact ((IndepFun_iff_Indep X₀ Y₀ P).mpr
      (indep_of_indep_of_le hIndep hX₀_meas.comap_le hY₀_meas.comap_le)).congr hX.symm hY.symm

/-! ### Finite-valued coherent independent pairs and positive-atom decomposition -/

/-- Forgetting the finite-range bound yields a coherent independent pair. -/
theorem IsFiniteCoherentIndepPair.isCoherentIndepPair {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Ω → ℝ} (h : IsFiniteCoherentIndepPair P n X Y) :
    IsCoherentIndepPair P X Y := h.1

/-- The underlying measure of a finite-valued coherent independent pair is a probability measure. -/
theorem IsFiniteCoherentIndepPair.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Ω → ℝ} (h : IsFiniteCoherentIndepPair P n X Y) :
    IsProbabilityMeasure P := h.1.isProbabilityMeasure

/-- Monotonicity of `IsFiniteCoherentIndepPair` in the range-cardinality bound `n`. -/
theorem IsFiniteCoherentIndepPair.mono {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {X Y : Ω → ℝ} (h : IsFiniteCoherentIndepPair P m X Y) (hmn : m ≤ n) :
    IsFiniteCoherentIndepPair P n X Y :=
  ⟨h.1, h.2.1, h.2.2.1.trans hmn, h.2.2.2.1, h.2.2.2.2.trans hmn⟩

/-- Symmetry of `IsFiniteCoherentIndepPair` in its two random variables. -/
theorem IsFiniteCoherentIndepPair.symm {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X Y : Ω → ℝ} (h : IsFiniteCoherentIndepPair P n X Y) :
    IsFiniteCoherentIndepPair P n Y X :=
  ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩

private lemma exists_positive_measurable_atoms {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) {n : ℕ} {X : Ω → ℝ}
    (hX : X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢])
    (hX_fin : (Set.range X).Finite) (hX_card : (Set.range X).ncard ≤ n) :
    ∃ (N : ℕ) (_ : 0 < N) (_ : N ≤ n) (x : Fin N → ℝ) (G : Fin N → Set Ω),
      (∀ i, MeasurableSet[𝒢] (G i)) ∧
      Pairwise (Disjoint on G) ∧
      (⋃ i : Fin N, G i) = Set.univ ∧
      (∀ i, 0 < P.real (G i)) ∧
      (∀ i, P.real (G i) * x i = P.real (G i ∩ A)) ∧
      (∀ᵐ ω ∂P, ∀ i, ω ∈ G i → X ω = x i) := by
  classical
  let X₀ : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | 𝒢]
  have hX₀_meas : @Measurable Ω ℝ 𝒢 _ X₀ := stronglyMeasurable_condExp.measurable
  let S : Finset ℝ := hX_fin.toFinset
  have hS_card : S.card ≤ n := by rwa [← Set.ncard_eq_toFinset_card (Set.range X) hX_fin]
  let B : ℝ → Set Ω := fun r ↦ X₀ ⁻¹' {r}
  have hB_meas : ∀ r, MeasurableSet[𝒢] (B r) := fun r ↦ hX₀_meas (measurableSet_singleton r)
  let E₀ : Set Ω := (⋃ r ∈ S, B r)ᶜ
  have hE₀_null : P E₀ = 0 := by
    have hsub : E₀ ⊆ {ω | X ω = X₀ ω}ᶜ := fun ω hω (h_eq : X ω = X₀ ω) ↦
      hω (Set.mem_iUnion₂.mpr ⟨X ω, hX_fin.mem_toFinset.mpr ⟨ω, rfl⟩, h_eq.symm⟩)
    exact measure_mono_null hsub (mem_ae_iff.mp hX)
  let Spos : Finset ℝ := S.filter (fun r ↦ P (B r) ≠ 0)
  have hSpos_le : Spos.card ≤ n := (Finset.card_filter_le _ _).trans hS_card
  let E : Set Ω := (⋃ r ∈ Spos, B r)ᶜ
  have hE_meas : MeasurableSet[𝒢] E :=
    (Spos.measurableSet_biUnion (fun r _ ↦ hB_meas r)).compl
  have hE_null : P E = 0 := by
    have hE_sub : E ⊆ E₀ ∪ ⋃ r ∈ S.filter (fun r ↦ P (B r) = 0), B r := by
      intro ω hω
      by_cases hω₀ : ω ∈ E₀
      · exact Or.inl hω₀
      · rw [Set.notMem_compl_iff, Set.mem_iUnion₂] at hω₀
        rcases hω₀ with ⟨r, hrS, hrB⟩
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_filter.mpr ⟨hrS, ?_⟩, hrB⟩)
        by_contra h_ne
        exact hω (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_filter.mpr ⟨hrS, h_ne⟩, hrB⟩)
    refine measure_mono_null hE_sub (measure_union_null_iff.mpr ⟨hE₀_null,
      nonpos_iff_eq_zero.mp ?_⟩)
    exact (measure_biUnion_finset_le _ _).trans
      (Finset.sum_eq_zero fun r hr ↦ (Finset.mem_filter.mp hr).2).le
  have hSpos_nonempty : Spos.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h_univ : E = Set.univ := by simp [E, h_empty]
    exact absurd (h_univ ▸ hE_null : P Set.univ = 0) (by simp)
  let N : ℕ := Spos.card
  have hN : 0 < N := Finset.card_pos.mpr hSpos_nonempty
  let e : Fin N ≃ Spos := Spos.equivFin.symm
  let x : Fin N → ℝ := fun i ↦ (e i).1
  have hx_inj : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
  let i₀ : Fin N := ⟨0, hN⟩
  let G : Fin N → Set Ω := fun i ↦ if i = i₀ then B (x i₀) ∪ E else B (x i)
  have hG_meas : ∀ i, MeasurableSet[𝒢] (G i) := fun i ↦ by
    dsimp only [G]
    split_ifs
    · exact (hB_meas (x i₀)).union hE_meas
    · exact hB_meas (x i)
  have hB_disj_E : ∀ i, Disjoint (B (x i)) E := fun i ↦
    Set.disjoint_iff.mpr fun ω ⟨h₁, h₂⟩ ↦ h₂ (Set.mem_iUnion₂.mpr ⟨x i, (e i).2, h₁⟩)
  have hB_disj : Pairwise (fun i j ↦ Disjoint (B (x i)) (B (x j))) := fun i j hij ↦
    Set.disjoint_iff.mpr fun ω ⟨h₁, h₂⟩ ↦ hij (hx_inj (h₁.symm.trans h₂))
  have hG_disj : Pairwise (Disjoint on G) := by
    intro i j hij
    dsimp only [Function.onFun, G]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact absurd (hi.trans hj.symm) hij
    · simp only [hi, hj, ↓reduceIte]
      exact (hB_disj (hi ▸ hij)).union_left (hB_disj_E j).symm
    · simp only [hi, hj, ↓reduceIte]
      exact (hB_disj (hj ▸ hij)).union_right (hB_disj_E i)
    · simp only [hi, hj, ↓reduceIte]
      exact hB_disj hij
  have hG_union : (⋃ i : Fin N, G i) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hω : ω ∈ E
    · exact ⟨i₀, by simp [G, hω]⟩
    · rw [Set.notMem_compl_iff, Set.mem_iUnion₂] at hω
      rcases hω with ⟨r, hr, hωB⟩
      let i := e.symm ⟨r, hr⟩
      have hxi : x i = r := by simp [x, i]
      refine ⟨i, ?_⟩
      dsimp only [G]
      split_ifs with hi
      · exact Or.inl (hi ▸ hxi.symm ▸ hωB)
      · exact hxi.symm ▸ hωB
  have hG_meas_eq : ∀ i, P (G i) = P (B (x i)) := fun i ↦ by
    dsimp only [G]
    split_ifs with hi
    · subst hi
      exact le_antisymm ((measure_union_le _ _).trans (by simp [hE_null]))
        (measure_mono Set.subset_union_left)
    · rfl
  have hG_pos : ∀ i, 0 < P.real (G i) := fun i ↦ ENNReal.toReal_pos
    (by rw [hG_meas_eq i]; exact (Finset.mem_filter.mp (e i).2).2) (measure_ne_top P _)
  have hX₀_on_G : ∀ᵐ ω ∂P, ∀ i, ω ∈ G i → X₀ ω = x i := by
    filter_upwards [compl_mem_ae_iff.mpr hE_null] with ω hωE i hωG
    dsimp only [G] at hωG
    split_ifs at hωG with hi
    · rcases hωG with hB | hE'
      · exact hi ▸ hB
      · exact absurd hE' hωE
    · exact hωG
  have hG_int : ∀ i, P.real (G i) * x i = P.real (G i ∩ A) := by
    intro i
    have h1 : P.real (G i) * x i = ∫ ω in G i, x i ∂P := by rw [setIntegral_const, smul_eq_mul]
    have h2 : ∫ ω in G i, x i ∂P = ∫ ω in G i, X₀ ω ∂P :=
      setIntegral_congr_ae (h𝒢 _ (hG_meas i)) (hX₀_on_G.mono fun ω hω hωG ↦ (hω i hωG).symm)
    have h3 : ∫ ω in G i, X₀ ω ∂P = ∫ ω in G i, A.indicator (1 : Ω → ℝ) ω ∂P :=
      setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator hA) (hG_meas i)
    have h4 : ∫ ω in G i, A.indicator (1 : Ω → ℝ) ω ∂P = P.real (G i ∩ A) := by
      simp only [setIntegral_indicator hA, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm]
    exact h1.trans (h2.trans (h3.trans h4))
  have hX_on_G : ∀ᵐ ω ∂P, ∀ i, ω ∈ G i → X ω = x i := by
    filter_upwards [hX, hX₀_on_G] with ω hXω hX₀ω i hωG using hXω.trans (hX₀ω i hωG)
  exact ⟨N, hN, hSpos_le, x, G, hG_meas, hG_disj, hG_union, hG_pos, hG_int, hX_on_G⟩

/-- Any finite-valued coherent independent pair `(X, Y)` of range cardinality at most `n` admits a
decomposition into `N ≤ n` positive-probability `X`-atoms `(p_i, x_i)` and `M ≤ n`
positive-probability `Y`-atoms `(q_j, y_j)` together with conditional densities
`ρ_{i,j} ∈ [0, 1]` satisfying `x_i = ∑_j q_j ρ_{i,j}`, `y_j = ∑_i p_i ρ_{i,j}`, and expressing every
tail probability `P.real {ω | δ ≤ |X ω - Y ω|}` as the product-weight sum over `(i, j)` with
`δ ≤ |x_i - y_j|`. -/
theorem IsFiniteCoherentIndepPair.exists_positive_partition
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X Y : Ω → ℝ} (hXY : IsFiniteCoherentIndepPair P n X Y) :
    ∃ (N M : ℕ) (_ : 0 < N) (_ : 0 < M) (_ : N ≤ n) (_ : M ≤ n)
      (x : Fin N → ℝ) (y : Fin M → ℝ) (p : Fin N → ℝ) (q : Fin M → ℝ)
      (ρ : Fin N → Fin M → ℝ),
      (∀ i, 0 < p i) ∧ (∑ i : Fin N, p i = 1) ∧
      (∀ j, 0 < q j) ∧ (∑ j : Fin M, q j = 1) ∧
      (∀ i j, 0 ≤ ρ i j ∧ ρ i j ≤ 1) ∧
      (∀ i, x i = ∑ j : Fin M, q j * ρ i j) ∧
      (∀ j, y j = ∑ i : Fin N, p i * ρ i j) ∧
      (∀ δ : ℝ, P.real {ω | δ ≤ |X ω - Y ω|} =
        ∑ i : Fin N, ∑ j : Fin M, if δ ≤ |x i - y j| then p i * q j else 0) := by
  classical
  have := hXY.isProbabilityMeasure
  rcases hXY with ⟨hCI, hX_fin, hX_card, hY_fin, hY_card⟩
  obtain ⟨𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, hX, hY⟩ :=
    (isCoherentIndepPair_iff_exists_indep P X Y).mp hCI
  obtain ⟨N, hN, hN_le, x, G, hG_meas, hG_disj, hG_union, hp_pos, hx_int, hX_ae⟩ :=
    exists_positive_measurable_atoms h𝒢 hA hX hX_fin hX_card
  obtain ⟨M, hM, hM_le, y, H, hH_meas, hH_disj, hH_union, hq_pos, hy_int, hY_ae⟩ :=
    exists_positive_measurable_atoms hℋ hA hY hY_fin hY_card
  let p : Fin N → ℝ := fun i ↦ P.real (G i)
  let q : Fin M → ℝ := fun j ↦ P.real (H j)
  let ρ : Fin N → Fin M → ℝ := fun i j ↦ P.real (G i ∩ H j ∩ A) / (p i * q j)
  have hG_mΩ : ∀ i, MeasurableSet[mΩ] (G i) := fun i ↦ h𝒢 _ (hG_meas i)
  have hH_mΩ : ∀ j, MeasurableSet[mΩ] (H j) := fun j ↦ hℋ _ (hH_meas j)
  have hGH_real : ∀ i j, P.real (G i ∩ H j) = p i * q j := fun i j ↦ by
    have h_eq := (Indep_iff 𝒢 ℋ P).mp hIndep (G i) (H j) (hG_meas i) (hH_meas j)
    simp only [Measure.real, p, q, h_eq, ENNReal.toReal_mul]
  have hp_sum : ∑ i : Fin N, p i = 1 := by
    rw [← measureReal_iUnion_fintype hG_disj hG_mΩ, hG_union, probReal_univ]
  have hq_sum : ∑ j : Fin M, q j = 1 := by
    rw [← measureReal_iUnion_fintype hH_disj hH_mΩ, hH_union, probReal_univ]
  have hρ_bounds : ∀ i j, 0 ≤ ρ i j ∧ ρ i j ≤ 1 := fun i j ↦ by
    have hpq : 0 < p i * q j := mul_pos (hp_pos i) (hq_pos j)
    refine ⟨div_nonneg measureReal_nonneg hpq.le, (div_le_one hpq).mpr ?_⟩
    rw [← hGH_real i j]
    exact measureReal_mono Set.inter_subset_left
  have hx_sum : ∀ i, x i = ∑ j : Fin M, q j * ρ i j := by
    intro i
    apply mul_left_cancel₀ (hp_pos i).ne'
    have h_sum : (∑ j : Fin M, p i * (q j * ρ i j)) = ∑ j : Fin M, P.real (G i ∩ H j ∩ A) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [ρ]
        rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (hp_pos i).ne' (hq_pos j).ne')]
    rw [hx_int i, Finset.mul_sum, h_sum]
    have h_disj : Pairwise (Disjoint on fun j : Fin M ↦ G i ∩ H j ∩ A) := fun j₁ j₂ hj ↦
      Set.disjoint_iff.mpr fun _ ⟨⟨⟨_, h₁⟩, _⟩, ⟨⟨_, h₂⟩, _⟩⟩ ↦
        Set.disjoint_iff.mp (hH_disj hj) ⟨h₁, h₂⟩
    have h_union : (⋃ j : Fin M, G i ∩ H j ∩ A) = G i ∩ A := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun ⟨_, ⟨hGi, _⟩, hωA⟩ ↦ ⟨hGi, hωA⟩, fun ⟨hGi, hωA⟩ ↦ ?_⟩
      rcases Set.mem_iUnion.mp (hH_union.symm ▸ Set.mem_univ ω) with ⟨j, hj⟩
      exact ⟨j, ⟨hGi, hj⟩, hωA⟩
    rw [← measureReal_iUnion_fintype (μ := P) h_disj
      (fun j ↦ ((hG_mΩ i).inter (hH_mΩ j)).inter hA), h_union]
  have hy_sum : ∀ j, y j = ∑ i : Fin N, p i * ρ i j := by
    intro j
    apply mul_left_cancel₀ (hq_pos j).ne'
    have h_sum : (∑ i : Fin N, q j * (p i * ρ i j)) = ∑ i : Fin N, P.real (G i ∩ H j ∩ A) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [ρ]
        rw [← mul_assoc, mul_comm (q j) (p i),
          mul_div_cancel₀ _ (mul_ne_zero (hp_pos i).ne' (hq_pos j).ne')]
    rw [hy_int j, Finset.mul_sum, h_sum]
    have h_disj : Pairwise (Disjoint on fun i : Fin N ↦ G i ∩ H j ∩ A) := fun i₁ i₂ hi ↦
      Set.disjoint_iff.mpr fun _ ⟨⟨⟨h₁, _⟩, _⟩, ⟨⟨h₂, _⟩, _⟩⟩ ↦
        Set.disjoint_iff.mp (hG_disj hi) ⟨h₁, h₂⟩
    have h_union : (⋃ i : Fin N, G i ∩ H j ∩ A) = H j ∩ A := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun ⟨_, ⟨_, hHj⟩, hωA⟩ ↦ ⟨hHj, hωA⟩, fun ⟨hHj, hωA⟩ ↦ ?_⟩
      rcases Set.mem_iUnion.mp (hG_union.symm ▸ Set.mem_univ ω) with ⟨i, hi⟩
      exact ⟨i, ⟨hi, hHj⟩, hωA⟩
    rw [← measureReal_iUnion_fintype (μ := P) h_disj
      (fun i ↦ ((hG_mΩ i).inter (hH_mΩ j)).inter hA), h_union]
  have h_tail : ∀ δ : ℝ, P.real {ω | δ ≤ |X ω - Y ω|} =
      ∑ i : Fin N, ∑ j : Fin M, if δ ≤ |x i - y j| then p i * q j else 0 := by
    intro δ
    let Sδ : Finset (Fin N × Fin M) := Finset.univ.filter (fun ij ↦ δ ≤ |x ij.1 - y ij.2|)
    let Tδ : Set Ω := ⋃ ij ∈ Sδ, G ij.1 ∩ H ij.2
    have h_ae_eq : ({ω | δ ≤ |X ω - Y ω|} : Set Ω) =ᵐ[P] Tδ := by
      filter_upwards [hX_ae, hY_ae] with ω hXω hYω
      rcases Set.mem_iUnion.mp (hG_union.symm ▸ Set.mem_univ ω) with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp (hH_union.symm ▸ Set.mem_univ ω) with ⟨j, hj⟩
      rw [hXω i hi, hYω j hj]
      simp only [Tδ, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hle ↦ ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hi, hj⟩, ?_⟩
      rintro ⟨⟨i', j'⟩, hij_mem, hi', hj'⟩
      have hi_eq : i' = i := by_contra fun hne ↦ Set.disjoint_iff.mp (hG_disj hne) ⟨hi', hi⟩
      have hj_eq : j' = j := by_contra fun hne ↦ Set.disjoint_iff.mp (hH_disj hne) ⟨hj', hj⟩
      have hle : δ ≤ |x i' - y j'| := (Finset.mem_filter.mp hij_mem).2
      rwa [← hi_eq, ← hj_eq]
    have h_disj_prod : (Sδ : Set (Fin N × Fin M)).PairwiseDisjoint
        (fun ij ↦ G ij.1 ∩ H ij.2) := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
      refine Set.disjoint_iff.mpr fun _ ⟨⟨hG₁, hH₁⟩, ⟨hG₂, hH₂⟩⟩ ↦ hne (Prod.ext ?_ ?_)
      · exact by_contra fun h ↦ Set.disjoint_iff.mp (hG_disj h) ⟨hG₁, hG₂⟩
      · exact by_contra fun h ↦ Set.disjoint_iff.mp (hH_disj h) ⟨hH₁, hH₂⟩
    rw [Measure.real, measure_congr h_ae_eq, ← Measure.real,
      measureReal_biUnion_finset h_disj_prod (fun ij _ ↦ (hG_mΩ ij.1).inter (hH_mΩ ij.2))]
    simp_rw [hGH_real]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  exact ⟨N, M, hN, hM, hN_le, hM_le, x, y, p, q, ρ,
    hp_pos, hp_sum, hq_pos, hq_sum, hρ_bounds, hx_sum, hy_sum, h_tail⟩

/-! ### Discretization and reduction to finite-valued pairs -/

private noncomputable def discretizeBinNat (n : ℕ) (x : ℝ) : ℕ :=
  min (n - 1) ⌊x * (n : ℝ)⌋₊

private lemma measurable_discretizeBinNat (n : ℕ) : Measurable (discretizeBinNat n) :=
  (measurable_of_countable (fun k : ℕ ↦ min (n - 1) k)).comp
    (Nat.measurable_floor.comp (measurable_id.mul_const (n : ℝ)))

private lemma discretizeBinNat_lt {n : ℕ} (hn : 0 < n) (x : ℝ) : discretizeBinNat n x < n :=
  Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn zero_lt_one)

private lemma discretizeBinNat_bounds {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (discretizeBinNat n x : ℝ) / (n : ℝ) ≤ x ∧
      x ≤ ((discretizeBinNat n x : ℝ) + 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hx with ⟨hx₀, hx₁⟩
  have hxn_nonneg : 0 ≤ x * (n : ℝ) := mul_nonneg hx₀ hn_pos.le
  dsimp only [discretizeBinNat]
  by_cases h_le : ⌊x * (n : ℝ)⌋₊ ≤ n - 1
  · rw [min_eq_right h_le]
    exact ⟨(div_le_iff₀ hn_pos).mpr (Nat.floor_le hxn_nonneg),
      (le_div_iff₀ hn_pos).mpr (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_left (le_of_not_ge h_le)]
    have hn_le_floor : n ≤ ⌊x * (n : ℝ)⌋₊ := by omega
    have hn_le_mul : (n : ℝ) ≤ x * (n : ℝ) :=
      (Nat.cast_le.mpr hn_le_floor).trans (Nat.floor_le hxn_nonneg)
    have hx_eq : x = 1 := le_antisymm hx₁ (by nlinarith)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn]; ring
    subst hx_eq
    exact ⟨(div_le_one hn_pos).mpr (by linarith), by rw [hcast, div_self hn_pos.ne']⟩

private lemma exists_discretized_condExp {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) {X : Ω → ℝ}
    (hX : X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢]) {n : ℕ} (hn : 0 < n) :
    ∃ (𝒢n : MeasurableSpace Ω) (_ : 𝒢n ≤ 𝒢) (Xn : Ω → ℝ),
      Xn = P[A.indicator (1 : Ω → ℝ) | 𝒢n] ∧
      (Set.range Xn).Finite ∧
      (Set.range Xn).ncard ≤ n ∧
      (∀ᵐ ω ∂P, |X ω - Xn ω| ≤ 1 / (n : ℝ)) := by
  classical
  let X₀ : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | 𝒢]
  have hX₀_meas : @Measurable Ω ℝ 𝒢 _ X₀ := stronglyMeasurable_condExp.measurable
  let b : Ω → ℕ := discretizeBinNat n ∘ X₀
  have hb_meas : @Measurable Ω ℕ 𝒢 _ b := (measurable_discretizeBinNat n).comp hX₀_meas
  let 𝒢n : MeasurableSpace Ω := MeasurableSpace.comap b inferInstance
  have h𝒢n_le : 𝒢n ≤ 𝒢 := hb_meas.comap_le
  have h𝒢n : 𝒢n ≤ mΩ := h𝒢n_le.trans h𝒢
  let Xn : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | 𝒢n]
  have hXn_meas : @Measurable Ω ℝ 𝒢n _ Xn := stronglyMeasurable_condExp.measurable
  have hXn_fiber : ∀ ω₁ ω₂ : Ω, b ω₁ = b ω₂ → Xn ω₁ = Xn ω₂ := by
    intro ω₁ ω₂ hb_eq
    rcases hXn_meas (measurableSet_singleton (Xn ω₁)) with ⟨S, _, hS_eq⟩
    have h₁ : ω₁ ∈ b ⁻¹' S := hS_eq ▸ rfl
    have h₂ : ω₂ ∈ b ⁻¹' S := by change b ω₂ ∈ S; rw [← hb_eq]; exact h₁
    exact (hS_eq ▸ h₂).symm
  let repVal : Fin n → ℝ := fun k ↦
    if h : ∃ ω : Ω, b ω = k.1 then Xn (Classical.choose h) else 0
  have h_range_sub : Set.range Xn ⊆ ↑(Finset.univ.image repVal) := by
    rintro _ ⟨ω, rfl⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    let k : Fin n := ⟨b ω, discretizeBinNat_lt hn (X₀ ω)⟩
    have hex : ∃ ω' : Ω, b ω' = k.1 := ⟨ω, rfl⟩
    refine ⟨k, ?_⟩
    dsimp only [repVal]
    rw [dite_eq_left hex]
    exact hXn_fiber (Classical.choose hex) ω (Classical.choose_spec hex)
  have h_fin : (Set.range Xn).Finite :=
    (Finset.univ.image repVal).finite_toSet.subset h_range_sub
  have h_card : (Set.range Xn).ncard ≤ n := by
    calc (Set.range Xn).ncard
      _ ≤ ((Finset.univ.image repVal : Finset ℝ) : Set ℝ).ncard :=
        Set.ncard_le_ncard h_range_sub (Finset.univ.image repVal).finite_toSet
      _ = (Finset.univ.image repVal).card := Set.ncard_coe_finset _
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  have h_tower : P[X₀ | 𝒢n] =ᵐ[P] Xn := condExp_condExp_of_le h𝒢n_le h𝒢
  have hX₀_Icc : ∀ᵐ ω ∂P, X₀ ω ∈ Set.Icc (0 : ℝ) 1 := condExp_indicator_one_ae_mem_Icc h𝒢 hA
  have h_atom_bounds : ∀ k : Fin n, ∀ᵐ ω ∂P, b ω = k.1 →
      (k.1 : ℝ) / (n : ℝ) ≤ Xn ω ∧ Xn ω ≤ ((k.1 : ℝ) + 1) / (n : ℝ) := by
    intro k
    let Gk : Set Ω := b ⁻¹' {k.1}
    have hGk_𝒢n : MeasurableSet[𝒢n] Gk := ⟨{k.1}, measurableSet_singleton _, rfl⟩
    have hGk_mΩ : MeasurableSet[mΩ] Gk := h𝒢n _ hGk_𝒢n
    let cLo : ℝ := (k.1 : ℝ) / (n : ℝ)
    let cHi : ℝ := ((k.1 : ℝ) + 1) / (n : ℝ)
    have h_ind_lo : Gk.indicator (fun _ ↦ cLo) ≤ᵐ[P] Gk.indicator X₀ := by
      filter_upwards [hX₀_Icc] with ω hωIcc
      by_cases hω : ω ∈ Gk
      · simp only [hω, Set.indicator_of_mem]
        have hb := (discretizeBinNat_bounds hn hωIcc).1
        rwa [show discretizeBinNat n (X₀ ω) = k.1 from hω] at hb
      · simp [hω]
    have h_ind_hi : Gk.indicator X₀ ≤ᵐ[P] Gk.indicator (fun _ ↦ cHi) := by
      filter_upwards [hX₀_Icc] with ω hωIcc
      by_cases hω : ω ∈ Gk
      · simp only [hω, Set.indicator_of_mem]
        have hb := (discretizeBinNat_bounds hn hωIcc).2
        rwa [show discretizeBinNat n (X₀ ω) = k.1 from hω] at hb
      · simp [hω]
    have h_ce_lo : P[Gk.indicator (fun _ ↦ cLo) | 𝒢n] ≤ᵐ[P] P[Gk.indicator X₀ | 𝒢n] :=
      condExp_mono ((integrable_const cLo).indicator hGk_mΩ)
        (integrable_condExp.indicator hGk_mΩ) h_ind_lo
    have h_ce_hi : P[Gk.indicator X₀ | 𝒢n] ≤ᵐ[P] P[Gk.indicator (fun _ ↦ cHi) | 𝒢n] :=
      condExp_mono (integrable_condExp.indicator hGk_mΩ)
        ((integrable_const cHi).indicator hGk_mΩ) h_ind_hi
    have h_pull_const : ∀ c : ℝ,
        P[Gk.indicator (fun _ ↦ c) | 𝒢n] =ᵐ[P] Gk.indicator (fun _ ↦ c) := fun c ↦
      (condExp_indicator (integrable_const c) hGk_𝒢n).trans (by rw [condExp_const (μ := P) h𝒢n c])
    have h_pull_X₀ : P[Gk.indicator X₀ | 𝒢n] =ᵐ[P] Gk.indicator Xn := by
      refine (condExp_indicator integrable_condExp hGk_𝒢n).trans ?_
      filter_upwards [h_tower] with ω hω
      by_cases hωG : ω ∈ Gk
      · simp only [hωG, Set.indicator_of_mem]; exact hω
      · simp [hωG]
    filter_upwards [h_pull_const cLo, h_pull_const cHi, h_pull_X₀, h_ce_lo, h_ce_hi] with
      ω hpl hph hpX hcl hch hωk
    have hωG : ω ∈ Gk := hωk
    refine ⟨?_, ?_⟩
    · have := (hpl.symm.trans_le hcl).trans_eq hpX; simpa [hωG] using this
    · have := (hpX.symm.trans_le hch).trans_eq hph; simpa [hωG] using this
  have h_approx : ∀ᵐ ω ∂P, |X ω - Xn ω| ≤ 1 / (n : ℝ) := by
    filter_upwards [hX, hX₀_Icc, (ae_all_iff (μ := P)).mpr h_atom_bounds] with ω hXω hX₀ω hall
    let k : Fin n := ⟨b ω, discretizeBinNat_lt hn (X₀ ω)⟩
    obtain ⟨hXn_lo, hXn_hi⟩ := hall k rfl
    obtain ⟨hX₀_lo, hX₀_hi⟩ := discretizeBinNat_bounds hn hX₀ω
    have hk_eq : (discretizeBinNat n (X₀ ω) : ℝ) = (k.1 : ℝ) := rfl
    rw [hk_eq] at hX₀_lo hX₀_hi
    have h_diff : ((k.1 : ℝ) + 1) / (n : ℝ) - (k.1 : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by ring
    rw [hXω, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  exact ⟨𝒢n, h𝒢n_le, Xn, rfl, h_fin, h_card, h_approx⟩

/-- Every coherent independent pair `(X, Y)` can be approximated within `1 / n` almost everywhere
in each coordinate by a finite-valued coherent independent pair `(Xn, Yn)` taking at most `n`
values in each coordinate. -/
theorem IsCoherentIndepPair.exists_isFiniteCoherentIndepPair_ae_abs_sub_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IsCoherentIndepPair P X Y) {n : ℕ} (hn : 0 < n) :
    ∃ Xn Yn : Ω → ℝ,
      IsFiniteCoherentIndepPair P n Xn Yn ∧
      (∀ᵐ ω ∂P, |X ω - Xn ω| ≤ 1 / (n : ℝ)) ∧
      (∀ᵐ ω ∂P, |Y ω - Yn ω| ≤ 1 / (n : ℝ)) := by
  have := hXY.isProbabilityMeasure
  obtain ⟨𝒢, ℋ, h𝒢, hℋ, A, hA, hIndep, hX, hY⟩ :=
    (isCoherentIndepPair_iff_exists_indep P X Y).mp hXY
  obtain ⟨𝒢n, h𝒢n_le, Xn, rfl, hXn_fin, hXn_card, hXn_approx⟩ :=
    exists_discretized_condExp h𝒢 hA hX hn
  obtain ⟨ℋn, hℋn_le, Yn, rfl, hYn_fin, hYn_card, hYn_approx⟩ :=
    exists_discretized_condExp hℋ hA hY hn
  have hCI_n : IsCoherentIndepPair (mΩ := mΩ) P
      (P[A.indicator (1 : Ω → ℝ) | 𝒢n]) (P[A.indicator (1 : Ω → ℝ) | ℋn]) :=
    (isCoherentIndepPair_iff_exists_indep (mΩ := mΩ) P _ _).mpr
      ⟨𝒢n, ℋn, h𝒢n_le.trans h𝒢, hℋn_le.trans hℋ, A, hA,
        indep_of_indep_of_le hIndep h𝒢n_le hℋn_le,
        Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  exact ⟨_, _, ⟨hCI_n, hXn_fin, hXn_card, hYn_fin, hYn_card⟩, hXn_approx, hYn_approx⟩

/-- If `P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * δ * (1 - δ)` holds for all `δ ∈ (1 / 2, 1]` and all
finite-valued coherent independent pairs on `(Ω, mΩ, P)`, then it holds for every coherent
independent pair `(X, Y)` on `(Ω, mΩ, P)` and every `δ ∈ (1 / 2, 1]`. -/
theorem measureReal_abs_sub_ge_le_of_forall_isFiniteCoherentIndepPair
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hfin : ∀ δ ∈ Set.Ioc (1 / 2 : ℝ) 1, ∀ n : ℕ, 0 < n → ∀ X Y : Ω → ℝ,
      IsFiniteCoherentIndepPair P n X Y →
      P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * δ * (1 - δ))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) {X Y : Ω → ℝ}
    (hXY : IsCoherentIndepPair P X Y) :
    P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * δ * (1 - δ) := by
  rcases hδ with ⟨hδ_gt, hδ_le⟩
  have h_two_div : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_δn : Filter.Tendsto (fun n : ℕ ↦ δ - (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds δ) := by
    simpa using tendsto_const_nhds.sub h_two_div
  have h_rhs : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (δ - (2 : ℝ) / (n : ℝ)) * (1 - (δ - (2 : ℝ) / (n : ℝ))))
      Filter.atTop (nhds (2 * δ * (1 - δ))) :=
    (tendsto_const_nhds.mul h_δn).mul (tendsto_const_nhds.sub h_δn)
  have h_ev_bound : ∀ᶠ n : ℕ in Filter.atTop,
      P.real {ω | δ ≤ |X ω - Y ω|} ≤
        2 * (δ - (2 : ℝ) / (n : ℝ)) * (1 - (δ - (2 : ℝ) / (n : ℝ))) := by
    filter_upwards [Filter.eventually_gt_atTop 0,
      h_two_div.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ - 1 / 2))] with n hn h2n
    let δn : ℝ := δ - (2 : ℝ) / (n : ℝ)
    have hδn_mem : δn ∈ Set.Ioc (1 / 2 : ℝ) 1 := by
      have h_nonneg : 0 ≤ (2 : ℝ) / (n : ℝ) := by positivity
      exact ⟨by dsimp [δn]; linarith, by dsimp [δn]; linarith⟩
    obtain ⟨Xn, Yn, hXYn, hXn, hYn⟩ :=
      hXY.exists_isFiniteCoherentIndepPair_ae_abs_sub_le hn
    have h_ae_sub : ({ω | δ ≤ |X ω - Y ω|} : Set Ω) ≤ᵐ[P] {ω | δn ≤ |Xn ω - Yn ω|} := by
      filter_upwards [hXn, hYn] with ω hXω hYω hω
      change δ ≤ |X ω - Y ω| at hω
      have h_eq : X ω - Y ω = (X ω - Xn ω) + (Xn ω - Yn ω) + (Yn ω - Y ω) := by ring
      have h_tri1 := abs_add_le ((X ω - Xn ω) + (Xn ω - Yn ω)) (Yn ω - Y ω)
      have h_tri2 := abs_add_le (X ω - Xn ω) (Xn ω - Yn ω)
      rw [← h_eq, abs_sub_comm (Yn ω) (Y ω)] at h_tri1
      dsimp only [δn]
      have h_two : (1 : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ) = (2 : ℝ) / (n : ℝ) := by ring
      linarith
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae h_ae_sub)).trans
      (hfin δn hδn_mem n hn Xn Yn hXYn)
  exact ge_of_tendsto h_rhs h_ev_bound

end Papers.arxiv_2204_07219

end
