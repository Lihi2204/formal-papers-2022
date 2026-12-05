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

public import Papers.arxiv_2207_04150.FirstCorrespondence

import PaperLib.Combinatorics.BohrRank.CompactBrauer
import PaperLib.Combinatorics.BohrRank.CompactRoth
import PaperLib.Combinatorics.BohrRank.CompactSumsets
import Papers.arxiv_2207_04150.Background
import Papers.arxiv_2207_04150.FurstenbergShift

/-!
# Compact Bohr Theorems, First Correspondence Principle, Theorem 1.2, and Bergelson–Ruzsa

Formalization of §1.1 (`\label{th:br}` and necessity of `s₁ + s₂ + s₃ = 0`), §1.2
(`\label{th:ll_compact}` (i)–(ii)), §1.3 (`\label{th:main-density}` and the automorphism remark),
and §6 of
Griesmer–Le–Lê, *Bohr sets in sumsets II: countable abelian groups* (`arXiv:2207.04150v1`;
`main.tex`).

## Main declarations
* `Papers.arxiv_2207_04150.th_ll_compact_density`,
  `Papers.arxiv_2207_04150.th_ll_compact_partition`: Theorem D (`\label{th:ll_compact}` (i)–(ii))
  on compact abelian groups.
* `Papers.arxiv_2207_04150.lem_support_bohr_countable`,
  `Papers.arxiv_2207_04150.lem_correspondence_funny`: Propositions 6.1 and 6.2
  (First Correspondence Principle).
* `Papers.arxiv_2207_04150.th_main_density`,
  `Papers.arxiv_2207_04150.th_main_density_of_isEquiv`,
  `Papers.arxiv_2207_04150.th_br`,
  `Papers.arxiv_2207_04150.not_containsBohrSet_of_sum_ne_zero_int`: Theorem 1.2, its
  automorphism-without-commutativity remark, Theorem B (Bergelson–Ruzsa), and
  necessity of `s₁ + s₂ + s₃ = 0`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Complex Filter Function MeasureTheory Set TopologicalAddGroup TopologicalSpace Topology
open scoped BigOperators ENNReal Pointwise symmDiff

universe u v

/-! ### Section 1: Compact Abelian Group Bohr Theorems (§1.2 `th:ll_compact`) -/

section CompactResults

/-- **Theorem D (`\label{th:ll_compact}` (i), Le–Lê)**: for commuting finite-index continuous
endomorphisms `φ₁, φ₂, φ₃ : K →ₜ+ K` of a compact abelian group `K` with `φ₁ + φ₂ + φ₃ = 0` and
measurable `A ⊆ K` of Haar probability `≥ δ > 0`, `φ₁ '' A + φ₂ '' A + φ₃ '' A` contains a
Bohr-`(k, η)` set whose rank and radius depend only on `δ` and the index bounds `m₁, m₂, m₃`. -/
theorem th_ll_compact_density {δ : ℝ} (hδ : 0 < δ) {m₁ m₂ m₃ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ φ₃ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex] [φ₃.toAddMonoidHom.range.FiniteIndex],
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        φ₃.toAddMonoidHom.range.index ≤ m₃ →
        (∀ x : K, φ₁ x + φ₂ x + φ₃ x = 0) →
        φ₂.comp φ₃ = φ₃.comp φ₂ →
        ∀ {A : Set K}, MeasurableSet A → δ ≤ (addHaarProb K).real A →
          ContainsBohrSetOfRank k η (φ₁ '' A + φ₂ '' A + φ₃ '' A) :=
  exists_containsBohrSetOfRank_add3_image_of_comm.{u} hδ hm₁ hm₂ hm₃

/-- **Theorem D (`\label{th:ll_compact}` (ii), Le–Lê)**: for commuting finite-index continuous
endomorphisms `φ₁, φ₂ : K →ₜ+ K` of a compact abelian group `K` and any measurable cover
`K = ⋃ i : Fin r, A i`, some cell satisfies that `φ₁ '' A i + φ₂ '' A i - φ₂ '' A i` contains a
Bohr-`(k, η)` set whose rank and radius depend only on `r, m₁, m₂`. -/
theorem th_ll_compact_partition {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex],
        φ₁.comp φ₂ = φ₂.comp φ₁ →
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        ∀ (A : Fin r → Set K), (∀ i, MeasurableSet (A i)) → (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' A i + φ₂ '' A i - φ₂ '' A i) :=
  exists_containsBohrSetOfRank_add_sub_of_cover.{u} hr hm₁ hm₂

end CompactResults

/-! ### Section 2: First Correspondence Principle (§6 Propositions 6.1 and 6.2) -/

section FirstCorrespondence

private lemma range_neg_eq' {G : Type*} [AddCommGroup G] (φ : G →+ G) : (-φ).range = φ.range := by
  ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩

/-- **Proposition 6.1**: for `δ > 0` and positive
`m₁, m₂, m₃ : ℕ`, there exist `k : ℕ` and `η > 0` such that for every countable discrete abelian
group `G`, finite-index endomorphisms `φ₁, φ₂, φ₃ : G →+ G` with `φ₁ + φ₂ + φ₃ = 0` and indices
`≤ m₁, m₂, m₃`, every ergodic `G`-system `(X, μ, T)` with separable `L²(μ)`, and every measurable
`f : X → [0, 1]` with `δ ≤ ∫ f dμ`, the support of
`I(w) := UC-lim ∫ f · T_{φ₃ g} f · T_{w - φ₂ g} f` contains a Bohr-`(k, η)` set. -/
theorem lem_support_bohr_countable {δ : ℝ} (hδ : 0 < δ) {m₁ m₂ m₃ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {G : Type u} {X : Type v}
        [AddCommGroup G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
        [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
        {T : G → X → X}, T 0 = id → (∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) →
        (∀ g, MeasurePreserving (T g) μ μ) →
        (∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) → μ E = 0 ∨ μ E = 1) →
        ∀ (φ₁ φ₂ φ₃ : G →+ G) [φ₁.range.FiniteIndex] [φ₂.range.FiniteIndex]
          [φ₃.range.FiniteIndex],
          φ₁.range.index ≤ m₁ → φ₂.range.index ≤ m₂ → φ₃.range.index ≤ m₃ →
          (∀ g : G, φ₁ g + φ₂ g + φ₃ g = 0) →
          ∀ {f : X → ℝ}, Measurable f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
            δ ≤ ∫ x, f x ∂μ →
            ContainsBohrSetOfRank k η
              {w : G | ∃ L : ℝ, 0 < L ∧
                HasUCLim (fun g : G ↦ ∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ) L} := by
  obtain ⟨k, η, hη, hroth⟩ :=
    exists_containsBohrSetOfRank_roth_integral_shifted.{u} hδ hm₁ hm₂ hm₃
  refine ⟨k, η, hη, fun {G} {X} _ _ _ _ _ μ _ _ T hT₀ hT_add hT_mp hT_erg φ₁ φ₂ φ₃ _ _ _
      hm₁_le hm₂_le hm₃_le hsum f hf_meas hf_mem hf_mean ↦ ?_⟩
  have h23_eq : (φ₂ + φ₃).range = φ₁.range := by
    have : φ₂ + φ₃ = -φ₁ := AddMonoidHom.ext fun g ↦ eq_neg_of_add_eq_zero_right
      (by simpa [add_comm, add_left_comm] using hsum g)
    rw [this, range_neg_eq']
  have h23_fi : (φ₂ + φ₃).range.FiniteIndex := by rw [h23_eq]; infer_instance
  obtain ⟨K, _, _, _, _, _, _, _, τ, ψ₂, ψ₃, fK, -, hfK_meas, hfK_mem, hfK_int, -, -,
    hfi₂, hfi₃, hfi₂₃, hidx₂, hidx₃, hidx₂₃, hlim⟩ :=
    prop_reduce_to_integral hT₀ hT_add hT_mp hT_erg hf_meas hf_mem φ₂ φ₃
  let ψ₁ : K →ₜ+ K := -(ψ₂ + ψ₃)
  have hψ₁_rng : ψ₁.toAddMonoidHom.range = (ψ₂ + ψ₃).toAddMonoidHom.range := by
    change (-(ψ₂ + ψ₃).toAddMonoidHom).range = _; exact range_neg_eq' _
  have hfi₁ : ψ₁.toAddMonoidHom.range.FiniteIndex := by rw [hψ₁_rng]; exact hfi₂₃
  have hidx₁ : ψ₁.toAddMonoidHom.range.index ≤ m₁ := by
    rw [hψ₁_rng]; exact hidx₂₃.trans (by rw [h23_eq]; exact hm₁_le)
  have hbohr_K := hroth ψ₁ ψ₂ ψ₃ hidx₁ (hidx₂.trans hm₂_le) (hidx₃.trans hm₃_le)
    (fun z ↦ by change -(ψ₂ z + ψ₃ z) + ψ₂ z + ψ₃ z = 0; abel)
    hfK_meas.aestronglyMeasurable hfK_mem (hfK_int.symm ▸ hf_mean)
  obtain ⟨B, hB, hB_sub⟩ := containsBohrSetOfRank_iff_exists_subset.mp hbohr_K
  exact containsBohrSetOfRank_iff_exists_subset.mpr
    ⟨τ.toAddMonoidHom ⁻¹' B, lem_from_kronecker_up_discrete τ.toAddMonoidHom hB,
      fun w hw ↦ ⟨_, hB_sub hw, hlim w⟩⟩

/-- **Proposition 6.2 (`\label{lem:correspondence_funny}`, First Correspondence Principle)**:
for countable discrete abelian `G`, `A ⊆ G`, and commuting finite-index endomorphisms
`φ₁, φ₂, φ₃ : G →+ G` with `φ₁ + φ₂ + φ₃ = 0`, there exist an ergodic `G`-system `(X, μ, T)`
with separable `L²(μ)` and measurable `f : X → [0, 1]` with `∫ f dμ = upperBanachDensity A` such
that the uniform Cesàro limit `I(w)` exists in `[0, 1]` for every `w : G` and satisfies
`φ₃ w ∈ φ₁ '' A + φ₂ '' A + φ₃ '' A` whenever `I(w) > 0`. -/
theorem lem_correspondence_funny {G : Type u} [AddCommGroup G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G]
    (A : Set G) (φ₁ φ₂ φ₃ : G →+ G) [φ₁.range.FiniteIndex] [φ₂.range.FiniteIndex]
    [φ₃.range.FiniteIndex] (hsum : ∀ g : G, φ₁ g + φ₂ g + φ₃ g = 0)
    (hcomm : φ₂.comp φ₃ = φ₃.comp φ₂) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (T : G → X → X) (f : X → ℝ),
      IsProbabilityMeasure μ ∧ SeparableSpace (Lp ℂ 2 μ) ∧
      T 0 = id ∧ (∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) ∧
      (∀ g : G, MeasurePreserving (T g) μ μ) ∧
      (∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) → μ E = 0 ∨ μ E = 1) ∧
      Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x, f x ∂μ = upperBanachDensity A) ∧
      (∀ w : G, ∃ L ∈ Set.Icc (0 : ℝ) 1, HasUCLim (fun g : G ↦
        ∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ) L) ∧
      ∀ w : G,
        (∃ L : ℝ, 0 < L ∧ HasUCLim (fun g : G ↦
          ∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ) L) →
        φ₃ w ∈ φ₁ '' A + φ₂ '' A + φ₃ '' A := by
  obtain ⟨μ, hprob, -, hmp, herg, hzero, hinter⟩ := exists_ergodic_shift_measure_three A
  have hsep : SeparableSpace (Lp ℂ 2 μ) := separableSpace_lp_orbitClosureSet A μ
  let T : G → ↥(orbitClosureSet A) → ↥(orbitClosureSet A) := fun g ↦ shiftHomeo A g
  have hT₀ : T 0 = id := funext fun x ↦ by simp [T]
  have hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂ := fun g₁ g₂ ↦ funext (shiftHomeo_add A g₁ g₂)
  let f : ↥(orbitClosureSet A) → ℝ := (zeroCylSub A).indicator 1
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_zeroCylSub A)
  have hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ zeroCylSub A <;> simp [f, hx]
  have hf_int : ∫ x, f x ∂μ = upperBanachDensity A :=
    (integral_indicator_one (measurableSet_zeroCylSub A)).trans hzero
  have h23_fi : (φ₂ + φ₃).range.FiniteIndex := by
    have : φ₂ + φ₃ = -φ₁ := AddMonoidHom.ext fun g ↦ eq_neg_of_add_eq_zero_right
      (by simpa [add_comm, add_left_comm] using hsum g)
    rw [this, range_neg_eq']; infer_instance
  obtain ⟨K, _, _, _, _, _, _, _, τ, ψ₂, ψ₃, fK, -, -, hfK_mem, -, -, -, -, -, -, -, -, -, hlim⟩ :=
    prop_reduce_to_integral hT₀ hT_add hmp herg hf_meas hf_mem φ₂ φ₃
  refine ⟨↥(orbitClosureSet A), inferInstance, μ, T, f, hprob, hsep, hT₀, hT_add, hmp, herg,
    hf_meas, hf_mem, hf_int, fun w ↦ ⟨_, ⟨?_, ?_⟩, hlim w⟩, fun w ⟨L, hL, hUC⟩ ↦ ?_⟩
  · exact integral_nonneg fun t ↦ integral_nonneg fun z ↦
      mul_nonneg (mul_nonneg (hfK_mem _).1 (hfK_mem _).1) (hfK_mem _).1
  · refine (integral_mono_of_nonneg (ae_of_all _ fun t ↦ integral_nonneg fun z ↦
      mul_nonneg (mul_nonneg (hfK_mem _).1 (hfK_mem _).1) (hfK_mem _).1) (integrable_const (1 : ℝ))
      (ae_of_all _ fun t ↦ (integral_mono_of_nonneg (ae_of_all _ fun z ↦
        mul_nonneg (mul_nonneg (hfK_mem _).1 (hfK_mem _).1) (hfK_mem _).1)
          (integrable_const (1 : ℝ))
        (ae_of_all _ fun z ↦ by
          have h12 : fK z * fK (z + ψ₃ t) ≤ 1 :=
            (mul_le_of_le_one_left (hfK_mem _).1 (hfK_mem _).2).trans (hfK_mem _).2
          exact (mul_le_of_le_one_left (hfK_mem _).1 h12).trans (hfK_mem _).2)).trans_eq
        (by simp))).trans_eq (by simp)
  · obtain ⟨F, hF⟩ := exists_isFolnerSeq G
    obtain ⟨N, hN⟩ := (((hasUCLim_def _ _).mp hUC F hF).eventually (lt_mem_nhds hL)).exists
    have hex_g : ∃ g ∈ F N,
        0 < ∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ := by
      by_contra hall; push Not at hall
      have hle : (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N,
          ∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ ≤ 0 :=
        smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonpos hall)
      linarith
    obtain ⟨g, -, hg_pos⟩ := hex_g
    set E := zeroCylSub A ∩ shiftHomeo A (φ₃ g) ⁻¹' zeroCylSub A ∩
      shiftHomeo A (w - φ₂ g) ⁻¹' zeroCylSub A
    have hE_meas : MeasurableSet E :=
      ((measurableSet_zeroCylSub A).inter
        ((measurableSet_zeroCylSub A).preimage (shiftHomeo A (φ₃ g)).measurable)).inter
        ((measurableSet_zeroCylSub A).preimage (shiftHomeo A (w - φ₂ g)).measurable)
    have hint_eq : ∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ = μ.real E := by
      rw [← integral_indicator_one hE_meas]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases h1 : x ∈ zeroCylSub A <;>
        by_cases h2 : shiftHomeo A (φ₃ g) x ∈ zeroCylSub A <;>
        by_cases h3 : shiftHomeo A (w - φ₂ g) x ∈ zeroCylSub A <;>
        simp [E, f, T, h1, h2, h3]
    have hdens_pos : 0 < upperBanachDensity
        (A ∩ ((-(φ₃ g)) +ᵥ A) ∩ ((-(w - φ₂ g)) +ᵥ A)) :=
      hg_pos.trans_le (hint_eq ▸ hinter (φ₃ g) (w - φ₂ g))
    have hne : (A ∩ ((-(φ₃ g)) +ᵥ A) ∩ ((-(w - φ₂ g)) +ᵥ A)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, upperBanachDensity_empty] at hdens_pos
      exact lt_irrefl _ hdens_pos
    obtain ⟨h, ⟨hhA, hh2⟩, hh3⟩ := hne
    have hh2' : h + φ₃ g ∈ A := by simpa [add_comm] using mem_vadd_set_iff_neg_vadd_mem.mp hh2
    have hh3' : h + w - φ₂ g ∈ A := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        mem_vadd_set_iff_neg_vadd_mem.mp hh3
    refine ⟨φ₁ h + φ₂ (h + φ₃ g),
      ⟨φ₁ h, ⟨h, hhA, rfl⟩, φ₂ (h + φ₃ g), ⟨h + φ₃ g, hh2', rfl⟩, rfl⟩,
      φ₃ (h + w - φ₂ g), ⟨h + w - φ₂ g, hh3', rfl⟩, ?_⟩
    have h23 : φ₃ (φ₂ g) = φ₂ (φ₃ g) := (DFunLike.congr_fun hcomm g).symm
    have h0 : φ₁ h + φ₂ h + φ₃ h = 0 := hsum h
    calc φ₁ h + φ₂ (h + φ₃ g) + φ₃ (h + w - φ₂ g)
        = (φ₁ h + φ₂ h + φ₃ h) + (φ₂ (φ₃ g) - φ₃ (φ₂ g)) + φ₃ w := by
          simp only [map_add, map_sub]; abel
      _ = φ₃ w := by rw [h0, h23, sub_self, zero_add, zero_add]

end FirstCorrespondence

/-! ### Section 3: Theorem 1.2 (`th:main-density`) and Theorem B (`th:br`, Bergelson–Ruzsa) -/

section MainDensityAndBergelsonRuzsa

/-- **Theorem 1.2**: for `δ > 0` and positive `m₁, m₂, m₃ : ℕ`, there
exist `k : ℕ` and `η > 0` depending only on `δ, m₁, m₂, m₃` such that for every countable discrete
abelian group `G`, commuting finite-index endomorphisms `φ₁, φ₂, φ₃ : G →+ G` with
`φ₁ + φ₂ + φ₃ = 0` and indices `≤ m₁, m₂, m₃`, and every `A ⊆ G` with `δ ≤ upperBanachDensity A`,
`φ₁ '' A + φ₂ '' A + φ₃ '' A` contains a Bohr-`(k, η)` set. -/
theorem th_main_density {δ : ℝ} (hδ : 0 < δ) {m₁ m₂ m₃ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {G : Type u} [AddCommGroup G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
        (φ₁ φ₂ φ₃ : G →+ G) [φ₁.range.FiniteIndex] [φ₂.range.FiniteIndex]
        [φ₃.range.FiniteIndex],
        φ₁.range.index ≤ m₁ → φ₂.range.index ≤ m₂ → φ₃.range.index ≤ m₃ →
        (∀ g : G, φ₁ g + φ₂ g + φ₃ g = 0) →
        φ₂.comp φ₃ = φ₃.comp φ₂ →
        ∀ {A : Set G}, δ ≤ upperBanachDensity A →
          ContainsBohrSetOfRank k η (φ₁ '' A + φ₂ '' A + φ₃ '' A) := by
  obtain ⟨k₀, η₀, hη₀, hsupp⟩ := lem_support_bohr_countable.{u, u} hδ hm₁ hm₂ hm₃
  refine ⟨bohrImageRankBound k₀ η₀ m₃, Real.sqrt 2, Real.sqrt_pos.mpr two_pos,
    fun {G} _ _ _ _ φ₁ φ₂ φ₃ _ _ _ hm₁_le hm₂_le hm₃_le hsum hcomm A hA ↦ ?_⟩
  obtain ⟨X, _, μ, T, f, hprob, hsep, hT₀, hT_add, hmp, herg, hf_meas, hf_mem, hf_int, -, hcorr⟩ :=
    lem_correspondence_funny A φ₁ φ₂ φ₃ hsum hcomm
  have hbohr := hsupp hT₀ hT_add hmp herg φ₁ φ₂ φ₃ hm₁_le hm₂_le hm₃_le hsum hf_meas hf_mem
    (hf_int.symm ▸ hA)
  exact (containsBohrSetOfRank_image_of_finiteIndex_discrete_of_contains φ₃ hm₃_le hbohr).mono
    le_rfl (Real.sqrt_pos.mpr two_pos) le_rfl (by rintro _ ⟨w, hw, rfl⟩; exact hcorr w hw)

private lemma finiteIndex_and_index_comp_equiv {G : Type*} [AddCommGroup G] (e : G ≃+ G)
    (φ : G →+ G) [φ.range.FiniteIndex] :
    (e.symm.toAddMonoidHom.comp φ).range.FiniteIndex ∧
      (e.symm.toAddMonoidHom.comp φ).range.index = φ.range.index := by
  let ψ := e.symm.toAddMonoidHom.comp φ
  have hle₁ : ψ.range ≤ φ.range.comap e.toAddMonoidHom := by
    rintro _ ⟨g, rfl⟩; exact ⟨g, by simp [ψ]⟩
  have hle₂ : φ.range ≤ ψ.range.comap e.symm.toAddMonoidHom := by
    rintro _ ⟨g, rfl⟩; exact ⟨g, rfl⟩
  let q : G ⧸ ψ.range ≃ G ⧸ φ.range :=
    { toFun := QuotientAddGroup.map ψ.range φ.range e.toAddMonoidHom hle₁
      invFun := QuotientAddGroup.map φ.range ψ.range e.symm.toAddMonoidHom hle₂
      left_inv := fun x ↦ QuotientAddGroup.induction_on x fun g ↦ by simp
      right_inv := fun x ↦ QuotientAddGroup.induction_on x fun g ↦ by simp }
  have _ : Finite (G ⧸ φ.range) := AddSubgroup.finite_quotient_of_finiteIndex
  have _ : Finite (G ⧸ ψ.range) := Finite.of_equiv _ q.symm
  refine ⟨AddSubgroup.finiteIndex_of_finite_quotient, ?_⟩
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card, Nat.card_congr q]

/-- **Automorphism Remark (§1.3, `main.tex` L401–411)**: the commutativity hypothesis in Theorem 1.2
may be omitted whenever one of the endomorphisms (here `e₁ : G ≃+ G`) is an automorphism. -/
theorem th_main_density_of_isEquiv {δ : ℝ} (hδ : 0 < δ) {m₂ m₃ : ℕ}
    (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {G : Type u} [AddCommGroup G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
        (e₁ : G ≃+ G) (φ₂ φ₃ : G →+ G) [φ₂.range.FiniteIndex] [φ₃.range.FiniteIndex],
        φ₂.range.index ≤ m₂ → φ₃.range.index ≤ m₃ →
        (∀ g : G, e₁ g + φ₂ g + φ₃ g = 0) →
        ∀ {A : Set G}, δ ≤ upperBanachDensity A →
          ContainsBohrSetOfRank k η (e₁ '' A + φ₂ '' A + φ₃ '' A) := by
  obtain ⟨k, η, hη, hmain⟩ := th_main_density.{u} hδ Nat.one_pos hm₂ hm₃
  refine ⟨k, η, hη, fun {G} _ _ _ _ e₁ φ₂ φ₃ _ _ hm₂_le hm₃_le hsum A hA ↦ ?_⟩
  let ψ₁ : G →+ G := AddMonoidHom.id G
  let ψ₂ : G →+ G := e₁.symm.toAddMonoidHom.comp φ₂
  let ψ₃ : G →+ G := e₁.symm.toAddMonoidHom.comp φ₃
  have hψ₁_rng : ψ₁.range = ⊤ := eq_top_iff.mpr fun g _ ↦ ⟨g, rfl⟩
  have hfi₁ : ψ₁.range.FiniteIndex := by rw [hψ₁_rng]; infer_instance
  have hidx₁ : ψ₁.range.index ≤ 1 := by rw [hψ₁_rng, AddSubgroup.index_top]
  obtain ⟨hfi₂, hidx₂⟩ := finiteIndex_and_index_comp_equiv e₁ φ₂
  obtain ⟨hfi₃, hidx₃⟩ := finiteIndex_and_index_comp_equiv e₁ φ₃
  have hψ_sum : ∀ g : G, ψ₁ g + ψ₂ g + ψ₃ g = 0 := fun g ↦ by
    change g + e₁.symm (φ₂ g) + e₁.symm (φ₃ g) = 0
    apply e₁.injective
    simp only [map_add, AddEquiv.apply_symm_apply, map_zero]
    exact hsum g
  have hψ_comm : ψ₂.comp ψ₃ = ψ₃.comp ψ₂ := AddMonoidHom.ext fun g ↦ by
    have h2 (x : G) : ψ₂ x = -x - ψ₃ x := by
      have hx := hψ_sum x; change x + ψ₂ x + ψ₃ x = 0 at hx
      calc ψ₂ x = (x + ψ₂ x + ψ₃ x) - x - ψ₃ x := by abel
        _ = -x - ψ₃ x := by rw [hx]; abel
    calc ψ₂ (ψ₃ g) = -ψ₃ g - ψ₃ (ψ₃ g) := h2 (ψ₃ g)
      _ = ψ₃ (-g - ψ₃ g) := by simp [map_sub, map_neg]
      _ = ψ₃ (ψ₂ g) := by rw [← h2 g]
  have hbohr := hmain ψ₁ ψ₂ ψ₃ hidx₁ (hidx₂.symm ▸ hm₂_le) (hidx₃.symm ▸ hm₃_le) hψ_sum hψ_comm hA
  obtain ⟨B, hB, hB_sub⟩ := containsBohrSetOfRank_iff_exists_subset.mp hbohr
  let e₁t : G ≃ₜ+ G :=
    { toAddEquiv := e₁
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine containsBohrSetOfRank_iff_exists_subset.mpr ⟨e₁t '' B, hB.addEquiv_image e₁t, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases hB_sub hx with ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, rfl⟩
  refine ⟨e₁ a₁ + φ₂ a₂, ⟨e₁ a₁, ⟨a₁, ha₁, rfl⟩, φ₂ a₂, ⟨a₂, ha₂, rfl⟩, rfl⟩,
    φ₃ a₃, ⟨a₃, ha₃, rfl⟩, ?_⟩
  symm
  change e₁ (a₁ + e₁.symm (φ₂ a₂) + e₁.symm (φ₃ a₃)) = e₁ a₁ + φ₂ a₂ + φ₃ a₃
  simp only [map_add, AddEquiv.apply_symm_apply]

private def intMulHom (s : ℤ) : ℤ →+ ℤ where
  toFun n := s * n
  map_zero' := mul_zero s
  map_add' := mul_add s

private lemma finiteIndex_and_index_intMulHom {s : ℤ} (hs : s ≠ 0) :
    (intMulHom s).range.FiniteIndex ∧ (intMulHom s).range.index = s.natAbs := by
  have : NeZero s.natAbs := ⟨Int.natAbs_ne_zero.mpr hs⟩
  let f : ℤ →+ ZMod s.natAbs := Int.castAddHom (ZMod s.natAbs)
  have hker : f.ker = (intMulHom s).range := by
    ext n
    change (n : ZMod s.natAbs) = 0 ↔ ∃ x : ℤ, s * x = n
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd, dvd_def]
    exact exists_congr fun _ ↦ eq_comm
  have heq : ℤ ⧸ (intMulHom s).range ≃+ ZMod s.natAbs :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f ZMod.intCast_surjective)
  have _ : Finite (ℤ ⧸ (intMulHom s).range) := Finite.of_equiv (ZMod s.natAbs) heq.symm.toEquiv
  refine ⟨AddSubgroup.finiteIndex_of_finite_quotient, ?_⟩
  rw [AddSubgroup.index_eq_card, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- **Theorem B (`\label{th:br}`, Bergelson–Ruzsa)**: for nonzero integers `s₁, s₂, s₃` with
`s₁ + s₂ + s₃ = 0` and `δ > 0`, there exist `k : ℕ` and `η > 0` depending only on `s₁, s₂, s₃, δ`
such that for every `A ⊆ ℤ` with `δ ≤ upperBanachDensity A`,
`s₁ · A + s₂ · A + s₃ · A` contains a Bohr-`(k, η)` set. -/
theorem th_br {s₁ s₂ s₃ : ℤ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0)
    (hsum : s₁ + s₂ + s₃ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {A : Set ℤ}, δ ≤ upperBanachDensity A →
        ContainsBohrSetOfRank k η
          ((fun n : ℤ ↦ s₁ * n) '' A + (fun n : ℤ ↦ s₂ * n) '' A +
            (fun n : ℤ ↦ s₃ * n) '' A) := by
  obtain ⟨hfi₁, hidx₁⟩ := finiteIndex_and_index_intMulHom hs₁
  obtain ⟨hfi₂, hidx₂⟩ := finiteIndex_and_index_intMulHom hs₂
  obtain ⟨hfi₃, hidx₃⟩ := finiteIndex_and_index_intMulHom hs₃
  obtain ⟨k, η, hη, hmain⟩ := th_main_density.{0} hδ
    (Int.natAbs_pos.mpr hs₁) (Int.natAbs_pos.mpr hs₂) (Int.natAbs_pos.mpr hs₃)
  refine ⟨k, η, hη, fun {A} hA ↦ ?_⟩
  exact hmain (intMulHom s₁) (intMulHom s₂) (intMulHom s₃) hidx₁.le hidx₂.le hidx₃.le
    (fun n ↦ by change s₁ * n + s₂ * n + s₃ * n = 0; rw [← add_mul, ← add_mul, hsum, zero_mul])
    (AddMonoidHom.ext fun n ↦ by change s₂ * (s₃ * n) = s₃ * (s₂ * n); ring) hA

/-- **Necessity of `s₁ + s₂ + s₃ = 0` (§1.1 Remark after `\label{th:br}`, `main.tex` L341)**:
whenever `s₁ + s₂ + s₃ ≠ 0`, the residue class `A = Mℤ + 1` with `M = |s₁| + |s₂| + |s₃| + 1` has
positive upper Banach density while `s₁ · A + s₂ · A + s₃ · A` does not contain `0` and hence
contains no Bohr set. -/
theorem not_containsBohrSet_of_sum_ne_zero_int {s₁ s₂ s₃ : ℤ} (hsum : s₁ + s₂ + s₃ ≠ 0) :
    ∃ A : Set ℤ, 0 < upperBanachDensity A ∧
      ¬ ContainsBohrSet
        ((fun n : ℤ ↦ s₁ * n) '' A + (fun n : ℤ ↦ s₂ * n) '' A + (fun n : ℤ ↦ s₃ * n) '' A) := by
  let M : ℕ := s₁.natAbs + s₂.natAbs + s₃.natAbs + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let A : Set ℤ := {n : ℤ | ∃ q : ℤ, n = (M : ℤ) * q + 1}
  refine ⟨A, ?_, fun hB ↦ ?_⟩
  · have hcov : (⋃ r : Fin M, ((r.1 : ℤ) +ᵥ A)) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun n ↦ Set.mem_iUnion.mpr ?_
      have hmod_lt : ((n - 1) % (M : ℤ)).toNat < M := by
        have hlt := Int.emod_lt_of_pos (n - 1) (Int.natCast_pos.mpr hM_pos)
        have hnn := Int.emod_nonneg (n - 1) (Int.natCast_ne_zero.mpr hM_pos.ne')
        omega
      refine ⟨⟨((n - 1) % (M : ℤ)).toNat, hmod_lt⟩, (M : ℤ) * ((n - 1) / (M : ℤ)) + 1,
        ⟨(n - 1) / (M : ℤ), rfl⟩, ?_⟩
      change (((n - 1) % (M : ℤ)).toNat : ℤ) + ((M : ℤ) * ((n - 1) / (M : ℤ)) + 1) = n
      have hnn := Int.emod_nonneg (n - 1) (Int.natCast_ne_zero.mpr hM_pos.ne')
      have hdiv := Int.emod_add_mul_ediv (n - 1) (M : ℤ)
      rw [Int.toNat_of_nonneg hnn]; linarith
    obtain ⟨r, hr⟩ := exists_upperBanachDensity_pos_of_iUnion_eq_univ hcov
    rwa [upperBanachDensity_vadd] at hr
  · rcases hB.zero_mem with
      ⟨_, ⟨_, ⟨a₁, ⟨q₁, rfl⟩, rfl⟩, _, ⟨a₂, ⟨q₂, rfl⟩, rfl⟩, rfl⟩, _, ⟨a₃, ⟨q₃, rfl⟩, rfl⟩, h0⟩
    have hdvd : (M : ℤ) ∣ (s₁ + s₂ + s₃) := ⟨-(s₁ * q₁ + s₂ * q₂ + s₃ * q₃), by linarith⟩
    have hndvd : M ∣ (s₁ + s₂ + s₃).natAbs := by simpa [Int.natCast_dvd] using hdvd
    have hle : M ≤ (s₁ + s₂ + s₃).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hsum) hndvd
    have htri : (s₁ + s₂ + s₃).natAbs ≤ s₁.natAbs + s₂.natAbs + s₃.natAbs :=
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
    omega

end MainDensityAndBergelsonRuzsa

end Papers.arxiv_2207_04150
end
