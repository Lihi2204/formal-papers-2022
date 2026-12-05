module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Regular
public import Papers.arxiv_2204_04632.ConvexInfimum
public import Papers.arxiv_2204_04632.CountableDiscontinuities
public import Papers.arxiv_2204_04632.NormalIntegrands

/-!
# Interchange Rule for Integral Functionals of Càdlàg Functions (Theorem 15)

This module formalizes Theorem 15 (`\label{thm:ifcadlag}`, Section 7, p. 12) of Ari-Pekka
Perkkiö and Erick Treviño-Aguilar, *Michael selections and Castaing representations with càdlàg
functions* (`arXiv:2204.04632v1`): under Assumption 2 (`AssumptionTwo`), for a nonnegative Radon
measure $\mu$ on $[0, T]$ and a convex normal integrand $h : [0, T] \times \mathbb{R}^d \to
\overline{\mathbb{R}}$,
$$
\inf_{y \in \mathcal{D}(S)} \int_{[0, T]} h(t, y(t)) \, \mu(dt) =
\int_{[0, T]} \inf_{y \in \mathbb{R}^d} h(t, y) \, \mu(dt)
$$
whenever the left-hand side is strictly less than $+\infty$.

## Main declarations

- `exists_countable_domFunctionalK_dense`: under `AssumptionTwo`, whenever
  $\mathrm{dom}\, K \cap \mathcal{D}(S)$ is nonempty, there exists a countable sequence
  $(w_m)_{m \in \mathbb{N}} \subset \mathrm{dom}\, K \cap \mathcal{D}(S)$ with
  $S_t = \overline{\{w_m(t) \mid m \in \mathbb{N}\}}$ for every $t \in [0, T]$.
- `isCadlag_ite_Ico_fun`, `ite_Ico_mem_domFunctionalK_inter`,
  `ite_eq_top_mem_domFunctionalK_inter`: $\mathrm{dom}\, K \cap \mathcal{D}(S)$ is closed
  under pasting along half-open intervals $[a, b)$ and at the right endpoint $\{T\}$.
- `interchange_inf_extendedIntegral` and `interchange_inf_extendedIntegral_of_radon`: Theorem 15.
-/

@[expose] public section

open Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_2204_04632

section CountableDenseDomK

/-- Under `AssumptionTwo`, whenever $\mathrm{dom}\, K \cap \mathcal{D}(S)$
is nonempty, there exists a countable sequence $(w_m)_{m \in \mathbb{N}} \subset
\mathrm{dom}\, K \cap \mathcal{D}(S)$ such that
$S_t = \overline{\{w_m(t) \mid m \in \mathbb{N}\}}$ for every $t \in [0, T]$. -/
theorem exists_countable_domFunctionalK_dense {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hass : AssumptionTwo μ h)
    (hne : (domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h)).Nonempty) :
    ∃ w : ℕ → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
      (∀ m : ℕ, w m ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h)) ∧
      (∀ t : Set.Icc (0 : ℝ) T, domainImageClosure h t = closure (Set.range (fun m ↦ w m t))) := by
  classical
  let M := ↥(domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h))
  obtain ⟨B, hB_cnt, _, hB_basis⟩ :=
    TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin d))
  have hU_cov : ∀ b : B,
      {t : Set.Icc (0 : ℝ) T | (domainImageClosure h t ∩ b.1).Nonempty} ⊆
        ⋃ w : M, w.1 ⁻¹' b.1 := by
    intro b t ⟨x, hxS, hxb⟩
    have hx_cl : x ∈ closure {v | ∃ y ∈ cadlagSelections (domainImageClosure h), y t = v} := by
      rw [← hass.rep_domainImageClosure t]
      exact hxS
    rcases Metric.isOpen_iff.mp (hB_basis.isOpen b.2) x hxb with ⟨ε, hε, hball⟩
    rcases Metric.mem_closure_iff.mp hx_cl (ε / 2) (by positivity) with
      ⟨_, ⟨y, hyD, rfl⟩, hyd⟩
    rcases hass.pointwise_dense y hyD {t} (ε / 2) (by positivity) with ⟨w, hwM, hwt⟩
    refine Set.mem_iUnion.mpr ⟨⟨w, hwM⟩, hball ?_⟩
    rw [Metric.mem_ball]
    calc dist (w t) x ≤ dist (w t) (y t) + dist (y t) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hwt t (Finset.mem_singleton_self t))
          (by simpa [dist_comm] using hyd)
      _ = ε := add_halves ε
  have hsub_ex : ∀ b : B, ∃ J : Set M, J.Countable ∧
      {t : Set.Icc (0 : ℝ) T | (domainImageClosure h t ∩ b.1).Nonempty} ⊆
        ⋃ w ∈ J, w.1 ⁻¹' b.1 := by
    intro b
    exact exists_countable_subcover_tauROpen
      {t : Set.Icc (0 : ℝ) T | (domainImageClosure h t ∩ b.1).Nonempty}
      (fun w : M ↦ w.1 ⁻¹' b.1)
      (fun w ↦ isTauROpen_preimage_of_isRightContinuous w.2.2.1.isRightContinuous
        (hB_basis.isOpen b.2))
      (hU_cov b)
  choose J hJ_cnt hJ_sub using hsub_ex
  have hB_countable : Countable B := hB_cnt.to_subtype
  rcases hne with ⟨w₀, hw₀_mem⟩
  let JAll : Set M := insert ⟨w₀, hw₀_mem⟩ (⋃ b : B, J b)
  have hJAll_cnt : JAll.Countable :=
    (Set.countable_iUnion hJ_cnt).insert ⟨w₀, hw₀_mem⟩
  have hJ_ne : JAll.Nonempty := ⟨⟨w₀, hw₀_mem⟩, Set.mem_insert _ _⟩
  obtain ⟨g, hg_surj⟩ := hJAll_cnt.exists_surjective hJ_ne
  refine ⟨fun m ↦ (g m).1.1, fun m ↦ (g m).1.2, fun t ↦ ?_⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro x hxS
    refine hB_basis.mem_closure_iff.mpr fun U hUB hxU ↦ ?_
    rcases Set.mem_iUnion₂.mp (hJ_sub ⟨U, hUB⟩ ⟨x, hxS, hxU⟩) with ⟨w, hwJ, hwt⟩
    have hwAll : w ∈ JAll :=
      Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨U, hUB⟩, hwJ⟩)
    rcases hg_surj ⟨w, hwAll⟩ with ⟨m, hm⟩
    have hgm : (g m).1 = w := congrArg Subtype.val hm
    refine ⟨(g m).1.1 t, ?_, ⟨m, rfl⟩⟩
    rwa [hgm]
  · have hclosedS : IsClosed (domainImageClosure h t) := isClosed_closure
    exact hclosedS.closure_subset_iff.mpr
      (Set.range_subset_iff.mpr fun m ↦ (g m).1.2.2.2 t)

end CountableDenseDomK

/-! ### Measurability of càdlàg paths and pasting stability of
$\mathrm{dom} K \cap \mathcal{D}(S)$ -/

section PastingStability

/-- Local Borel measurable space structure on $\mathbb{R}^d$. -/
local instance instMeasurableSpaceEuclideanSpaceInterchange (d : ℕ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  borel (EuclideanSpace ℝ (Fin d))

local instance instBorelSpaceEuclideanSpaceInterchange (d : ℕ) :
    BorelSpace (EuclideanSpace ℝ (Fin d)) :=
  ⟨rfl⟩

/-- Every càdlàg path $y : [0, T] \to \mathbb{R}^d$ is Borel measurable, since its
discontinuity set is countable. -/
lemma measurable_of_isCadlag {d : ℕ} {T : ℝ}
    {y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)} (hy : IsCadlag y) :
    Measurable y := by
  let Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)) := fun t ↦ {y t}
  have hisc : IsTauRIsc Γ := by
    intro U hU
    have heq : SetValuedMap.preimage Γ U = y ⁻¹' U := by
      ext t
      simp [Γ]
    rw [heq]
    exact isTauROpen_preimage_of_isRightContinuous hy.isRightContinuous hU
  let D : Set (Set.Icc (0 : ℝ) T) := {t : Set.Icc (0 : ℝ) T | t.1 = 0} ∪ discontinuitySet Γ
  have hD_cnt : D.Countable := by
    refine Set.Countable.union ?_ (countable_discontinuitySet hisc)
    exact (Set.countable_singleton (0 : ℝ)).preimage Subtype.val_injective
  refine measurable_of_isOpen fun U hU ↦ ?_
  have h_eq : y ⁻¹' U = interior (y ⁻¹' U) ∪ ((y ⁻¹' U) ∩ D) := by
    refine Set.Subset.antisymm (fun t ht ↦ ?_)
      (Set.union_subset interior_subset Set.inter_subset_left)
    by_cases htD : t ∈ D
    · exact Or.inr ⟨ht, htD⟩
    · left
      have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm fun h0 ↦ htD (Or.inl h0))
      have hnot_disc : t ∉ discontinuitySet Γ := fun hdisc ↦ htD (Or.inr hdisc)
      have hmemΓ : t ∈ SetValuedMap.preimage Γ U := ⟨y t, rfl, ht⟩
      have hnhds : SetValuedMap.preimage Γ U ∈ 𝓝 t :=
        preimage_mem_nhds_of_notMem_discontinuitySet hisc hU ht0 hnot_disc hmemΓ
      have heq' : SetValuedMap.preimage Γ U = y ⁻¹' U := by
        ext s
        simp [Γ]
      rw [heq'] at hnhds
      exact mem_interior_iff_mem_nhds.mpr hnhds
  rw [h_eq]
  exact isOpen_interior.measurableSet.union ((hD_cnt.mono Set.inter_subset_right).measurableSet)

/-- Pasting two càdlàg paths along a half-open interval $[a, b)$ produces a càdlàg path. -/
lemma isCadlag_ite_Ico_fun {T : ℝ} {E : Type*} [TopologicalSpace E] (a b : ℝ)
    {y₁ y₂ : Set.Icc (0 : ℝ) T → E} (hy₁ : IsCadlag y₁) (hy₂ : IsCadlag y₂) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then y₁ s else y₂ s) := by
  classical
  rw [isCadlag_iff_tendsto]
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases hta : t.1 < a
    · have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then y₁ s else y₂ s) =ᶠ[𝓝[>] t]
          y₂ := by
        rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨a - t.1, sub_pos.mpr hta, fun s hs _ ↦ ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq] at hs
        have hlt : s.1 < a := by linarith [abs_lt.mp hs]
        exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt_of_ge h.1)
      have hft : (if a ≤ t.1 ∧ t.1 < b then y₁ t else y₂ t) = y₂ t :=
        ite_eq_right_iff.mpr fun h ↦ absurd hta (not_lt_of_ge h.1)
      rw [ContinuousWithinAt, hft]
      exact (hy₂.isRightContinuous t).congr' heq.symm
    · push Not at hta
      by_cases htb : t.1 < b
      · have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then y₁ s else y₂ s) =ᶠ[𝓝[>] t]
            y₁ := by
          rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨b - t.1, sub_pos.mpr htb, fun s hs hgt ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq] at hs
          have hgt' : t.1 < s.1 := Subtype.coe_lt_coe.mp hgt
          have hlt : s.1 < b := by linarith [abs_lt.mp hs]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hta.trans hgt'.le, hlt⟩ h
        have hft : (if a ≤ t.1 ∧ t.1 < b then y₁ t else y₂ t) = y₁ t :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hta, htb⟩ h
        rw [ContinuousWithinAt, hft]
        exact (hy₁.isRightContinuous t).congr' heq.symm
      · push Not at htb
        have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then y₁ s else y₂ s) =ᶠ[𝓝[>] t]
            y₂ := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          refine Eventually.of_forall fun s hgt ↦ ?_
          have hgt' : t.1 < s.1 := Subtype.coe_lt_coe.mp hgt
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge (htb.trans hgt'.le))
        have hft : (if a ≤ t.1 ∧ t.1 < b then y₁ t else y₂ t) = y₂ t :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge htb)
        rw [ContinuousWithinAt, hft]
        exact (hy₂.isRightContinuous t).congr' heq.symm
  · by_cases hab : a < b
    · by_cases hta : t.1 ≤ a
      · rcases hy₂.tendsto_nhdsLT t with ⟨l₂, hl₂⟩
        refine ⟨l₂, hl₂.congr' ?_⟩
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        refine Eventually.of_forall fun s hlt ↦ ?_
        have hlt' : s.1 < t.1 := Subtype.coe_lt_coe.mp hlt
        exact (ite_eq_right_iff.mpr fun h ↦
          absurd (lt_of_lt_of_le hlt' hta) (not_lt_of_ge h.1)).symm
      · push Not at hta
        by_cases htb : t.1 ≤ b
        · rcases hy₁.tendsto_nhdsLT t with ⟨l₁, hl₁⟩
          refine ⟨l₁, hl₁.congr' ?_⟩
          rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨t.1 - a, sub_pos.mpr hta, fun s hs hlt ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq] at hs
          have hlt' : s.1 < t.1 := Subtype.coe_lt_coe.mp hlt
          have hge : a ≤ s.1 := by linarith [abs_lt.mp hs]
          exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hge, lt_of_lt_of_le hlt' htb⟩ h).symm
        · push Not at htb
          rcases hy₂.tendsto_nhdsLT t with ⟨l₂, hl₂⟩
          refine ⟨l₂, hl₂.congr' ?_⟩
          rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨t.1 - b, sub_pos.mpr htb, fun s hs _ ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq] at hs
          have hgt : b < s.1 := by linarith [abs_lt.mp hs]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge hgt.le)).symm
    · rcases hy₂.tendsto_nhdsLT t with ⟨l₂, hl₂⟩
      refine ⟨l₂, hl₂.congr' ?_⟩
      exact Eventually.of_forall fun s ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_le_of_lt h.1 h.2) hab).symm

/-- $\mathrm{dom} K \cap \mathcal{D}(S)$ is closed under pasting along any half-open
interval $[a, b)$. -/
theorem ite_Ico_mem_domFunctionalK_inter {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h)
    {y₁ y₂ : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hy₁ : y₁ ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h))
    (hy₂ : y₂ ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h))
    (a b : ℝ) :
    (fun t : Set.Icc (0 : ℝ) T ↦ if a ≤ t.1 ∧ t.1 < b then y₁ t else y₂ t) ∈
      domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h) := by
  classical
  refine ⟨?_, isCadlag_ite_Ico_fun a b hy₁.2.1 hy₂.2.1, fun t ↦ ?_⟩
  · have hpos₁ : ∫⁻ t, erealPosPart (h t (y₁ t)) ∂μ < ⊤ :=
      extendedIntegral_lt_top_iff.mp hy₁.1
    have hpos₂ : ∫⁻ t, erealPosPart (h t (y₂ t)) ∂μ < ⊤ :=
      extendedIntegral_lt_top_iff.mp hy₂.1
    rw [mem_domFunctionalK_iff, functionalK_apply, extendedIntegral_lt_top_iff]
    have hm₁ : Measurable (fun t ↦ erealPosPart (h t (y₁ t))) :=
      measurable_erealPosPart.comp (hh.measurable_comp (measurable_of_isCadlag hy₁.2.1))
    have hle : ∫⁻ t, erealPosPart (h t (if a ≤ t.1 ∧ t.1 < b then y₁ t else y₂ t)) ∂μ ≤
        (∫⁻ t, erealPosPart (h t (y₁ t)) ∂μ) + (∫⁻ t, erealPosPart (h t (y₂ t)) ∂μ) := by
      calc ∫⁻ t, erealPosPart (h t (if a ≤ t.1 ∧ t.1 < b then y₁ t else y₂ t)) ∂μ
          ≤ ∫⁻ t, (erealPosPart (h t (y₁ t)) + erealPosPart (h t (y₂ t))) ∂μ := by
              refine lintegral_mono fun t ↦ ?_
              by_cases ht : a ≤ t.1 ∧ t.1 < b
              · simp [ht]
              · simp [ht]
        _ = (∫⁻ t, erealPosPart (h t (y₁ t)) ∂μ) + (∫⁻ t, erealPosPart (h t (y₂ t)) ∂μ) :=
              lintegral_add_left hm₁ _
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hpos₁, hpos₂⟩)
  · by_cases ht : a ≤ t.1 ∧ t.1 < b
    · simp [ht, hy₁.2.2 t]
    · simp [ht, hy₂.2.2 t]

/-- Pasting at the right endpoint $t = T$ preserves $\mathrm{dom} K \cap \mathcal{D}(S)$. -/
theorem ite_eq_top_mem_domFunctionalK_inter {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h)
    {y₁ y₂ : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hy₁ : y₁ ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h))
    (hy₂ : y₂ ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h)) :
    (fun t : Set.Icc (0 : ℝ) T ↦ if t.1 = T then y₁ t else y₂ t) ∈
      domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h) := by
  have heq : (fun t : Set.Icc (0 : ℝ) T ↦ if t.1 = T then y₁ t else y₂ t) =
      fun t : Set.Icc (0 : ℝ) T ↦ if 0 ≤ t.1 ∧ t.1 < T then y₂ t else y₁ t := by
    ext t
    by_cases ht : t.1 = T
    · simp [ht]
    · have hlt : t.1 < T := lt_of_le_of_ne t.2.2 ht
      simp [ht, t.2.1, hlt]
  rw [heq]
  exact ite_Ico_mem_domFunctionalK_inter hh hy₂ hy₁ 0 T

/-- Pasting along a finite list of half-open intervals preserves
$\mathrm{dom} K \cap \mathcal{D}(S)$. -/
lemma ite_list_Ico_mem_domFunctionalK_inter {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h)
    {y₁ y₂ : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hy₁ : y₁ ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h))
    (hy₂ : y₂ ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h))
    (L : List (ℝ × ℝ)) :
    (fun t : Set.Icc (0 : ℝ) T ↦
      if ∃ p ∈ L, p.1 ≤ t.1 ∧ t.1 < p.2 then y₁ t else y₂ t) ∈
      domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h) := by
  classical
  induction L with
  | nil =>
    simpa using hy₂
  | cons hd tl ih =>
    have hstep := ite_Ico_mem_domFunctionalK_inter hh hy₁ ih hd.1 hd.2
    have heq : (fun t : Set.Icc (0 : ℝ) T ↦
        if ∃ p ∈ hd :: tl, p.1 ≤ t.1 ∧ t.1 < p.2 then y₁ t else y₂ t) =
        fun t : Set.Icc (0 : ℝ) T ↦
          if hd.1 ≤ t.1 ∧ t.1 < hd.2 then y₁ t else
            (if ∃ p ∈ tl, p.1 ≤ t.1 ∧ t.1 < p.2 then y₁ t else y₂ t) := by
      ext t
      by_cases h1 : hd.1 ≤ t.1 ∧ t.1 < hd.2
      · simp [h1]
      · simp [h1]
    rw [heq]
    exact hstep

/-- Every Borel subset $A \subseteq [0, T]$ of finite measure can be approximated within any
$\eta > 0$ in symmetric-difference measure by a finite union of half-open intervals $[a, b)$
together with an optional endpoint $\{T\}$. -/
private lemma exists_list_Ico_measure_symmDiff_lt {T : ℝ}
    (μ : Measure (Set.Icc (0 : ℝ) T)) [IsFiniteMeasure μ]
    {A : Set (Set.Icc (0 : ℝ) T)} (hA : MeasurableSet A) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (L : List (ℝ × ℝ)) (incT : Bool),
      μ (symmDiff A {t : Set.Icc (0 : ℝ) T |
        (∃ p ∈ L, p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (incT = true ∧ t.1 = T)}) < η := by
  classical
  rcases isEmpty_or_nonempty (Set.Icc (0 : ℝ) T) with hEmpty | hNonempty
  · refine ⟨[], false, ?_⟩
    have hA_eq : A = ∅ := Set.eq_empty_of_isEmpty A
    have hE_eq : {t : Set.Icc (0 : ℝ) T |
        (∃ p ∈ ([] : List (ℝ × ℝ)), p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (false = true ∧ t.1 = T)} = ∅ :=
      Set.eq_empty_of_isEmpty _
    rw [hA_eq, hE_eq, symmDiff_self]
    simpa using hη
  · obtain ⟨t₀⟩ := hNonempty
    let tT : Set.Icc (0 : ℝ) T := ⟨T, le_trans t₀.2.1 t₀.2.2, le_rfl⟩
    have hη2 : 0 < η / 2 := ENNReal.div_pos_iff.mpr ⟨ne_of_gt hη, by simp⟩
    rcases hA.exists_isOpen_sdiff_lt (measure_ne_top μ A) (ne_of_gt hη2) with
      ⟨U, hAU, hU_open, _, hUA_lt⟩
    let qPairs : ℕ → ℚ × ℚ := fun n ↦ (Encodable.decode₂ (ℚ × ℚ) n).getD (0, 0)
    let I_seq : ℕ → ℝ × ℝ := fun n ↦ ((qPairs n).1, (qPairs n).2)
    let J_seq : ℕ → Set (Set.Icc (0 : ℝ) T) := fun n ↦
      if {t : Set.Icc (0 : ℝ) T | (I_seq n).1 ≤ t.1 ∧ t.1 < (I_seq n).2} ⊆ U then
        {t : Set.Icc (0 : ℝ) T | (I_seq n).1 ≤ t.1 ∧ t.1 < (I_seq n).2}
      else ∅
    have hU_sub : U \ {t : Set.Icc (0 : ℝ) T | t.1 = T} ⊆ ⋃ n : ℕ, J_seq n := by
      intro t ⟨htU, htT⟩
      have ht_lt_T : t.1 < T := lt_of_le_of_ne t.2.2 htT
      rcases Metric.isOpen_iff.mp hU_open t htU with ⟨r, hr, hball⟩
      obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (sub_lt_self t.1 (half_pos hr))
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ :=
        exists_rat_btwn (lt_min (lt_add_of_pos_right t.1 (half_pos hr)) ht_lt_T)
      let n : ℕ := Encodable.encode (q₁, q₂)
      have hn : Encodable.decode₂ (ℚ × ℚ) n = some (q₁, q₂) := Encodable.encodek₂ (q₁, q₂)
      have hIn : I_seq n = ((q₁ : ℝ), (q₂ : ℝ)) := by
        simp [I_seq, qPairs, hn]
      have hsubU : {s : Set.Icc (0 : ℝ) T | (I_seq n).1 ≤ s.1 ∧ s.1 < (I_seq n).2} ⊆ U := by
        intro s hs
        rw [hIn] at hs
        apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2, lt_min_iff.mp hq₂_lt]⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      dsimp only [J_seq]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hsubU hnot), hIn]
      exact ⟨le_of_lt hq₁_gt, hq₂_gt⟩
    have hJ_meas : ∀ n, MeasurableSet (J_seq n) := by
      intro n
      dsimp only [J_seq]
      split_ifs
      · exact (measurableSet_Ici.preimage continuous_subtype_val.measurable).inter
          (measurableSet_Iio.preimage continuous_subtype_val.measurable)
      · exact MeasurableSet.empty
    let U₀ := U \ {t : Set.Icc (0 : ℝ) T | t.1 = T}
    let W := ⋃ n : ℕ, J_seq n
    have hlim_union : Tendsto (fun N : ℕ ↦ μ (⋃ n ∈ Finset.range N, J_seq n)) atTop
        (𝓝 (μ W)) := by
      have h_eq_iUnion :
          (⋃ N : ℕ, ⋃ n ∈ Finset.range N, J_seq n) = W := by
        ext x
        simp only [W, Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
      rw [← h_eq_iUnion]
      exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦
        Set.biUnion_mono (Finset.range_mono hmn) fun _ _ ↦ le_rfl
    have hU₀_le : μ U₀ ≤ μ W := measure_mono hU_sub
    have hW_sub_U : W ⊆ U := by
      refine Set.iUnion_subset fun n t ht ↦ ?_
      dsimp only [J_seq] at ht
      split_ifs at ht with hsub
      · exact hsub ht
      · exact False.elim ht
    have hfin_lt : μ W < ⊤ := measure_lt_top μ W
    by_cases hW : μ W = 0
    · have hU₀ : μ U₀ = 0 := le_antisymm (hW ▸ hU₀_le) zero_le
      let incT : Bool := decide (tT ∈ U)
      refine ⟨[], incT, ?_⟩
      let E : Set (Set.Icc (0 : ℝ) T) := {t : Set.Icc (0 : ℝ) T |
        (∃ p ∈ ([] : List (ℝ × ℝ)), p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (incT = true ∧ t.1 = T)}
      have hE_sub_U : E ⊆ U := by
        intro t ht
        rcases ht with ⟨_, hmem, _⟩ | ⟨hinc, htT⟩
        · cases hmem
        · have ht_eq : t = tT := Subtype.ext htT
          rw [ht_eq]
          exact of_decide_eq_true hinc
      have hsymm_sub : symmDiff A E ⊆ (U \ A) ∪ U₀ := by
        intro t ht
        rcases Set.mem_symmDiff.mp ht with ⟨htA, htE⟩ | ⟨htE, htA⟩
        · right
          refine ⟨hAU htA, fun htT ↦ htE (Or.inr ⟨?_, htT⟩)⟩
          have ht_eq : t = tT := Subtype.ext htT
          exact decide_eq_true (ht_eq ▸ hAU htA)
        · exact Or.inl ⟨hE_sub_U htE, htA⟩
      calc μ (symmDiff A E) ≤ μ ((U \ A) ∪ U₀) := measure_mono hsymm_sub
        _ ≤ μ (U \ A) + μ U₀ := measure_union_le _ _
        _ = μ (U \ A) := by rw [hU₀, add_zero]
        _ < η / 2 := hUA_lt
        _ ≤ η := ENNReal.half_le_self
    · have hsub_lt : μ W - η / 2 < μ W :=
        ENNReal.sub_lt_self (ne_of_lt hfin_lt) hW (ne_of_gt hη2)
      obtain ⟨N, hN⟩ := (hlim_union.eventually (lt_mem_nhds hsub_lt)).exists
      let U_N := ⋃ n ∈ Finset.range N, J_seq n
      have hUN_sub : U_N ⊆ W := by
        refine Set.iUnion₂_subset fun n _ ↦ ?_
        exact Set.subset_iUnion J_seq n
      have hUN_meas : MeasurableSet U_N :=
        MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun n _ ↦ hJ_meas n
      have hdiff_lt : μ (W \ U_N) < η / 2 := by
        have hadd : μ (W \ U_N) + μ U_N = μ W := by
          have h1 := measure_sdiff_add_inter (μ := μ) W hUN_meas
          rwa [Set.inter_eq_right.mpr hUN_sub] at h1
        by_contra hge
        push Not at hge
        have hη2_le_W : η / 2 ≤ μ W := hge.trans (measure_mono Set.sdiff_subset)
        have hη2_ne_top : η / 2 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hη2_le_W hfin_lt)
        have hlt1 : (μ W - η / 2) + η / 2 < μ U_N + η / 2 :=
          ENNReal.add_lt_add_right hη2_ne_top hN
        rw [tsub_add_cancel_of_le hη2_le_W, add_comm (μ U_N)] at hlt1
        have hsum_le : η / 2 + μ U_N ≤ μ W :=
          (add_le_add_left hge (μ U_N)).trans (le_of_eq hadd)
        exact not_lt_of_ge hsum_le hlt1
      let L : List (ℝ × ℝ) := (List.range N).filterMap fun n ↦
        if {t : Set.Icc (0 : ℝ) T | (I_seq n).1 ≤ t.1 ∧ t.1 < (I_seq n).2} ⊆ U then
          some (I_seq n)
        else none
      let incT : Bool := decide (tT ∈ U)
      refine ⟨L, incT, ?_⟩
      let E : Set (Set.Icc (0 : ℝ) T) := {t : Set.Icc (0 : ℝ) T |
        (∃ p ∈ L, p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (incT = true ∧ t.1 = T)}
      have hUN_sub_E : U_N ⊆ E := by
        intro t ht
        rcases Set.mem_iUnion₂.mp ht with ⟨n, hnN, htn⟩
        dsimp only [J_seq] at htn
        split_ifs at htn with hsub
        · left
          refine ⟨I_seq n, List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (Finset.mem_range.mp hnN),
            ?_⟩, htn⟩
          simp [hsub]
        · exact False.elim htn
      have hE_sub_U : E ⊆ U := by
        intro t ht
        rcases ht with ⟨p, hpL, htp⟩ | ⟨hinc, htT⟩
        · rcases List.mem_filterMap.mp hpL with ⟨n, _, hn⟩
          split_ifs at hn with hsub
          · injection hn with hp_eq
            rw [← hp_eq] at htp
            exact hsub htp
        · have ht_eq : t = tT := Subtype.ext htT
          rw [ht_eq]
          exact of_decide_eq_true hinc
      have hsymm_sub : symmDiff A E ⊆ (U \ A) ∪ (W \ U_N) := by
        intro t ht
        rcases Set.mem_symmDiff.mp ht with ⟨htA, htE⟩ | ⟨htE, htA⟩
        · right
          refine ⟨hU_sub ⟨hAU htA, fun htT ↦ htE (Or.inr ⟨?_, htT⟩)⟩,
            fun htUN ↦ htE (hUN_sub_E htUN)⟩
          have ht_eq : t = tT := Subtype.ext htT
          exact decide_eq_true (ht_eq ▸ hAU htA)
        · exact Or.inl ⟨hE_sub_U htE, htA⟩
      calc μ (symmDiff A E) ≤ μ ((U \ A) ∪ (W \ U_N)) := measure_mono hsymm_sub
        _ ≤ μ (U \ A) + μ (W \ U_N) := measure_union_le _ _
        _ < η / 2 + η / 2 := ENNReal.add_lt_add hUA_lt hdiff_lt
        _ = η := ENNReal.add_halves _

end PastingStability

/-! ### Theorem 16: Interchange rule for integral functionals -/

section MainTheorem16

/-- Local Borel measurable space structure on $\mathbb{R}^d$. -/
local instance instMeasurableSpaceEuclideanSpaceThm16 (d : ℕ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  borel (EuclideanSpace ℝ (Fin d))

local instance instBorelSpaceEuclideanSpaceThm16 (d : ℕ) :
    BorelSpace (EuclideanSpace ℝ (Fin d)) :=
  ⟨rfl⟩

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ≥0∞} {a : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_finset_sum_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ t, ∑ i ∈ s, f i t ∂μ = ∑ i ∈ s, ∫⁻ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [lintegral_add_left (hf b (Finset.mem_insert_self b s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma extendedIntegral_lt_coe_of_iInf_lt_coe {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)}
    {g : ℕ → Set.Icc (0 : ℝ) T → EReal}
    (hg_meas : ∀ N, Measurable (g N))
    (hg_anti : ∀ N t, g (N + 1) t ≤ g N t)
    (hg0_pos : ∫⁻ t, erealPosPart (g 0 t) ∂μ < ⊤)
    {R : ℝ}
    (hinf_lt : extendedIntegral μ (fun t ↦ ⨅ N : ℕ, g N t) < (R : EReal)) :
    ∃ N : ℕ, extendedIntegral μ (g N) < (R : EReal) := by
  have hg_anti' : Antitone g := antitone_nat_of_succ_le fun N t ↦ hg_anti N t
  have hpos_anti : ∀ t, Antitone (fun N ↦ erealPosPart (g N t)) :=
    fun t _ _ hmn ↦ erealPosPart_mono (hg_anti' hmn t)
  have hpos_tendsto : ∀ t, Tendsto (fun N ↦ erealPosPart (g N t)) atTop
      (𝓝 (erealPosPart (⨅ N : ℕ, g N t))) := by
    intro t
    refine tendsto_atTop_isGLB (hpos_anti t) ?_
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rintro _ ⟨N, rfl⟩
      exact erealPosPart_mono (iInf_le (fun k ↦ g k t) N)
    · rcases eq_top_or_lt_top (⨅ N : ℕ, g N t) with htop | hlt
      · rw [htop, erealPosPart_top]
        exact le_top
      · rcases eq_bot_or_bot_lt (⨅ N : ℕ, g N t) with hbot | hgt
        · rw [hbot, erealPosPart_bot]
          by_contra hnot
          have hc_pos : 0 < c := not_le.mp hnot
          have h_ex : ∃ N, g N t < (0 : EReal) := by
            by_contra hall
            push Not at hall
            have hle := le_iInf fun N ↦ hall N
            rw [hbot] at hle
            exact not_lt_of_ge hle (EReal.bot_lt_coe 0)
          rcases h_ex with ⟨N, hN_lt⟩
          have hN_zero : erealPosPart (g N t) = 0 := by
            have hle0 : erealPosPart (g N t) ≤ erealPosPart ((0 : ℝ) : EReal) :=
              erealPosPart_mono (le_of_lt hN_lt)
            rw [erealPosPart_coe, max_self, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle0
            exact hle0
          have hle0 : c ≤ 0 := hN_zero ▸ hc ⟨N, rfl⟩
          exact not_lt_of_ge hle0 hc_pos
        · by_contra hnot
          have h_inf_lt : erealPosPart (⨅ N : ℕ, g N t) < c := not_le.mp hnot
          set r0 : ℝ := ((⨅ N : ℕ, g N t)).toReal
          have hcoe0 : (r0 : EReal) = ⨅ N : ℕ, g N t :=
            EReal.coe_toReal (ne_of_lt hlt) (ne_of_gt hgt)
          rw [← hcoe0, erealPosPart_coe] at h_inf_lt
          rcases ENNReal.lt_iff_exists_real_btwn.mp h_inf_lt with ⟨q, _, hq_gt, hqc⟩
          have hq_pos : 0 < q := ENNReal.ofReal_pos.mp (pos_of_gt hq_gt)
          have hr0_lt_q : r0 < q := by
            have hmax_lt : max 0 r0 < q := (ENNReal.ofReal_lt_ofReal_iff hq_pos).mp hq_gt
            exact lt_of_le_of_lt (le_max_right 0 r0) hmax_lt
          have h_ex : ∃ N, g N t < (((r0 + q) / 2 : ℝ) : EReal) := by
            by_contra hall
            push Not at hall
            have hle := le_iInf fun N ↦ hall N
            rw [← hcoe0, EReal.coe_le_coe_iff] at hle
            linarith
          rcases h_ex with ⟨N, hN_lt⟩
          have hN_pos : erealPosPart (g N t) ≤ ENNReal.ofReal (max 0 ((r0 + q) / 2)) := by
            calc erealPosPart (g N t) ≤ erealPosPart (((r0 + q) / 2 : ℝ) : EReal) :=
                  erealPosPart_mono (le_of_lt hN_lt)
              _ = ENNReal.ofReal (max 0 ((r0 + q) / 2)) := erealPosPart_coe _
          have h1 : ENNReal.ofReal (max 0 ((r0 + q) / 2)) < ENNReal.ofReal q := by
            rw [ENNReal.ofReal_lt_ofReal_iff hq_pos, max_lt_iff]
            exact ⟨hq_pos, by linarith⟩
          exact not_lt_of_ge (hc ⟨N, rfl⟩) (lt_of_le_of_lt hN_pos (lt_trans h1 hqc))
  have hlim_pos : Tendsto (fun N ↦ ∫⁻ t, erealPosPart (g N t) ∂μ) atTop
      (𝓝 (∫⁻ t, erealPosPart (⨅ N : ℕ, g N t) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_antitone
      (fun N ↦ (measurable_erealPosPart.comp (hg_meas N)).aemeasurable)
      (ae_of_all μ fun t ↦ hpos_anti t) (ne_of_lt hg0_pos) (ae_of_all μ hpos_tendsto)
  have hneg_mono : ∀ t, Monotone (fun N ↦ erealNegPart (g N t)) :=
    fun t _ _ hmn ↦ erealNegPart_anti (hg_anti' hmn t)
  have hneg_tendsto : ∀ t, Tendsto (fun N ↦ erealNegPart (g N t)) atTop
      (𝓝 (erealNegPart (⨅ N : ℕ, g N t))) := by
    intro t
    refine tendsto_atTop_isLUB (hneg_mono t) ?_
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rintro _ ⟨N, rfl⟩
      exact erealNegPart_anti (iInf_le (fun k ↦ g k t) N)
    · rcases eq_bot_or_bot_lt (⨅ N : ℕ, g N t) with hbot | hgt
      · rw [hbot, erealNegPart_bot]
        by_contra hnot
        have hc_lt : c < ⊤ := lt_of_not_ge hnot
        rcases ENNReal.lt_iff_exists_real_btwn.mp hc_lt with ⟨q, _, hcq, _⟩
        have hq_pos : 0 < q := ENNReal.ofReal_pos.mp (pos_of_gt hcq)
        have h_ex : ∃ N, g N t < ((-(q + 1) : ℝ) : EReal) := by
          by_contra hall
          push Not at hall
          have hle := le_iInf fun N ↦ hall N
          rw [hbot] at hle
          exact not_lt_of_ge hle (EReal.bot_lt_coe _)
        rcases h_ex with ⟨N, hN_lt⟩
        have hN_neg : ENNReal.ofReal (q + 1) ≤ erealNegPart (g N t) := by
          have hcalc : erealNegPart ((-(q + 1) : ℝ) : EReal) = ENNReal.ofReal (q + 1) := by
            rw [erealNegPart_coe, neg_neg, max_eq_right (by linarith)]
          rw [← hcalc]
          exact erealNegPart_anti (le_of_lt hN_lt)
        have hq_lt : ENNReal.ofReal q < ENNReal.ofReal (q + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        exact not_lt_of_ge (hc ⟨N, rfl⟩) (lt_trans hcq (lt_of_lt_of_le hq_lt hN_neg))
      · rcases eq_top_or_lt_top (⨅ N : ℕ, g N t) with htop | hlt
        · rw [htop, erealNegPart_top]
          exact zero_le
        · by_contra hnot
          have hc_lt : c < erealNegPart (⨅ N : ℕ, g N t) := lt_of_not_ge hnot
          set r0 : ℝ := ((⨅ N : ℕ, g N t)).toReal
          have hcoe0 : (r0 : EReal) = ⨅ N : ℕ, g N t :=
            EReal.coe_toReal (ne_of_lt hlt) (ne_of_gt hgt)
          rw [← hcoe0, erealNegPart_coe] at hc_lt
          rcases ENNReal.lt_iff_exists_real_btwn.mp hc_lt with ⟨q, _, hcq, hq_lt⟩
          have hq_pos : 0 < q := ENNReal.ofReal_pos.mp (pos_of_gt hcq)
          have hmax_pos : 0 < max 0 (-r0) :=
            ENNReal.ofReal_pos.mp (pos_of_gt hq_lt)
          have hq_lt_neg : q < max 0 (-r0) := (ENNReal.ofReal_lt_ofReal_iff hmax_pos).mp hq_lt
          have hr0_neg : 0 < -r0 := by
            rcases le_max_iff.mp (le_of_lt hq_lt_neg) with h1 | h2
            · linarith
            · linarith
          rw [max_eq_right (le_of_lt hr0_neg)] at hq_lt_neg
          have h_ex : ∃ N, g N t < ((r0 + (-r0 - q) / 2 : ℝ) : EReal) := by
            by_contra hall
            push Not at hall
            have hle := le_iInf fun N ↦ hall N
            rw [← hcoe0, EReal.coe_le_coe_iff] at hle
            linarith
          rcases h_ex with ⟨N, hN_lt⟩
          have hN_neg : ENNReal.ofReal (-(r0 + (-r0 - q) / 2)) ≤ erealNegPart (g N t) := by
            have hcalc : erealNegPart ((r0 + (-r0 - q) / 2 : ℝ) : EReal) =
                ENNReal.ofReal (-(r0 + (-r0 - q) / 2)) := by
              rw [erealNegPart_coe, max_eq_right (by linarith)]
            rw [← hcalc]
            exact erealNegPart_anti (le_of_lt hN_lt)
          have hq_lt2 : ENNReal.ofReal q < ENNReal.ofReal (-(r0 + (-r0 - q) / 2)) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
          exact not_lt_of_ge (hc ⟨N, rfl⟩) (lt_trans hcq (lt_of_lt_of_le hq_lt2 hN_neg))
  have hlim_neg : Tendsto (fun N ↦ ∫⁻ t, erealNegPart (g N t) ∂μ) atTop
      (𝓝 (∫⁻ t, erealNegPart (⨅ N : ℕ, g N t) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ (measurable_erealNegPart.comp (hg_meas N)).aemeasurable)
      (ae_of_all μ fun t ↦ hneg_mono t) (ae_of_all μ hneg_tendsto)
  set P_inf := ∫⁻ t, erealPosPart (⨅ N : ℕ, g N t) ∂μ
  set Q_inf := ∫⁻ t, erealNegPart (⨅ N : ℕ, g N t) ∂μ
  have hP_ne_top : P_inf ≠ ⊤ := by
    intro htop
    have : extendedIntegral μ (fun t ↦ ⨅ N : ℕ, g N t) = ⊤ :=
      extendedIntegral_eq_top_of_lintegral_pos_eq_top htop
    rw [this] at hinf_lt
    exact absurd hinf_lt (not_lt_of_ge le_top)
  have hP_coe : ((P_inf.toReal : ℝ) : EReal) = P_inf.toEReal :=
    EReal.coe_ennreal_toReal hP_ne_top
  rw [extendedIntegral_of_lintegral_pos_ne_top hP_ne_top] at hinf_lt
  by_cases hQ_top : Q_inf = ⊤
  · set B : ℝ := max 0 (P_inf.toReal - R + 2)
    have hB_lt : (ENNReal.ofReal B : ℝ≥0∞) < Q_inf := by
      rw [hQ_top]
      exact ENNReal.ofReal_lt_top
    have hP_lt : P_inf < ENNReal.ofReal (P_inf.toReal + 1) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hP_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    obtain ⟨N, hNP, hNQ⟩ :=
      ((hlim_pos.eventually (gt_mem_nhds hP_lt)).and
        (hlim_neg.eventually (lt_mem_nhds hB_lt))).exists
    refine ⟨N, ?_⟩
    have hPN_ne : ∫⁻ t, erealPosPart (g N t) ∂μ ≠ ⊤ :=
      ne_of_lt (lt_trans hNP ENNReal.ofReal_lt_top)
    rw [extendedIntegral_of_lintegral_pos_ne_top hPN_ne]
    by_cases hQN_top : ∫⁻ t, erealNegPart (g N t) ∂μ = ⊤
    · simp [hQN_top]
    · rw [← EReal.coe_ennreal_toReal hPN_ne, ← EReal.coe_ennreal_toReal hQN_top,
        ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      have hPN_le : (∫⁻ t, erealPosPart (g N t) ∂μ).toReal ≤ P_inf.toReal + 1 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_lt hNP)
      have hQN_ge : B ≤ (∫⁻ t, erealNegPart (g N t) ∂μ).toReal := by
        have h1 := ENNReal.toReal_mono hQN_top (le_of_lt hNQ)
        rwa [ENNReal.toReal_ofReal (le_max_left _ _)] at h1
      have hB_ge : P_inf.toReal - R + 2 ≤ B := le_max_right _ _
      linarith
  · rw [← hP_coe, ← EReal.coe_ennreal_toReal hQ_top, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff] at hinf_lt
    set δ : ℝ := (R - (P_inf.toReal - Q_inf.toReal)) / 3
    have hδ : 0 < δ := by
      dsimp only [δ]
      linarith
    have hP_lt : P_inf < ENNReal.ofReal (P_inf.toReal + δ) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hP_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    by_cases hQ_zero : Q_inf = 0
    · obtain ⟨N, hNP⟩ := (hlim_pos.eventually (gt_mem_nhds hP_lt)).exists
      refine ⟨N, ?_⟩
      have hPN_ne : ∫⁻ t, erealPosPart (g N t) ∂μ ≠ ⊤ :=
        ne_of_lt (lt_trans hNP ENNReal.ofReal_lt_top)
      rw [extendedIntegral_of_lintegral_pos_ne_top hPN_ne]
      by_cases hQN_top : ∫⁻ t, erealNegPart (g N t) ∂μ = ⊤
      · simp [hQN_top]
      · rw [← EReal.coe_ennreal_toReal hPN_ne, ← EReal.coe_ennreal_toReal hQN_top,
          ← EReal.coe_sub, EReal.coe_lt_coe_iff]
        have hPN_le : (∫⁻ t, erealPosPart (g N t) ∂μ).toReal ≤ P_inf.toReal + δ :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_lt hNP)
        have hQ0 : Q_inf.toReal = 0 := by simp [hQ_zero]
        have hQN_nonneg : 0 ≤ (∫⁻ t, erealNegPart (g N t) ∂μ).toReal := ENNReal.toReal_nonneg
        dsimp only [δ] at hPN_le hinf_lt
        linarith
    · have hQ_pos : 0 < Q_inf.toReal := ENNReal.toReal_pos hQ_zero hQ_top
      have hQ_gt : ENNReal.ofReal (max 0 (Q_inf.toReal - δ)) < Q_inf := by
        nth_rw 2 [← ENNReal.ofReal_toReal hQ_top]
        rw [ENNReal.ofReal_lt_ofReal_iff hQ_pos, max_lt_iff]
        exact ⟨hQ_pos, by linarith⟩
      obtain ⟨N, hNP, hNQ⟩ :=
        ((hlim_pos.eventually (gt_mem_nhds hP_lt)).and
          (hlim_neg.eventually (lt_mem_nhds hQ_gt))).exists
      refine ⟨N, ?_⟩
      have hPN_ne : ∫⁻ t, erealPosPart (g N t) ∂μ ≠ ⊤ :=
        ne_of_lt (lt_trans hNP ENNReal.ofReal_lt_top)
      rw [extendedIntegral_of_lintegral_pos_ne_top hPN_ne]
      by_cases hQN_top : ∫⁻ t, erealNegPart (g N t) ∂μ = ⊤
      · simp [hQN_top]
      · rw [← EReal.coe_ennreal_toReal hPN_ne, ← EReal.coe_ennreal_toReal hQN_top,
          ← EReal.coe_sub, EReal.coe_lt_coe_iff]
        have hPN_le : (∫⁻ t, erealPosPart (g N t) ∂μ).toReal ≤ P_inf.toReal + δ :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_lt hNP)
        have hQN_ge : Q_inf.toReal - δ ≤ (∫⁻ t, erealNegPart (g N t) ∂μ).toReal := by
          have h1 := ENNReal.toReal_mono hQN_top (le_of_lt hNQ)
          rw [ENNReal.toReal_ofReal (le_max_left _ _)] at h1
          exact (le_max_right 0 _).trans h1
        dsimp only [δ] at hPN_le hQN_ge hinf_lt
        linarith

private lemma exists_domFunctionalK_inter_lt_of_finite_iInf {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)} [IsFiniteMeasure μ]
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h)
    {w : ℕ → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hw_mem : ∀ m : ℕ, w m ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h))
    {N : ℕ} {R : ℝ}
    (hgN_lt : extendedIntegral μ (fun t ↦ ⨅ m ∈ Finset.range (N + 1), h t (w m t)) < (R : EReal)) :
    ∃ y ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h),
      functionalK μ h y ≤ (R : EReal) := by
  classical
  let gN : Set.Icc (0 : ℝ) T → EReal := fun t ↦ ⨅ m ∈ Finset.range (N + 1), h t (w m t)
  have hwm_meas : ∀ m : ℕ, Measurable (fun t ↦ h t (w m t)) :=
    fun m ↦ hh.measurable_comp (measurable_of_isCadlag (hw_mem m).2.1)
  have hgN_meas : Measurable gN :=
    Measurable.biInf (Finset.range (N + 1) : Set ℕ) (Finset.countable_toSet _)
      fun m _ ↦ hwm_meas m
  have hgN_pos_lt : ∫⁻ t, erealPosPart (gN t) ∂μ < ⊤ := by
    have h0 : ∫⁻ t, erealPosPart (h t (w 0 t)) ∂μ < ⊤ :=
      extendedIntegral_lt_top_iff.mp (hw_mem 0).1
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ erealPosPart_mono ?_) h0
    exact biInf_le (fun m ↦ h t (w m t)) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  have hgN_pos_ne : ∫⁻ t, erealPosPart (gN t) ∂μ ≠ ⊤ := ne_of_lt hgN_pos_lt
  set P_N := ∫⁻ t, erealPosPart (gN t) ∂μ
  set Q_N := ∫⁻ t, erealNegPart (gN t) ∂μ
  rw [extendedIntegral_of_lintegral_pos_ne_top hgN_pos_ne] at hgN_lt
  have hP_coe : ((P_N.toReal : ℝ) : EReal) = P_N.toEReal := EReal.coe_ennreal_toReal hgN_pos_ne
  obtain ⟨B_target, ε₀, hε₀, hB_le_Q, hR_gap⟩ :
      ∃ (B_target ε₀ : ℝ), 0 < ε₀ ∧ ENNReal.ofReal (max 0 B_target) ≤ Q_N ∧
        P_N.toReal - B_target + 2 * ε₀ < R := by
    by_cases hQ_top : Q_N = ⊤
    · refine ⟨max 0 (P_N.toReal - R + 3), 1, zero_lt_one, ?_, ?_⟩
      · rw [hQ_top]
        exact le_top
      · have : P_N.toReal - R + 3 ≤ max 0 (P_N.toReal - R + 3) := le_max_right _ _
        linarith
    · rw [← hP_coe, ← EReal.coe_ennreal_toReal hQ_top, ← EReal.coe_sub,
        EReal.coe_lt_coe_iff] at hgN_lt
      refine ⟨Q_N.toReal, (R - (P_N.toReal - Q_N.toReal)) / 3, by linarith, ?_, by linarith⟩
      rw [max_eq_right ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hQ_top]
  let E : ℕ → Set (Set.Icc (0 : ℝ) T) := fun m ↦
    {t : Set.Icc (0 : ℝ) T | h t (w m t) = gN t ∧ ∀ j < m, h t (w j t) ≠ gN t}
  have hE_meas : ∀ m, MeasurableSet (E m) := by
    intro m
    have h_eq : E m = {t : Set.Icc (0 : ℝ) T | h t (w m t) = gN t} ∩
        ⋂ j ∈ Finset.range m, {t : Set.Icc (0 : ℝ) T | h t (w j t) ≠ gN t} := by
      ext t
      simp [E]
    rw [h_eq]
    refine (measurableSet_eq_fun (hwm_meas m) hgN_meas).inter ?_
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range m)) fun j _ ↦
      (measurableSet_eq_fun (hwm_meas j) hgN_meas).compl
  have hE_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (E m₁) (E m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact ht₂.2 m₁ hlt ht₁.1
    · exact hne rfl
    · exact ht₁.2 m₂ hgt ht₂.1
  have hE_cover : ∀ t, ∃ m ∈ Finset.range (N + 1), t ∈ E m := by
    intro t
    have h_ex : ∃ m ∈ Finset.range (N + 1), h t (w m t) = gN t := by
      have hfin : (Finset.range (N + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      obtain ⟨m₀, hm₀, hmin⟩ :=
        Finset.exists_min_image (Finset.range (N + 1)) (fun m ↦ h t (w m t)) hfin
      refine ⟨m₀, hm₀, le_antisymm ?_ (biInf_le (fun m ↦ h t (w m t)) hm₀)⟩
      exact le_iInf₂ fun m hm ↦ hmin m hm
    let m := Nat.find h_ex
    have hm_spec := Nat.find_spec h_ex
    refine ⟨m, hm_spec.1, hm_spec.2, fun j hj hjeq ↦ ?_⟩
    have hj_mem : j ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (lt_trans hj (Finset.mem_range.mp hm_spec.1))
    exact Nat.find_min h_ex hj ⟨hj_mem, hjeq⟩
  have hB_trunc : ∃ M : ℕ,
      ENNReal.ofReal (max 0 B_target) ≤
        ∑ m ∈ Finset.range (N + 1),
          ∫⁻ t in E m, min (erealNegPart (h t (w m t))) (M : ℝ≥0∞) ∂μ +
        ENNReal.ofReal (ε₀ / 2) := by
    have hQ_decomp :
        Q_N = ∑ m ∈ Finset.range (N + 1), ∫⁻ t in E m, erealNegPart (h t (w m t)) ∂μ := by
      have h_union : (⋃ m ∈ Finset.range (N + 1), E m) = Set.univ := by
        ext t
        simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
        exact hE_cover t
      have h_eq1 : Q_N = ∫⁻ t in (⋃ m ∈ Finset.range (N + 1), E m), erealNegPart (gN t) ∂μ := by
        rw [h_union, Measure.restrict_univ]
      rw [h_eq1, lintegral_biUnion_finset (fun i _ j _ hij ↦ hE_disj i j hij)
        (fun m _ ↦ hE_meas m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine setLIntegral_congr_fun (hE_meas m) ?_
      intro t ht
      dsimp only
      rw [ht.1]
    have h_lim_sum : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range (N + 1),
        ∫⁻ t in E m, min (erealNegPart (h t (w m t))) (M : ℝ≥0∞) ∂μ) atTop
        (𝓝 Q_N) := by
      rw [hQ_decomp]
      refine tendsto_finset_sum_ennreal _ fun m _ ↦ ?_
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun M ↦ ((measurable_erealNegPart.comp (hwm_meas m)).min measurable_const).aemeasurable)
        (ae_of_all (μ.restrict (E m)) fun t _ _ hkl ↦
          min_le_min_left (erealNegPart (h t (w m t))) (Nat.cast_le.mpr hkl))
        (ae_of_all (μ.restrict (E m)) fun t ↦ ?_)
      refine tendsto_atTop_isLUB
        (fun _ _ hkl ↦ min_le_min_left (erealNegPart (h t (w m t))) (Nat.cast_le.mpr hkl)) ?_
      refine ⟨?_, fun c hc ↦ ?_⟩
      · rintro _ ⟨M, rfl⟩
        exact min_le_left _ _
      · by_cases htop : erealNegPart (h t (w m t)) = ⊤
        · rw [htop] at hc ⊢
          refine le_of_forall_lt fun x hx ↦ ?_
          rcases ENNReal.lt_iff_exists_real_btwn.mp hx with ⟨r, _, hxr, _⟩
          obtain ⟨M, hrM⟩ := exists_nat_gt r
          have hleM : ENNReal.ofReal r ≤ (M : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast M]
            exact ENNReal.ofReal_le_ofReal (le_of_lt hrM)
          exact lt_of_lt_of_le hxr (hleM.trans (by simpa using hc ⟨M, rfl⟩))
        · rcases ENNReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr htop) with
            ⟨r, _, h_lt_r, _⟩
          obtain ⟨M, hrM⟩ := exists_nat_gt r
          have hleM : erealNegPart (h t (w m t)) ≤ (M : ℝ≥0∞) := by
            refine le_of_lt (lt_of_lt_of_le h_lt_r ?_)
            rw [← ENNReal.ofReal_natCast M]
            exact ENNReal.ofReal_le_ofReal (le_of_lt hrM)
          have hM_eq : min (erealNegPart (h t (w m t))) (M : ℝ≥0∞) = erealNegPart (h t (w m t)) :=
            min_eq_left hleM
          rw [← hM_eq]
          exact hc ⟨M, rfl⟩
    by_cases hB_nonpos : B_target ≤ 0
    · refine ⟨1, ?_⟩
      rw [max_eq_left hB_nonpos, ENNReal.ofReal_zero]
      exact zero_le
    · push Not at hB_nonpos
      have h_diff_lt : ENNReal.ofReal (max 0 (B_target - ε₀ / 2)) < Q_N := by
        refine lt_of_lt_of_le ?_ hB_le_Q
        rw [max_eq_right (le_of_lt hB_nonpos), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        exact max_lt hB_nonpos (by linarith)
      obtain ⟨M, hM⟩ := (h_lim_sum.eventually (lt_mem_nhds h_diff_lt)).exists
      refine ⟨M, ?_⟩
      have hB_split : ENNReal.ofReal (max 0 B_target) ≤
          ENNReal.ofReal (max 0 (B_target - ε₀ / 2)) + ENNReal.ofReal (ε₀ / 2) := by
        rw [← ENNReal.ofReal_add (le_max_left _ _) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [max_eq_right (le_of_lt hB_nonpos)]
        linarith [le_max_left (0 : ℝ) (B_target - ε₀ / 2),
          le_max_right (0 : ℝ) (B_target - ε₀ / 2)]
      exact hB_split.trans (add_le_add_left (le_of_lt hM) _)
  rcases hB_trunc with ⟨M, hM_bound⟩
  let M1 : ℕ := max 1 M
  have hM1_pos : (0 : ℝ) < (M1 : ℝ) := by positivity
  have hM1_bound : ENNReal.ofReal (max 0 B_target) ≤
      ∑ m ∈ Finset.range (N + 1),
        ∫⁻ t in E m, min (erealNegPart (h t (w m t))) (M1 : ℝ≥0∞) ∂μ +
      ENNReal.ofReal (ε₀ / 2) := by
    refine hM_bound.trans (add_le_add_left (Finset.sum_le_sum fun m _ ↦ ?_) _)
    exact setLIntegral_mono' (hE_meas m) fun t _ ↦
      min_le_min_left _ (Nat.cast_le.mpr (le_max_right 1 M))
  let η_pos_step : ℝ := ε₀ / (2 * ((N : ℝ) + 1))
  let η_neg_step : ℝ := ε₀ / (2 * ((N : ℝ) + 1) * (M1 : ℝ))
  have hη_pos_step : 0 < η_pos_step := by positivity
  have hη_neg_step : 0 < η_neg_step := by positivity
  have hδ_ex : ∀ m : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ ENNReal.ofReal η_neg_step ∧
      ∀ S : Set (Set.Icc (0 : ℝ) T), μ S < δ →
        ∫⁻ t in S, erealPosPart (h t (w m t)) ∂μ < ENNReal.ofReal η_pos_step := by
    intro m
    have hfin_m : ∫⁻ t, erealPosPart (h t (w m t)) ∂μ ≠ ⊤ :=
      ne_of_lt (extendedIntegral_lt_top_iff.mp (hw_mem m).1)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      exists_pos_setLIntegral_lt_of_measure_lt hfin_m
        (ne_of_gt (ENNReal.ofReal_pos.mpr hη_pos_step))
    refine ⟨min δ₁ (ENNReal.ofReal η_neg_step),
      lt_min hδ₁_pos (ENNReal.ofReal_pos.mpr hη_neg_step), min_le_right _ _, fun S hS ↦ ?_⟩
    exact hδ₁ S (lt_of_lt_of_le hS (min_le_left _ _))
  choose δ hδ_pos hδ_le_neg hδ_pos_int using hδ_ex
  let δ_all : ℝ≥0∞ :=
    Finset.inf' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ δ
  have hδ_all_pos : 0 < δ_all :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
  have hδ_step_pos : 0 < δ_all / ((N + 2 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_pos_iff.mpr ⟨ne_of_gt hδ_all_pos, ENNReal.natCast_ne_top _⟩
  have happrox_ex : ∀ m : ℕ, ∃ (L : List (ℝ × ℝ)) (incT : Bool),
      μ (symmDiff (E m) {t : Set.Icc (0 : ℝ) T |
        (∃ p ∈ L, p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (incT = true ∧ t.1 = T)}) <
        δ_all / ((N + 2 : ℕ) : ℝ≥0∞) :=
    fun m ↦ exists_list_Ico_measure_symmDiff_lt μ (hE_meas m) hδ_step_pos
  choose L_seq incT_seq hsymm_lt using happrox_ex
  let F : ℕ → Set (Set.Icc (0 : ℝ) T) := fun m ↦
    {t : Set.Icc (0 : ℝ) T |
      (∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (incT_seq m = true ∧ t.1 = T)}
  let stepPaste : ℕ → (Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)) →
      (Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)) := fun m cur t ↦
    if t ∈ F m then w m t else cur t
  have hstep_mem : ∀ m cur,
      cur ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h) →
      stepPaste m cur ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h) := by
    intro m cur hcur
    let cur1 : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ if ∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2 then w m t else cur t
    have hcur1 : cur1 ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h) :=
      ite_list_Ico_mem_domFunctionalK_inter hh (hw_mem m) hcur (L_seq m)
    by_cases hinc : incT_seq m = true
    · have heq : stepPaste m cur = fun t ↦ if t.1 = T then w m t else cur1 t := by
        ext t
        dsimp only [stepPaste, cur1, F]
        by_cases htT : t.1 = T
        · simp [hinc, htT]
        · simp [hinc, htT]
      rw [heq]
      exact ite_eq_top_mem_domFunctionalK_inter hh (hw_mem m) hcur1
    · have heq : stepPaste m cur = cur1 := by
        ext t
        dsimp only [stepPaste, cur1, F]
        simp [hinc]
      rw [heq]
      exact hcur1
  let y_seq : ℕ → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
    Nat.rec (w 0) (fun k cur ↦ stepPaste (k + 1) cur)
  have hy_mem : ∀ k : ℕ,
      y_seq k ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h) := by
    intro k
    induction k with
    | zero => exact hw_mem 0
    | succ k ih => exact hstep_mem (k + 1) (y_seq k) ih
  let y := y_seq N
  refine ⟨y, hy_mem N, ?_⟩
  let Bad : Set (Set.Icc (0 : ℝ) T) := ⋃ m ∈ Finset.range (N + 1), symmDiff (E m) (F m)
  have hF_meas : ∀ m, MeasurableSet (F m) := by
    intro m
    dsimp only [F]
    have hL_meas :
        MeasurableSet {t : Set.Icc (0 : ℝ) T | ∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2} := by
      have h_eq : {t : Set.Icc (0 : ℝ) T | ∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2} =
          ⋃ p ∈ (L_seq m).toFinset, {t : Set.Icc (0 : ℝ) T | p.1 ≤ t.1 ∧ t.1 < p.2} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop]
      rw [h_eq]
      exact MeasurableSet.biUnion (Finset.countable_toSet (L_seq m).toFinset) fun p _ ↦
        (measurableSet_Ici.preimage continuous_subtype_val.measurable).inter
          (measurableSet_Iio.preimage continuous_subtype_val.measurable)
    by_cases hinc : incT_seq m = true
    · have h_eq : {t : Set.Icc (0 : ℝ) T |
          (∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (incT_seq m = true ∧ t.1 = T)} =
          {t : Set.Icc (0 : ℝ) T | ∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2} ∪
            {t : Set.Icc (0 : ℝ) T | t.1 = T} := by
        ext t
        simp [hinc]
      rw [h_eq]
      exact hL_meas.union
        (measurableSet_singleton T |>.preimage continuous_subtype_val.measurable)
    · have h_eq : {t : Set.Icc (0 : ℝ) T |
          (∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2) ∨ (incT_seq m = true ∧ t.1 = T)} =
          {t : Set.Icc (0 : ℝ) T | ∃ p ∈ L_seq m, p.1 ≤ t.1 ∧ t.1 < p.2} := by
        ext t
        simp [hinc]
      rw [h_eq]
      exact hL_meas
  have hBad_meas : MeasurableSet Bad :=
    MeasurableSet.biUnion (Finset.range (N + 1)).countable_toSet fun m _ ↦
      (hE_meas m).symmDiff (hF_meas m)
  have hBad_lt_all : μ Bad < δ_all := by
    have hδ_all_ne_top : δ_all ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
      (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
      (lt_of_le_of_lt (hδ_le_neg 0) ENNReal.ofReal_lt_top))
    calc μ Bad ≤ ∑ m ∈ Finset.range (N + 1), μ (symmDiff (E m) (F m)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ Finset.range (N + 1), δ_all / ((N + 2 : ℕ) : ℝ≥0∞) :=
          Finset.sum_le_sum fun m _ ↦ le_of_lt (hsymm_lt m)
      _ = ((N + 1 : ℕ) : ℝ≥0∞) * (δ_all / ((N + 2 : ℕ) : ℝ≥0∞)) := by simp
      _ < δ_all := by
          rw [← ENNReal.ofReal_toReal hδ_all_ne_top]
          have hpos_r : 0 < δ_all.toReal :=
            ENNReal.toReal_pos (ne_of_gt hδ_all_pos) hδ_all_ne_top
          rw [← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_natCast (N + 2),
            ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_lt_ofReal_iff hpos_r]
          have hN2 : ((N + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hBad_lt : ∀ j ∈ Finset.range (N + 1), μ Bad < δ j :=
    fun j hj ↦ lt_of_lt_of_le hBad_lt_all (Finset.inf'_le _ hj)
  have hy_val_outside_Bad : ∀ t ∉ Bad, ∀ m ∈ Finset.range (N + 1), t ∈ E m → y t = w m t := by
    intro t htBad m hmN htEm
    have hiff : ∀ j ∈ Finset.range (N + 1), (t ∈ E j ↔ t ∈ F j) := by
      intro j hj
      have hnot_symm : t ∉ symmDiff (E j) (F j) :=
        fun hmem ↦ htBad (Set.mem_iUnion₂.mpr ⟨j, hj, hmem⟩)
      rw [Set.mem_symmDiff] at hnot_symm
      exact ⟨fun hE ↦ by_contra fun hF ↦ hnot_symm (Or.inl ⟨hE, hF⟩),
        fun hF ↦ by_contra fun hE ↦ hnot_symm (Or.inr ⟨hF, hE⟩)⟩
    have hrec : ∀ k ≤ N, y_seq k t = if m ≤ k then w m t else w 0 t := by
      intro k hk
      induction k with
      | zero =>
        by_cases hm0 : m ≤ 0
        · have h0 : m = 0 := Nat.eq_zero_of_le_zero hm0
          subst h0
          simp [y_seq]
        · simp [y_seq, hm0]
      | succ k ih =>
        have hkN : k ≤ N := Nat.le_of_succ_le hk
        have hk1_mem : k + 1 ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
        change stepPaste (k + 1) (y_seq k) t = _
        dsimp only [stepPaste]
        by_cases hkm : k + 1 = m
        · have htF : t ∈ F (k + 1) := (hiff (k + 1) hk1_mem).mp (hkm ▸ htEm)
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd htF hn)]
          simp [hkm]
        · have hnotE : t ∉ E (k + 1) :=
            fun htE1 ↦ Set.disjoint_left.mp (hE_disj (k + 1) m hkm) htE1 htEm
          have hnotF : t ∉ F (k + 1) := fun htF ↦ hnotE ((hiff (k + 1) hk1_mem).mpr htF)
          rw [ite_eq_right_iff.mpr (fun hf ↦ absurd hf hnotF), ih hkN]
          by_cases hmk : m ≤ k
          · have hmk1 : m ≤ k + 1 := Nat.le_succ_of_le hmk
            simp [hmk, hmk1]
          · have hmk1 : ¬ m ≤ k + 1 :=
              fun h ↦ hmk (Nat.lt_succ_iff.mp (lt_of_le_of_ne h (Ne.symm hkm)))
            simp [hmk, hmk1]
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmN)
    simpa [y, hm_le] using hrec N le_rfl
  have hy_eq_gN : ∀ t ∉ Bad, h t (y t) = gN t := by
    intro t htBad
    obtain ⟨m, hmN, htEm⟩ := hE_cover t
    rw [hy_val_outside_Bad t htBad m hmN htEm, htEm.1]
  have hy_mem_range : ∀ t, ∃ j ∈ Finset.range (N + 1), y t = w j t := by
    intro t
    have hrec : ∀ k ≤ N, ∃ j ∈ Finset.range (k + 1), y_seq k t = w j t := by
      intro k hk
      induction k with
      | zero => exact ⟨0, Finset.mem_range.mpr zero_lt_one, rfl⟩
      | succ k ih =>
        change ∃ j ∈ Finset.range (k + 2), stepPaste (k + 1) (y_seq k) t = w j t
        dsimp only [stepPaste]
        split_ifs with htF
        · exact ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
        · obtain ⟨j, hj, hjeq⟩ := ih (Nat.le_of_succ_le hk)
          exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hjeq⟩
    exact hrec N le_rfl
  have hy_pos_bound : ∫⁻ t, erealPosPart (h t (y t)) ∂μ ≤ P_N + ENNReal.ofReal (ε₀ / 2) := by
    rw [← lintegral_add_compl (fun t ↦ erealPosPart (h t (y t))) hBad_meas, add_comm]
    refine add_le_add ?_ ?_
    · calc ∫⁻ t in Badᶜ, erealPosPart (h t (y t)) ∂μ
          = ∫⁻ t in Badᶜ, erealPosPart (gN t) ∂μ := by
              refine setLIntegral_congr_fun hBad_meas.compl ?_
              intro t ht
              dsimp only
              rw [hy_eq_gN t ht]
        _ ≤ ∫⁻ t, erealPosPart (gN t) ∂μ := setLIntegral_le_lintegral _ _
    · have hpt : ∀ t, erealPosPart (h t (y t)) ≤
          ∑ j ∈ Finset.range (N + 1), erealPosPart (h t (w j t)) := by
        intro t
        obtain ⟨j, hj, hjeq⟩ := hy_mem_range t
        rw [hjeq]
        exact Finset.single_le_sum
          (fun i _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ erealPosPart (h t (w i t)))) hj
      calc ∫⁻ t in Bad, erealPosPart (h t (y t)) ∂μ
          ≤ ∫⁻ t in Bad, (∑ j ∈ Finset.range (N + 1), erealPosPart (h t (w j t))) ∂μ :=
              setLIntegral_mono' hBad_meas fun t _ ↦ hpt t
        _ = ∑ j ∈ Finset.range (N + 1), ∫⁻ t in Bad, erealPosPart (h t (w j t)) ∂μ :=
              lintegral_finset_sum_meas _ fun j _ ↦ measurable_erealPosPart.comp (hwm_meas j)
        _ ≤ ∑ _j ∈ Finset.range (N + 1), ENNReal.ofReal η_pos_step :=
              Finset.sum_le_sum fun j hj ↦ le_of_lt (hδ_pos_int j Bad (hBad_lt j hj))
        _ = ENNReal.ofReal (ε₀ / 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              dsimp only [η_pos_step]
              push_cast
              field_simp
  have hy_neg_bound :
      ENNReal.ofReal (max 0 B_target) ≤
        ∫⁻ t, erealNegPart (h t (y t)) ∂μ + ENNReal.ofReal ε₀ := by
    have hstep_neg : ∀ m ∈ Finset.range (N + 1),
        ∫⁻ t in E m, min (erealNegPart (h t (w m t))) (M1 : ℝ≥0∞) ∂μ ≤
          (∫⁻ t in E m, erealNegPart (h t (y t)) ∂μ) +
            ENNReal.ofReal (ε₀ / (2 * ((N : ℝ) + 1))) := by
      intro m hmN
      rw [← lintegral_inter_add_sdiff (fun t ↦ min (erealNegPart (h t (w m t))) (M1 : ℝ≥0∞))
        (E m) hBad_meas, add_comm]
      refine add_le_add ?_ ?_
      · calc ∫⁻ t in E m \ Bad, min (erealNegPart (h t (w m t))) (M1 : ℝ≥0∞) ∂μ
            ≤ ∫⁻ t in E m \ Bad, erealNegPart (h t (y t)) ∂μ := by
                refine setLIntegral_mono' ((hE_meas m).diff hBad_meas) fun t ⟨htE, htBad⟩ ↦ ?_
                rw [hy_val_outside_Bad t htBad m hmN htE]
                exact min_le_left _ _
          _ ≤ ∫⁻ t in E m, erealNegPart (h t (y t)) ∂μ :=
                lintegral_mono_set Set.sdiff_subset
      · calc ∫⁻ t in E m ∩ Bad, min (erealNegPart (h t (w m t))) (M1 : ℝ≥0∞) ∂μ
            ≤ ∫⁻ _ in E m ∩ Bad, (M1 : ℝ≥0∞) ∂μ :=
                setLIntegral_mono' ((hE_meas m).inter hBad_meas) fun _ _ ↦ min_le_right _ _
          _ = (M1 : ℝ≥0∞) * μ (E m ∩ Bad) := by simp
          _ ≤ (M1 : ℝ≥0∞) * μ Bad := by
                gcongr
                exact Set.inter_subset_right
          _ ≤ (M1 : ℝ≥0∞) * ENNReal.ofReal η_neg_step := by
                gcongr
                exact (le_of_lt (hBad_lt m hmN)).trans (hδ_le_neg m)
          _ = ENNReal.ofReal (ε₀ / (2 * ((N : ℝ) + 1))) := by
                rw [← ENNReal.ofReal_natCast M1, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                dsimp only [η_neg_step]
                field_simp [ne_of_gt hM1_pos]
    have hsum_neg : ∑ m ∈ Finset.range (N + 1), ∫⁻ t in E m, erealNegPart (h t (y t)) ∂μ =
        ∫⁻ t, erealNegPart (h t (y t)) ∂μ := by
      have h_union : (⋃ m ∈ Finset.range (N + 1), E m) = Set.univ := by
        ext t
        simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
        exact hE_cover t
      rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦ hE_disj i j hij) (fun m _ ↦ hE_meas m),
        h_union, Measure.restrict_univ]
    calc ENNReal.ofReal (max 0 B_target)
        ≤ ∑ m ∈ Finset.range (N + 1),
            ∫⁻ t in E m, min (erealNegPart (h t (w m t))) (M1 : ℝ≥0∞) ∂μ +
          ENNReal.ofReal (ε₀ / 2) := hM1_bound
      _ ≤ ∑ m ∈ Finset.range (N + 1),
            ((∫⁻ t in E m, erealNegPart (h t (y t)) ∂μ) +
              ENNReal.ofReal (ε₀ / (2 * ((N : ℝ) + 1)))) +
          ENNReal.ofReal (ε₀ / 2) :=
          add_le_add_left (Finset.sum_le_sum hstep_neg) _
      _ = (∫⁻ t, erealNegPart (h t (y t)) ∂μ) +
            (ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2)) := by
          rw [Finset.sum_add_distrib, hsum_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul (by positivity)]
          have hmul : ((N + 1 : ℕ) : ℝ) * (ε₀ / (2 * ((N : ℝ) + 1))) = ε₀ / 2 := by
            push_cast
            field_simp
          rw [hmul, add_assoc]
      _ = (∫⁻ t, erealNegPart (h t (y t)) ∂μ) + ENNReal.ofReal ε₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hy_pos_ne : ∫⁻ t, erealPosPart (h t (y t)) ∂μ ≠ ⊤ :=
    ne_of_lt (extendedIntegral_lt_top_iff.mp (hy_mem N).1)
  rw [functionalK_apply, extendedIntegral_of_lintegral_pos_ne_top hy_pos_ne]
  by_cases hy_neg_top : ∫⁻ t, erealNegPart (h t (y t)) ∂μ = ⊤
  · simp [hy_neg_top]
  · rw [← EReal.coe_ennreal_toReal hy_pos_ne, ← EReal.coe_ennreal_toReal hy_neg_top,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hy_pos_r : (∫⁻ t, erealPosPart (h t (y t)) ∂μ).toReal ≤ P_N.toReal + ε₀ / 2 := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hgN_pos_ne, ENNReal.ofReal_ne_top⟩)
        hy_pos_bound
      rw [ENNReal.toReal_add hgN_pos_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hy_neg_r : B_target ≤ (∫⁻ t, erealNegPart (h t (y t)) ∂μ).toReal + ε₀ := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy_neg_top, ENNReal.ofReal_ne_top⟩)
        hy_neg_bound
      rw [ENNReal.toReal_add hy_neg_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (le_max_left 0 B_target),
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact (le_max_right 0 B_target).trans h1
    linarith

/-- Interchange of infimum and extended-real integration over càdlàg selections: under
`AssumptionTwo`, for any finite Borel measure $\mu$ on $[0, T]$ and convex normal integrand
$h : [0, T] \times \mathbb{R}^d \to \overline{\mathbb{R}}$,
$$
\inf_{y \in \mathcal{D}(S)} \int_{[0, T]} h(t, y(t)) \, \mu(dt) =
\int_{[0, T]} \inf_{y \in \mathbb{R}^d} h(t, y) \, \mu(dt)
$$
whenever the left-hand side is strictly less than $+\infty$. -/
theorem interchange_inf_extendedIntegral {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)} [IsFiniteMeasure μ]
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hass : AssumptionTwo μ h)
    (hfin : sInf {z : EReal | ∃ y ∈ cadlagSelections (domainImageClosure h),
      functionalK μ h y = z} < ⊤) :
    sInf {z : EReal | ∃ y ∈ cadlagSelections (domainImageClosure h),
      functionalK μ h y = z} =
    extendedIntegral μ (fun t ↦ ⨅ y : EuclideanSpace ℝ (Fin d), h t y) := by
  refine le_antisymm ?_ iInf_extendedIntegral_le_sInf_functionalK
  have hne : (domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h)).Nonempty := by
    rcases sInf_lt_iff.mp hfin with ⟨z, ⟨y, hyD, rfl⟩, hz_lt⟩
    exact ⟨y, hz_lt, hyD⟩
  refine EReal.le_of_forall_lt_iff_le.mp
    fun (R : ℝ) (hR_gt : extendedIntegral μ _ < (R : EReal)) ↦ ?_
  obtain ⟨w, hw_mem, hw_dense⟩ := exists_countable_domFunctionalK_dense hass hne
  let g : ℕ → Set.Icc (0 : ℝ) T → EReal := fun N t ↦ ⨅ m ∈ Finset.range (N + 1), h t (w m t)
  have hwm_meas : ∀ m : ℕ, Measurable (fun t ↦ h t (w m t)) :=
    fun m ↦ hass.isConvexNormal.1.measurable_comp (measurable_of_isCadlag (hw_mem m).2.1)
  have hg_meas : ∀ N, Measurable (g N) :=
    fun N ↦ Measurable.biInf (Finset.range (N + 1) : Set ℕ) (Finset.countable_toSet _)
      fun m _ ↦ hwm_meas m
  have hg_anti : ∀ N t, g (N + 1) t ≤ g N t := by
    intro N t
    refine le_iInf₂ fun m hm ↦ ?_
    exact biInf_le (fun j ↦ h t (w j t)) (Finset.mem_range_succ_iff.mpr
      (Nat.le_succ_of_le (Finset.mem_range_succ_iff.mp hm)))
  have hg0_pos : ∫⁻ t, erealPosPart (g 0 t) ∂μ < ⊤ := by
    have h0 : ∫⁻ t, erealPosPart (h t (w 0 t)) ∂μ < ⊤ :=
      extendedIntegral_lt_top_iff.mp (hw_mem 0).1
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ erealPosPart_mono ?_) h0
    exact biInf_le (fun j ↦ h t (w j t)) (Finset.mem_range.mpr zero_lt_one)
  have hg_inf_eq : (fun t ↦ ⨅ N : ℕ, g N t) = fun t ↦ ⨅ m : ℕ, h t (w m t) := by
    ext t
    refine le_antisymm ?_ ?_
    · refine le_iInf fun m ↦ ?_
      exact (iInf_le (fun N ↦ g N t) m).trans
        (biInf_le (fun j ↦ h t (w j t)) (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    · refine le_iInf fun N ↦ le_iInf₂ fun m _ ↦ ?_
      exact iInf_le (fun j ↦ h t (w j t)) m
  have hinf_w_lt : extendedIntegral μ (fun t ↦ ⨅ N : ℕ, g N t) < (R : EReal) := by
    rw [hg_inf_eq]
    exact lt_of_le_of_lt
      (extendedIntegral_mono (iInf_countable_dense_le_iInf hass.isConvexNormal hw_dense))
      hR_gt
  obtain ⟨N, hN⟩ :=
    extendedIntegral_lt_coe_of_iInf_lt_coe hg_meas hg_anti hg0_pos hinf_w_lt
  obtain ⟨y, hy_mem, hy_le⟩ :=
    exists_domFunctionalK_inter_lt_of_finite_iInf hass.isConvexNormal.1 hw_mem hN
  have hsInf_le : sInf {z : EReal | ∃ u ∈ cadlagSelections (domainImageClosure h),
      functionalK μ h u = z} ≤ functionalK μ h y :=
    sInf_le ⟨y, hy_mem.2, rfl⟩
  exact hsInf_le.trans hy_le

/-- Interchange of infimum and extended-real integration stated directly for a nonnegative Radon
measure (`IsFiniteMeasureOnCompacts μ`) on the compact interval $[0, T]$. -/
theorem interchange_inf_extendedIntegral_of_radon {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)} [IsFiniteMeasureOnCompacts μ]
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hass : AssumptionTwo μ h)
    (hfin : sInf {z : EReal | ∃ y ∈ cadlagSelections (domainImageClosure h),
      functionalK μ h y = z} < ⊤) :
    sInf {z : EReal | ∃ y ∈ cadlagSelections (domainImageClosure h),
      functionalK μ h y = z} =
    extendedIntegral μ (fun t ↦ ⨅ y : EuclideanSpace ℝ (Fin d), h t y) :=
  interchange_inf_extendedIntegral hass hfin

end MainTheorem16

end Papers.arxiv_2204_04632
