module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Alonistiotis, Antonis Antonopoulos,
   Nikolaos Melissinos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis, "Approximating
   Subset Sum Ratio via Partition Computations", arXiv:2201.04165,
   https://arxiv.org/abs/2201.04165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Subset Sum Ratio via Partition Computations

Core mathematical definitions and basic API for `arXiv:2201.04165`
("Approximating Subset Sum Ratio via Partition Computations", Section 1–3, `main.tex:137–233`).

## Main definitions

- `Papers.arxiv_2201_04165.setSum`: the sum `Σ(S) = ∑ s ∈ S, s` of a finite set `S ⊆ ℕ`.
- `Papers.arxiv_2201_04165.subsetSumRatio`: the ratio
  `max(Σ(S₁), Σ(S₂)) / min(Σ(S₁), Σ(S₂))` (`main.tex:138–141`).
- `Papers.arxiv_2201_04165.IsValidSSRPair`, `IsConstrainedSSRPair`, `IsOptSSR`,
  `IsOptConstrainedSSR`: feasible and optimal pairs for unconstrained and constrained SSR.
- `Papers.arxiv_2201_04165.largeElems`, `smallElems`: the threshold partition
  `L(S, ε)` and `M(S, ε)` (`main.tex:203–207`).
- `Papers.arxiv_2201_04165.optPartitionSum`, `IsOptPartition`, `partComplement`:
  exact `Partition` (`main.tex:214–217`).
- `Papers.arxiv_2201_04165.IsApproxPartition`: `(1 - ε)`-approximate `Partition`
  (`main.tex:219–222`).
- `Papers.arxiv_2201_04165.epsPrime`: the reduced Partition error `ε' = ε / (2 + ε)`
  (`main.tex:332, 607–616`).
-/

public section

namespace Papers.arxiv_2201_04165

/-! ### Subset Sums (`Σ(S)`) -/

/-- The sum `Σ(S) = ∑ s ∈ S, s` of a finite set of natural numbers (`main.tex:200`). -/
@[expose] def setSum (S : Finset ℕ) : ℕ :=
  ∑ s ∈ S, s

@[simp]
theorem setSum_empty : setSum ∅ = 0 := by
  simp [setSum]

@[simp]
theorem setSum_singleton (a : ℕ) : setSum {a} = a := by
  simp [setSum]

theorem setSum_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) :
    setSum (insert a S) = a + setSum S := by
  simp [setSum, Finset.sum_insert ha]

theorem setSum_union_disjoint {S₁ S₂ : Finset ℕ} (h : Disjoint S₁ S₂) :
    setSum (S₁ ∪ S₂) = setSum S₁ + setSum S₂ := by
  simp [setSum, Finset.sum_union h]

theorem setSum_toFinset {l : List ℕ} (hl : l.Nodup) : setSum l.toFinset = l.sum := by
  simpa [setSum] using List.sum_toFinset (f := id) (l := l) hl

theorem setSum_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) : setSum S₁ ≤ setSum S₂ :=
  Finset.sum_le_sum_of_subset h

theorem le_setSum_of_mem {a : ℕ} {S : Finset ℕ} (ha : a ∈ S) : a ≤ setSum S :=
  Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha

theorem setSum_sdiff_add_inter (S₁ S₂ : Finset ℕ) :
    setSum (S₁ \ S₂) + setSum (S₁ ∩ S₂) = setSum S₁ := by
  have hdisj : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  rw [← setSum_union_disjoint hdisj, Finset.sdiff_union_inter]

theorem setSum_sdiff_add_subset {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    setSum (S₂ \ S₁) + setSum S₁ = setSum S₂ := by
  rw [← setSum_union_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

theorem setSum_pos_of_nonempty {S : Finset ℕ} (hpos : ∀ a ∈ S, 0 < a) (hne : S.Nonempty) :
    0 < setSum S := by
  obtain ⟨a, ha⟩ := hne
  exact lt_of_lt_of_le (hpos a ha) (le_setSum_of_mem ha)

theorem nonempty_of_setSum_pos {S : Finset ℕ} (h : 0 < setSum S) : S.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty.mp hne, setSum_empty] at h
  exact Nat.lt_irrefl 0 h

theorem setSum_le_card_mul_max' {A S : Finset ℕ} (hA : A.Nonempty) (hSA : S ⊆ A) :
    setSum S ≤ S.card * A.max' hA := by
  simpa [setSum] using
    Finset.sum_le_card_nsmul S id (A.max' hA) (fun s hs ↦ A.le_max' s (hSA hs))

theorem setSum_lt_card_mul_max' {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card) :
    setSum A < A.card * A.max' hA := by
  have hmax_mem : A.max' hA ∈ A := A.max'_mem hA
  have hrest_ne : (A.erase (A.max' hA)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hmax_mem]
    omega
  obtain ⟨b, hb⟩ := hrest_ne
  have hbA : b ∈ A := Finset.mem_of_mem_erase hb
  have hb_lt : b < A.max' hA :=
    lt_of_le_of_ne (A.le_max' b hbA) (Finset.ne_of_mem_erase hb)
  have hsum_le :
      ∑ s ∈ A, s < ∑ _s ∈ A, A.max' hA :=
    Finset.sum_lt_sum (fun s hs ↦ A.le_max' s hs) ⟨b, hbA, hb_lt⟩
  simpa [setSum, Finset.sum_const, smul_eq_mul] using hsum_le

/-! ### Subset Sum Ratio Objective and Feasibility (`main.tex:137–141, 228–233`) -/

/-- The subset sum ratio `max(Σ(S₁), Σ(S₂)) / min(Σ(S₁), Σ(S₂))` (`main.tex:138–141`). -/
noncomputable def subsetSumRatio (S₁ S₂ : Finset ℕ) : ℝ :=
  (max (setSum S₁) (setSum S₂) : ℝ) / (min (setSum S₁) (setSum S₂) : ℝ)

theorem subsetSumRatio_comm (S₁ S₂ : Finset ℕ) :
    subsetSumRatio S₁ S₂ = subsetSumRatio S₂ S₁ := by
  simp [subsetSumRatio, max_comm, min_comm]

theorem subsetSumRatio_eq_div_of_le {S₁ S₂ : Finset ℕ} (h : setSum S₁ ≤ setSum S₂) :
    subsetSumRatio S₁ S₂ = (setSum S₂ : ℝ) / (setSum S₁ : ℝ) := by
  have h' : (setSum S₁ : ℝ) ≤ (setSum S₂ : ℝ) := by exact_mod_cast h
  simp [subsetSumRatio, max_eq_right h', min_eq_left h']

theorem subsetSumRatio_eq_div_of_ge {S₁ S₂ : Finset ℕ} (h : setSum S₂ ≤ setSum S₁) :
    subsetSumRatio S₁ S₂ = (setSum S₁ : ℝ) / (setSum S₂ : ℝ) := by
  rw [subsetSumRatio_comm]
  exact subsetSumRatio_eq_div_of_le h

theorem one_le_subsetSumRatio {S₁ S₂ : Finset ℕ}
    (h₁ : 0 < setSum S₁) (h₂ : 0 < setSum S₂) :
    1 ≤ subsetSumRatio S₁ S₂ := by
  rw [subsetSumRatio]
  have hmin_pos : (0 : ℝ) < (min (setSum S₁) (setSum S₂) : ℝ) := by
    exact_mod_cast lt_min h₁ h₂
  rw [one_le_div hmin_pos]
  exact_mod_cast min_le_max

theorem subsetSumRatio_eq_one_of_eq {S₁ S₂ : Finset ℕ}
    (h₁ : 0 < setSum S₁) (heq : setSum S₁ = setSum S₂) :
    subsetSumRatio S₁ S₂ = 1 := by
  rw [subsetSumRatio_eq_div_of_le heq.le, heq]
  have hpos : (setSum S₂ : ℝ) ≠ 0 := by
    exact_mod_cast (heq ▸ h₁).ne'
  exact div_self hpos

/-- A valid pair of subsets for Subset Sum Ratio on `A`: two disjoint nonempty subsets of `A`. -/
structure IsValidSSRPair (A S₁ S₂ : Finset ℕ) : Prop where
  /-- The first subset is contained in `A`. -/
  subset_left : S₁ ⊆ A
  /-- The second subset is contained in `A`. -/
  subset_right : S₂ ⊆ A
  /-- The two subsets are disjoint. -/
  disjoint : Disjoint S₁ S₂
  /-- The first subset is nonempty. -/
  nonempty_left : S₁.Nonempty
  /-- The second subset is nonempty. -/
  nonempty_right : S₂.Nonempty

theorem isValidSSRPair_iff {A S₁ S₂ : Finset ℕ} :
    IsValidSSRPair A S₁ S₂ ↔
      S₁ ⊆ A ∧ S₂ ⊆ A ∧ Disjoint S₁ S₂ ∧ S₁.Nonempty ∧ S₂.Nonempty :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

theorem IsValidSSRPair.symm {A S₁ S₂ : Finset ℕ} (h : IsValidSSRPair A S₁ S₂) :
    IsValidSSRPair A S₂ S₁ :=
  ⟨h.subset_right, h.subset_left, h.disjoint.symm, h.nonempty_right, h.nonempty_left⟩

theorem IsValidSSRPair.mono {A B S₁ S₂ : Finset ℕ} (hAB : A ⊆ B)
    (h : IsValidSSRPair A S₁ S₂) : IsValidSSRPair B S₁ S₂ :=
  ⟨h.subset_left.trans hAB, h.subset_right.trans hAB, h.disjoint, h.nonempty_left, h.nonempty_right⟩

theorem IsValidSSRPair.one_le_ratio {A S₁ S₂ : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (h : IsValidSSRPair A S₁ S₂) :
    1 ≤ subsetSumRatio S₁ S₂ :=
  one_le_subsetSumRatio
    (setSum_pos_of_nonempty (fun a ha ↦ hpos a (h.subset_left ha)) h.nonempty_left)
    (setSum_pos_of_nonempty (fun a ha ↦ hpos a (h.subset_right ha)) h.nonempty_right)

/-- A valid pair for the constrained Subset Sum Ratio problem on `A`: one of the two subsets
contains `max(A)` (`main.tex:229–231`). -/
structure IsConstrainedSSRPair (A : Finset ℕ) (hA : A.Nonempty) (S₁ S₂ : Finset ℕ) : Prop where
  /-- The pair is a valid SSR pair on `A`. -/
  valid : IsValidSSRPair A S₁ S₂
  /-- The maximum element of `A` belongs to `S₁ ∪ S₂`. -/
  max_mem : A.max' hA ∈ S₁ ∪ S₂

theorem isConstrainedSSRPair_iff {A : Finset ℕ} {hA : A.Nonempty} {S₁ S₂ : Finset ℕ} :
    IsConstrainedSSRPair A hA S₁ S₂ ↔ IsValidSSRPair A S₁ S₂ ∧ A.max' hA ∈ S₁ ∪ S₂ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem IsConstrainedSSRPair.symm {A : Finset ℕ} {hA : A.Nonempty} {S₁ S₂ : Finset ℕ}
    (h : IsConstrainedSSRPair A hA S₁ S₂) : IsConstrainedSSRPair A hA S₂ S₁ :=
  ⟨h.valid.symm, by simpa [Finset.union_comm] using h.max_mem⟩

/-- `(S₁, S₂)` is an optimal solution to the unconstrained Subset Sum Ratio problem on `A`. -/
structure IsOptSSR (A S₁ S₂ : Finset ℕ) : Prop where
  /-- The pair is feasible for unconstrained SSR on `A`. -/
  valid : IsValidSSRPair A S₁ S₂
  /-- Its ratio is minimum among all feasible pairs on `A`. -/
  le_ratio : ∀ T₁ T₂, IsValidSSRPair A T₁ T₂ → subsetSumRatio S₁ S₂ ≤ subsetSumRatio T₁ T₂

theorem isOptSSR_iff {A S₁ S₂ : Finset ℕ} :
    IsOptSSR A S₁ S₂ ↔
      IsValidSSRPair A S₁ S₂ ∧
        ∀ T₁ T₂, IsValidSSRPair A T₁ T₂ → subsetSumRatio S₁ S₂ ≤ subsetSumRatio T₁ T₂ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- `(S₁, S₂)` is an optimal solution to the constrained Subset Sum Ratio problem on `A`
(`r_opt`, `main.tex:231`). -/
structure IsOptConstrainedSSR (A : Finset ℕ) (hA : A.Nonempty) (S₁ S₂ : Finset ℕ) : Prop where
  /-- The pair is feasible for constrained SSR on `A`. -/
  constrained : IsConstrainedSSRPair A hA S₁ S₂
  /-- Its ratio is minimum among all constrained SSR pairs on `A`. -/
  le_ratio : ∀ T₁ T₂, IsConstrainedSSRPair A hA T₁ T₂ →
    subsetSumRatio S₁ S₂ ≤ subsetSumRatio T₁ T₂

theorem isOptConstrainedSSR_iff {A : Finset ℕ} {hA : A.Nonempty} {S₁ S₂ : Finset ℕ} :
    IsOptConstrainedSSR A hA S₁ S₂ ↔
      IsConstrainedSSRPair A hA S₁ S₂ ∧
        ∀ T₁ T₂, IsConstrainedSSRPair A hA T₁ T₂ → subsetSumRatio S₁ S₂ ≤ subsetSumRatio T₁ T₂ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem IsOptConstrainedSSR.symm {A : Finset ℕ} {hA : A.Nonempty} {S₁ S₂ : Finset ℕ}
    (h : IsOptConstrainedSSR A hA S₁ S₂) : IsOptConstrainedSSR A hA S₂ S₁ :=
  ⟨h.constrained.symm, fun T₁ T₂ hT ↦ by rw [subsetSumRatio_comm]; exact h.le_ratio T₁ T₂ hT⟩

theorem exists_isValidSSRPair {A : Finset ℕ} (hcard : 2 ≤ A.card) :
    ∃ S₁ S₂, IsValidSSRPair A S₁ S₂ := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  refine ⟨{a}, {b}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_subset_iff.mpr hb,
    Finset.disjoint_singleton.mpr hab, Finset.singleton_nonempty a, Finset.singleton_nonempty b⟩

theorem exists_isConstrainedSSRPair {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card) :
    ∃ S₁ S₂, IsConstrainedSSRPair A hA S₁ S₂ := by
  have hmax : A.max' hA ∈ A := A.max'_mem hA
  have hne : (A.erase (A.max' hA)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hmax]
    omega
  obtain ⟨b, hb⟩ := hne
  refine ⟨{b}, {A.max' hA},
    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hb),
      Finset.singleton_subset_iff.mpr hmax,
      Finset.disjoint_singleton.mpr (Finset.ne_of_mem_erase hb),
      Finset.singleton_nonempty b, Finset.singleton_nonempty _⟩,
    Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩

/-- Every finite set `A` with `|A| ≥ 2` admits an optimal unconstrained SSR solution. -/
theorem exists_isOptSSR {A : Finset ℕ} (hcard : 2 ≤ A.card) :
    ∃ S₁ S₂, IsOptSSR A S₁ S₂ := by
  classical
  let valid : Finset (Finset ℕ × Finset ℕ) :=
    (A.powerset ×ˢ A.powerset).filter fun p ↦ IsValidSSRPair A p.1 p.2
  have hne : valid.Nonempty := by
    obtain ⟨S₁, S₂, hS⟩ := exists_isValidSSRPair hcard
    refine ⟨(S₁, S₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hS.subset_left, Finset.mem_powerset.mpr hS.subset_right⟩, hS⟩⟩
  obtain ⟨⟨S₁, S₂⟩, hmem, hmin⟩ := valid.exists_min_image (fun p ↦ subsetSumRatio p.1 p.2) hne
  refine ⟨S₁, S₂, (Finset.mem_filter.mp hmem).2, fun T₁ T₂ hT ↦ hmin (T₁, T₂) ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr hT.subset_left, Finset.mem_powerset.mpr hT.subset_right⟩, hT⟩

/-- Every finite set `A` with `|A| ≥ 2` admits an optimal constrained SSR solution. -/
theorem exists_isOptConstrainedSSR {A : Finset ℕ} (hA : A.Nonempty) (hcard : 2 ≤ A.card) :
    ∃ S₁ S₂, IsOptConstrainedSSR A hA S₁ S₂ := by
  classical
  let valid : Finset (Finset ℕ × Finset ℕ) :=
    (A.powerset ×ˢ A.powerset).filter fun p ↦ IsConstrainedSSRPair A hA p.1 p.2
  have hne : valid.Nonempty := by
    obtain ⟨S₁, S₂, hS⟩ := exists_isConstrainedSSRPair hA hcard
    refine ⟨(S₁, S₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hS.valid.subset_left,
        Finset.mem_powerset.mpr hS.valid.subset_right⟩, hS⟩⟩
  obtain ⟨⟨S₁, S₂⟩, hmem, hmin⟩ := valid.exists_min_image (fun p ↦ subsetSumRatio p.1 p.2) hne
  refine ⟨S₁, S₂, (Finset.mem_filter.mp hmem).2, fun T₁ T₂ hT ↦ hmin (T₁, T₂) ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr hT.valid.subset_left,
      Finset.mem_powerset.mpr hT.valid.subset_right⟩, hT⟩

/-! ### Large and Small Elements (`main.tex:201–210`) -/

/-- The set of large elements `L(S, ε) = {s ∈ S | s ≥ ε · max(S)}` (`main.tex:203`). -/
noncomputable def largeElems (S : Finset ℕ) (hS : S.Nonempty) (ε : ℝ) : Finset ℕ := by
  classical
  exact S.filter fun s ↦ ε * (S.max' hS : ℝ) ≤ (s : ℝ)

/-- The set of small elements `M(S, ε) = {s ∈ S | s < ε · max(S)}` (`main.tex:206`). -/
noncomputable def smallElems (S : Finset ℕ) (hS : S.Nonempty) (ε : ℝ) : Finset ℕ := by
  classical
  exact S.filter fun s ↦ (s : ℝ) < ε * (S.max' hS : ℝ)

theorem mem_largeElems {S : Finset ℕ} {hS : S.Nonempty} {ε : ℝ} {s : ℕ} :
    s ∈ largeElems S hS ε ↔ s ∈ S ∧ ε * (S.max' hS : ℝ) ≤ (s : ℝ) := by
  classical
  simp [largeElems]

theorem mem_smallElems {S : Finset ℕ} {hS : S.Nonempty} {ε : ℝ} {s : ℕ} :
    s ∈ smallElems S hS ε ↔ s ∈ S ∧ (s : ℝ) < ε * (S.max' hS : ℝ) := by
  classical
  simp [smallElems]

theorem largeElems_subset (S : Finset ℕ) (hS : S.Nonempty) (ε : ℝ) :
    largeElems S hS ε ⊆ S :=
  fun _ hs ↦ (mem_largeElems.mp hs).1

theorem smallElems_subset (S : Finset ℕ) (hS : S.Nonempty) (ε : ℝ) :
    smallElems S hS ε ⊆ S :=
  fun _ hs ↦ (mem_smallElems.mp hs).1

theorem max'_mem_largeElems {S : Finset ℕ} (hS : S.Nonempty) {ε : ℝ} (hε : ε ≤ 1) :
    S.max' hS ∈ largeElems S hS ε := by
  refine mem_largeElems.mpr ⟨S.max'_mem hS, ?_⟩
  have h0 : (0 : ℝ) ≤ (S.max' hS : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem disjoint_largeElems_smallElems (S : Finset ℕ) (hS : S.Nonempty) (ε : ℝ) :
    Disjoint (largeElems S hS ε) (smallElems S hS ε) := by
  rw [Finset.disjoint_left]
  intro s hsL hsM
  exact not_lt_of_ge (mem_largeElems.mp hsL).2 (mem_smallElems.mp hsM).2

theorem largeElems_union_smallElems (S : Finset ℕ) (hS : S.Nonempty) (ε : ℝ) :
    largeElems S hS ε ∪ smallElems S hS ε = S := by
  ext s
  simp only [Finset.mem_union, mem_largeElems, mem_smallElems]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hs
    rcases le_or_gt (ε * (S.max' hS : ℝ)) (s : ℝ) with h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩

theorem sdiff_smallElems_eq_largeElems (S : Finset ℕ) (hS : S.Nonempty) (ε : ℝ) :
    S \ smallElems S hS ε = largeElems S hS ε := by
  ext s
  simp only [Finset.mem_sdiff, mem_smallElems, mem_largeElems, not_and, not_lt]
  exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h hs⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun _ ↦ h⟩⟩

/-! ### Exact and Approximate Partition (Definitions 1 & 2, `main.tex:214–222`) -/

/-- The complement `X̄_p = X \ X_p` of a Partition subset `X_p ⊆ X` (`main.tex:216, 221`). -/
def partComplement (X Xp : Finset ℕ) : Finset ℕ :=
  X \ Xp

theorem partComplement_subset (X Xp : Finset ℕ) : partComplement X Xp ⊆ X :=
  Finset.sdiff_subset

theorem partComplement_union_left {S₁ S₂ : Finset ℕ} (h : Disjoint S₁ S₂) :
    partComplement (S₁ ∪ S₂) S₁ = S₂ :=
  Finset.union_sdiff_cancel_left h

theorem disjoint_partComplement (X Xp : Finset ℕ) : Disjoint Xp (partComplement X Xp) :=
  Finset.disjoint_sdiff

theorem setSum_add_partComplement {X Xp : Finset ℕ} (h : Xp ⊆ X) :
    setSum Xp + setSum (partComplement X Xp) = setSum X := by
  rw [add_comm, partComplement]
  exact setSum_sdiff_add_subset h

/-- The optimal Partition objective value `max { Σ(Z) | Z ⊆ X, Σ(Z) ≤ Σ(X) / 2 }`
(`main.tex:215`). -/
def optPartitionSum (X : Finset ℕ) : ℕ :=
  (X.powerset.filter fun Z ↦ 2 * setSum Z ≤ setSum X).sup setSum

theorem setSum_le_optPartitionSum {X Z : Finset ℕ} (hZ : Z ⊆ X)
    (hle : 2 * setSum Z ≤ setSum X) : setSum Z ≤ optPartitionSum X := by
  exact Finset.le_sup (f := setSum)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ, hle⟩)

theorem two_mul_optPartitionSum_le (X : Finset ℕ) :
    2 * optPartitionSum X ≤ setSum X := by
  have hne : (X.powerset.filter fun Z ↦ 2 * setSum Z ≤ setSum X).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset X), by simp⟩⟩
  obtain ⟨Z, hZ, hmax⟩ :=
    Finset.exists_mem_eq_sup _ hne setSum
  rw [optPartitionSum, hmax]
  exact (Finset.mem_filter.mp hZ).2

/-- Definition 1 (`\Part`, `main.tex:214–217`): `Xp ⊆ X` maximizes `Σ(Z)` among subsets `Z ⊆ X`
with `Σ(Z) ≤ Σ(X) / 2` (equivalently `2 * Σ(Z) ≤ Σ(X)`). -/
structure IsOptPartition (X Xp : Finset ℕ) : Prop where
  /-- `Xp` is a subset of `X`. -/
  subset : Xp ⊆ X
  /-- `Σ(Xp) ≤ Σ(X) / 2`. -/
  two_mul_le : 2 * setSum Xp ≤ setSum X
  /-- `Xp` maximizes `Σ(Z)` over subsets with `Σ(Z) ≤ Σ(X) / 2`. -/
  le_of_two_mul_le : ∀ Z ⊆ X, 2 * setSum Z ≤ setSum X → setSum Z ≤ setSum Xp

theorem isOptPartition_iff {X Xp : Finset ℕ} :
    IsOptPartition X Xp ↔
      Xp ⊆ X ∧ 2 * setSum Xp ≤ setSum X ∧
        ∀ Z ⊆ X, 2 * setSum Z ≤ setSum X → setSum Z ≤ setSum Xp :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem IsOptPartition.setSum_eq {X Xp : Finset ℕ} (h : IsOptPartition X Xp) :
    setSum Xp = optPartitionSum X := by
  apply le_antisymm
  · exact setSum_le_optPartitionSum h.subset h.two_mul_le
  · have hne : (X.powerset.filter fun Z ↦ 2 * setSum Z ≤ setSum X).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset X), by simp⟩⟩
    obtain ⟨Z, hZ, hmax⟩ := Finset.exists_mem_eq_sup _ hne setSum
    rw [optPartitionSum, hmax]
    obtain ⟨hZX, hZle⟩ := Finset.mem_filter.mp hZ
    exact h.le_of_two_mul_le Z (Finset.mem_powerset.mp hZX) hZle

theorem isOptPartition_iff_eq_optPartitionSum {X Xp : Finset ℕ} :
    IsOptPartition X Xp ↔ Xp ⊆ X ∧ setSum Xp = optPartitionSum X := by
  constructor
  · intro h
    exact ⟨h.subset, h.setSum_eq⟩
  · rintro ⟨hsub, heq⟩
    refine ⟨hsub, ?_, fun Z hZX hle ↦ ?_⟩
    · rw [heq]
      exact two_mul_optPartitionSum_le X
    · rw [heq]
      exact setSum_le_optPartitionSum hZX hle

/-- Every finite set `X ⊆ ℕ` admits an optimal Partition subset `X*_p`. -/
theorem exists_isOptPartition (X : Finset ℕ) : ∃ Xp, IsOptPartition X Xp := by
  have hne : (X.powerset.filter fun Z ↦ 2 * setSum Z ≤ setSum X).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset X), by simp⟩⟩
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_mem_eq_sup _ hne setSum
  refine ⟨Z, isOptPartition_iff_eq_optPartitionSum.mpr
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1, ?_⟩⟩
  rw [optPartitionSum, hmax]

theorem IsOptPartition.setSum_le_complement {X Xp : Finset ℕ} (h : IsOptPartition X Xp) :
    setSum Xp ≤ setSum (partComplement X Xp) := by
  have hsum := setSum_add_partComplement h.subset
  have h2 := h.two_mul_le
  omega

/-- For any `Z ⊆ X`, an optimal Partition minimizes `Σ(X̄*_p) - Σ(X*_p)` (`main.tex:405–406`). -/
theorem IsOptPartition.diff_le_abs_diff {X Xp Z : Finset ℕ}
    (h : IsOptPartition X Xp) (hZ : Z ⊆ X) :
    (setSum (partComplement X Xp) : ℝ) - (setSum Xp : ℝ) ≤
      |(setSum (X \ Z) : ℝ) - (setSum Z : ℝ)| := by
  have hsumP := setSum_add_partComplement h.subset
  have hsumZ := setSum_sdiff_add_subset hZ
  rcases le_total (setSum Z) (setSum (X \ Z)) with hle | hge
  · have hZ_le : setSum Z ≤ setSum Xp := h.le_of_two_mul_le Z hZ (by omega)
    have hle' : (setSum Z : ℝ) ≤ (setSum (X \ Z) : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle')]
    have h1 : (setSum Xp : ℝ) + (setSum (partComplement X Xp) : ℝ) = (setSum X : ℝ) := by
      exact_mod_cast hsumP
    have h2 : (setSum (X \ Z) : ℝ) + (setSum Z : ℝ) = (setSum X : ℝ) := by
      exact_mod_cast hsumZ
    have h3 : (setSum Z : ℝ) ≤ (setSum Xp : ℝ) := by exact_mod_cast hZ_le
    linarith
  · have hSZ_le : setSum (X \ Z) ≤ setSum Xp :=
      h.le_of_two_mul_le (X \ Z) Finset.sdiff_subset (by omega)
    rw [abs_of_nonpos (by
      have : (setSum (X \ Z) : ℝ) ≤ (setSum Z : ℝ) := by exact_mod_cast hge
      linarith)]
    have h1 : (setSum Xp : ℝ) + (setSum (partComplement X Xp) : ℝ) = (setSum X : ℝ) := by
      exact_mod_cast hsumP
    have h2 : (setSum (X \ Z) : ℝ) + (setSum Z : ℝ) = (setSum X : ℝ) := by
      exact_mod_cast hsumZ
    have h3 : (setSum (X \ Z) : ℝ) ≤ (setSum Xp : ℝ) := by exact_mod_cast hSZ_le
    linarith

/-- Every element `a ∈ X` satisfies `a ≤ Σ(X̄*_p)` (`main.tex:409`). -/
theorem IsOptPartition.mem_le_complement {X Xp : Finset ℕ}
    (h : IsOptPartition X Xp) {a : ℕ} (ha : a ∈ X) :
    a ≤ setSum (partComplement X Xp) := by
  by_cases haP : a ∈ Xp
  · exact (le_setSum_of_mem haP).trans h.setSum_le_complement
  · exact le_setSum_of_mem (Finset.mem_sdiff.mpr ⟨ha, haP⟩)

/-- Definition 2 (Approximate `Partition`, `main.tex:219–222`): `Xp ⊆ X` satisfies
`(1 - ε') · Σ(X*_p) ≤ Σ(Xp) ≤ Σ(X*_p)`. -/
structure IsApproxPartition (ε' : ℝ) (X Xp : Finset ℕ) : Prop where
  /-- `Xp` is a subset of `X`. -/
  subset : Xp ⊆ X
  /-- `(1 - ε') · Σ(X*_p) ≤ Σ(Xp)`. -/
  approx_lower : (1 - ε') * (optPartitionSum X : ℝ) ≤ (setSum Xp : ℝ)
  /-- `Σ(Xp) ≤ Σ(X*_p)`. -/
  le_opt : setSum Xp ≤ optPartitionSum X

theorem isApproxPartition_iff {ε' : ℝ} {X Xp : Finset ℕ} :
    IsApproxPartition ε' X Xp ↔
      Xp ⊆ X ∧ (1 - ε') * (optPartitionSum X : ℝ) ≤ (setSum Xp : ℝ) ∧
        setSum Xp ≤ optPartitionSum X :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem IsOptPartition.isApproxPartition {X Xp : Finset ℕ} (h : IsOptPartition X Xp)
    {ε' : ℝ} (hε' : 0 ≤ ε') : IsApproxPartition ε' X Xp := by
  refine ⟨h.subset, ?_, h.setSum_eq.le⟩
  rw [h.setSum_eq]
  have h0 : (0 : ℝ) ≤ (optPartitionSum X : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem IsApproxPartition.setSum_le_complement {ε' : ℝ} {X Xp : Finset ℕ}
    (h : IsApproxPartition ε' X Xp) :
    setSum Xp ≤ setSum (partComplement X Xp) := by
  have hsum := setSum_add_partComplement h.subset
  have h2 := two_mul_optPartitionSum_le X
  have hle := h.le_opt
  omega

/-- Complement sum bounds for an approximate Partition solution (`main.tex:408`):
`Σ(X̄*_p) ≤ Σ(X̄_p) ≤ Σ(X̄*_p) + ε' · Σ(X*_p) ≤ (1 + ε') · Σ(X̄*_p)`. -/
theorem IsApproxPartition.complement_bounds {ε' : ℝ} (hε' : 0 ≤ ε')
    {X Xp XpOpt : Finset ℕ} (hApx : IsApproxPartition ε' X Xp)
    (hOpt : IsOptPartition X XpOpt) :
    (setSum (partComplement X XpOpt) : ℝ) ≤ (setSum (partComplement X Xp) : ℝ) ∧
      (setSum (partComplement X Xp) : ℝ) ≤
        (setSum (partComplement X XpOpt) : ℝ) + ε' * (setSum XpOpt : ℝ) ∧
      (setSum (partComplement X XpOpt) : ℝ) + ε' * (setSum XpOpt : ℝ) ≤
        (1 + ε') * (setSum (partComplement X XpOpt) : ℝ) := by
  have hEq : setSum XpOpt = optPartitionSum X := hOpt.setSum_eq
  have hsumP : (setSum Xp : ℝ) + (setSum (partComplement X Xp) : ℝ) = (setSum X : ℝ) := by
    exact_mod_cast setSum_add_partComplement hApx.subset
  have hsumO :
      (setSum XpOpt : ℝ) + (setSum (partComplement X XpOpt) : ℝ) = (setSum X : ℝ) := by
    exact_mod_cast setSum_add_partComplement hOpt.subset
  have hle : (setSum Xp : ℝ) ≤ (setSum XpOpt : ℝ) := by
    rw [hEq]
    exact_mod_cast hApx.le_opt
  have hge : (1 - ε') * (setSum XpOpt : ℝ) ≤ (setSum Xp : ℝ) := by
    rw [hEq]
    exact hApx.approx_lower
  have hOptLe : (setSum XpOpt : ℝ) ≤ (setSum (partComplement X XpOpt) : ℝ) := by
    exact_mod_cast hOpt.setSum_le_complement
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-- Every element `a ∈ X` satisfies `a ≤ Σ(X̄_p)` for any approximate Partition `Xp`
(`main.tex:427`). -/
theorem IsApproxPartition.mem_le_complement {ε' : ℝ} {X Xp : Finset ℕ}
    (h : IsApproxPartition ε' X Xp) {a : ℕ} (ha : a ∈ X) :
    a ≤ setSum (partComplement X Xp) := by
  by_cases haP : a ∈ Xp
  · exact (le_setSum_of_mem haP).trans h.setSum_le_complement
  · exact le_setSum_of_mem (Finset.mem_sdiff.mpr ⟨ha, haP⟩)

/-! ### Reduced Partition Error Margin `ε' = ε / (2 + ε)` (`main.tex:332, 607–616`) -/

/-- The canonical choice `ε' = ε / (2 + ε)` satisfying `(1 + ε') / (1 - ε') = 1 + ε`
(`main.tex:607–612`). -/
noncomputable def epsPrime (ε : ℝ) : ℝ :=
  ε / (2 + ε)

theorem epsPrime_pos {ε : ℝ} (hε : 0 < ε) : 0 < epsPrime ε := by
  unfold epsPrime
  positivity

theorem epsPrime_lt_one {ε : ℝ} (hε : 0 < ε) : epsPrime ε < 1 := by
  unfold epsPrime
  rw [div_lt_one (by linarith)]
  linarith

theorem epsPrime_le_self {ε : ℝ} (hε : 0 ≤ ε) : epsPrime ε ≤ ε := by
  unfold epsPrime
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem one_add_div_one_sub_epsPrime {ε : ℝ} (hε : 0 < ε) :
    (1 + epsPrime ε) / (1 - epsPrime ε) = 1 + ε := by
  unfold epsPrime
  have h2 : (2 : ℝ) + ε ≠ 0 := by linarith
  field_simp [h2]
  ring

/-- Characterization `(1 + ε') / (1 - ε') ≤ 1 + ε ↔ ε' ≤ ε / (2 + ε)` (`main.tex:607`). -/
theorem one_add_div_one_sub_le_iff {ε ε' : ℝ} (hε : 0 < ε) (hε' : ε' < 1) :
    (1 + ε') / (1 - ε') ≤ 1 + ε ↔ ε' ≤ epsPrime ε := by
  unfold epsPrime
  have h1 : 0 < 1 - ε' := by linarith
  have h2 : 0 < 2 + ε := by linarith
  rw [div_le_iff₀ h1, le_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- Reciprocal identity `1 / ε' = 2 / ε + 1` (`main.tex:613–614`). -/
theorem one_div_epsPrime {ε : ℝ} (hε : 0 < ε) :
    1 / epsPrime ε = 2 / ε + 1 := by
  unfold epsPrime
  have hne : ε ≠ 0 := hε.ne'
  have h2 : (2 : ℝ) + ε ≠ 0 := by linarith
  field_simp [hne, h2]

theorem one_div_epsPrime_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 / epsPrime ε ≤ 3 / ε := by
  rw [one_div_epsPrime hε0]
  have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have h3 : (3 : ℝ) / ε = 2 / ε + 1 / ε := by ring
  linarith

end Papers.arxiv_2201_04165
