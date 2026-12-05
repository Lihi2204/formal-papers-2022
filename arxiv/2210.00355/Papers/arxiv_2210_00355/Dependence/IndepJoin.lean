module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00355.Dependence.MaximalCorr

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.Independence.Integration

/-!
# Independent Joins of Sub-$\sigma$-Algebras for $\beta$- and $\rho$-Dependence

Establishes independent-join subadditivity for `betaDep` and the Csáki–Fischer supremum equality
for `rhoDep`: two-factor joins, finite families (`Finset`), and arbitrary (including countably
infinite) families via set-ring approximation and $L^2$-density, proved in Lean with standard
axioms.

## Main declarations

- `betaDep_sup_le_add`, `betaDep_iSup_finset_le_sum`, `betaDep_iSup_le_tsum_ennreal`,
  `betaDep_iSup_le_tsum`: two-factor, finite, and general independent-join subadditivity for
  `betaDep`.
- `rhoDep_sup_eq_max`, `rhoDep_iSup_finset_eq`, `rhoDep_iSup_finset_eq_sup'`,
  `rhoDep_iSup_eq_iSup`: two-factor, finite, and general Csáki–Fischer supremum identities.
- `alphaDep_le_alphaDep_iSup`, `betaDep_le_betaDep_iSup`, `rhoDep_le_rhoDep_iSup`: factor-to-join
  monotonicity bounds.

## Source correspondence

Corresponds to `main.tex`: Section 2 Lemma and Section 3 Step R(2) monotonicity
(`alphaDep_le_alphaDep_iSup`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal symmDiff Function

namespace Papers.arxiv_2210_00355

/-! ### 1. Private Helpers: Partition Sums, Disjointification, Set Rings, and $L^2$ Density -/

section Helpers

private lemma memLp_ind1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {S : Set Ω} (hS : MeasurableSet S) : MemLp (S.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
  memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr (measure_ne_top P S))

private lemma measurable_ind1 {Ω : Type*} (m : MeasurableSpace Ω) {S : Set Ω}
    (hS : MeasurableSet[m] S) : Measurable[m] (S.indicator (fun _ ↦ (1 : ℝ))) := by
  let _ := m; exact measurable_const.indicator hS

private lemma measurableSet_inter_sup {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} {S₁ S₂ : Set Ω}
    (h₁ : MeasurableSet[m₁] S₁) (h₂ : MeasurableSet[m₂] S₂) : MeasurableSet[m₁ ⊔ m₂] (S₁ ∩ S₂) := by
  let _ := m₁ ⊔ m₂
  exact (le_sup_left (a := m₁) (b := m₂) _ h₁).inter (le_sup_right (a := m₁) (b := m₂) _ h₂)

private lemma sum_measureReal_partition {Ω : Type*} {mA : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : mA ≤ mΩ)
    {k : ℕ} {A : Fin k → Set Ω} (hA : IsFiniteMeasurablePartition mA A) :
    ∑ i : Fin k, P.real (A i) = 1 := by
  rw [← MeasureTheory.measureReal_iUnion_fintype hA.2.1 (fun i ↦ hm _ (hA.1 i)), hA.2.2,
    probReal_univ]

private lemma sum_measureReal_inter_left {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {I J : ℕ} {A : Fin I → Set Ω} {B : Fin J → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (hB : IsFiniteMeasurablePartition mB B) (i : Fin I) :
    ∑ j : Fin J, P.real (A i ∩ B j) = P.real (A i) := by
  rw [← MeasureTheory.measureReal_iUnion_fintype
      (fun _ _ hj ↦ (hB.2.1 hj).mono Set.inter_subset_right Set.inter_subset_right)
      (fun j ↦ (hmA _ (hA.1 i)).inter (hmB _ (hB.1 j))), ← Set.inter_iUnion, hB.2.2, Set.inter_univ]

private lemma sum_measureReal_inter_partition {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {I J : ℕ} {A : Fin I → Set Ω} {B : Fin J → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (hB : IsFiniteMeasurablePartition mB B) :
    ∑ i : Fin I, ∑ j : Fin J, P.real (A i ∩ B j) = 1 := by
  simp_rw [sum_measureReal_inter_left hmA hmB hA hB]; exact sum_measureReal_partition hmA hA

private lemma sum_indicator_partition {Ω : Type*} {k : ℕ} {A : Fin k → Set Ω}
    (hdisj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = Set.univ) (ω : Ω) :
    ∑ i : Fin k, (A i).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
  rcases Set.mem_iUnion.mp (hcov ▸ Set.mem_univ ω) with ⟨i₀, hi₀⟩
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro i _ hi_ne; simp [show ω ∉ A i from fun hi ↦ Set.disjoint_left.mp (hdisj hi_ne) hi hi₀]
  · intro h; exact False.elim (h (Finset.mem_univ i₀))

private lemma pairwiseDisjoint_inter_partition {Ω ι₁ ι₂ : Type*} {A : ι₁ → Set Ω} {C : ι₂ → Set Ω}
    (hA : Pairwise (Disjoint on A)) (hC : Pairwise (Disjoint on C)) :
    Pairwise (Disjoint on fun p : ι₁ × ι₂ ↦ A p.1 ∩ C p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne; rcases ne_or_eq u₁ u₂ with hu | rfl
  · exact (hA hu).mono Set.inter_subset_left Set.inter_subset_left
  · exact (hC fun h ↦ hne (Prod.ext rfl h)).mono Set.inter_subset_right Set.inter_subset_right

private noncomputable def disjointify {α : Type*} {I : ℕ} (S : Fin I → Set α) (i : Fin I) : Set α :=
  if i.1 + 1 < I then S i \ ⋃ (k : Fin I) (_ : k < i), S k else (⋃ (k : Fin I) (_ : k < i), S k)ᶜ

private lemma measurableSet_disjointify {α : Type*} (m : MeasurableSpace α) {I : ℕ}
    {S : Fin I → Set α} (hS : ∀ k, MeasurableSet[m] (S k)) (i : Fin I) :
    MeasurableSet[m] (disjointify S i) := by
  dsimp [disjointify]
  split_ifs <;> [exact (hS i).diff (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hS _);
    exact (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hS _).compl]

private lemma pairwise_disjoint_disjointify {α : Type*} {I : ℕ} (S : Fin I → Set α) :
    Pairwise (Disjoint on disjointify S) := by
  intro i j hij; wlog hlt : i < j
  · exact (this S hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hi_lt : i.1 + 1 < I := by omega
  rw [Function.onFun, disjointify, disjointify]; split_ifs
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦ hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦ hxj (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)

private lemma iUnion_disjointify {α : Type*} {I : ℕ} (hI : 0 < I) (S : Fin I → Set α) :
    (⋃ i : Fin I, disjointify S i) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; classical
  let s : Finset (Fin I) := Finset.univ.filter (fun k ↦ k.1 + 1 < I ∧ x ∈ S k)
  by_cases hs : s.Nonempty
  · obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image s (fun k : Fin I ↦ k.1) hs
    have hk_filt := (Finset.mem_filter.mp hk_mem).2; refine ⟨k, ?_⟩; rw [disjointify]
    split_ifs with h_if
    · refine ⟨hk_filt.2, ?_⟩; simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j hj_lt hj_mem ↦ absurd (hk_min j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, by omega, hj_mem⟩)) (not_le_of_gt hj_lt)
    · exact absurd hk_filt.1 h_if
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hs
    let last : Fin I := ⟨I - 1, Nat.sub_lt hI Nat.one_pos⟩; refine ⟨last, ?_⟩; rw [disjointify]
    split_ifs with h_if
    · exfalso; dsimp [last] at h_if; omega
    · simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j hj_lt hj_mem ↦ hs (Finset.mem_univ j) ⟨by dsimp [last] at hj_lt; omega, hj_mem⟩

private lemma disjointify_eq_of_partition {α : Type*} {I : ℕ} {A : Fin I → Set α}
    (hdisj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = Set.univ) (i : Fin I) :
    disjointify A i = A i := by
  dsimp [disjointify]; split_ifs <;> ext x
  · simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and,
      and_iff_left_iff_imp]
    exact fun hx k hk hx' ↦ Set.disjoint_left.mp (hdisj hk.ne) hx' hx
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    refine ⟨fun hnot ↦ ?_, fun hxi k hk hxk ↦ Set.disjoint_left.mp (hdisj hk.ne) hxk hxi⟩
    rcases Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x) with ⟨k, hk⟩
    by_cases hki : k = i; · exact hki ▸ hk
    · exact False.elim (hnot k (lt_of_le_of_ne (by omega) hki) hk)

private lemma disjointify_symmDiff_subset {α : Type*} {I : ℕ} {A U : Fin I → Set α}
    (hdisj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = Set.univ) (i : Fin I) :
    disjointify U i ∆ A i ⊆ ⋃ k : Fin I, U k ∆ A k := by
  intro x hx; by_contra hnot
  have hagree : ∀ k : Fin I, (x ∈ U k ↔ x ∈ A k) := fun k ↦ by
    have hk : x ∉ U k ∆ A k := fun h ↦ hnot (Set.mem_iUnion.mpr ⟨k, h⟩)
    by_cases hxU : x ∈ U k <;> by_cases hxA : x ∈ A k <;> simp_all [Set.mem_symmDiff]
  have hmem_iff : x ∈ disjointify U i ↔ x ∈ disjointify A i := by
    dsimp [disjointify]
    split_ifs <;> simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, hagree]
  rw [disjointify_eq_of_partition hdisj hcov i] at hmem_iff; simp only [Set.mem_symmDiff] at hx
  exact hx.elim (fun h ↦ h.2 (hmem_iff.mp h.1)) (fun h ↦ h.2 (hmem_iff.mpr h.1))

private lemma disjointify_biUnion_partition {Ω α : Type*} {I : ℕ} {cell : α → Set Ω}
    (hdisj : Pairwise (Disjoint on cell)) (hcov : (⋃ p, cell p) = Set.univ)
    (T : Fin I → Set α) (i : Fin I) :
    disjointify (fun k ↦ ⋃ p ∈ T k, cell p) i = ⋃ p ∈ disjointify T i, cell p := by
  ext ω; rcases Set.mem_iUnion.mp (hcov ▸ Set.mem_univ ω) with ⟨p₀, hp₀⟩
  have hmem : ∀ S : Set α, (ω ∈ ⋃ p ∈ S, cell p) ↔ p₀ ∈ S := fun S ↦ by
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨p, hpS, hpω⟩ ↦ ?_, fun hp₀S ↦ ⟨p₀, hp₀S, hp₀⟩⟩
    by_contra hpne; have hpp : p₀ = p := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hp₀ hpω
    exact hpne (hpp ▸ hpS)
  rw [hmem (disjointify T i)]; dsimp [disjointify]
  split_ifs <;> simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, hmem]

private def boolAtom {Ω : Type*} {M : ℕ} (S : Fin M → Set Ω) (b : Fin M → Bool) : Set Ω :=
  ⋂ k : Fin M, if b k then S k else (S k)ᶜ

private lemma exists_finPartition_of_finFamily {Ω : Type*} (m : MeasurableSpace Ω) {M : ℕ}
    (S : Fin M → Set Ω) (hS : ∀ k, MeasurableSet[m] (S k)) :
    ∃ (K : ℕ) (_ : 0 < K) (A : Fin K → Set Ω), IsFiniteMeasurablePartition m A ∧
      ∀ k : Fin M, ∃ T : Finset (Fin K), S k = ⋃ u ∈ T, A u := by
  classical
  let K := Fintype.card (Fin M → Bool); let e := (Fintype.equivFin (Fin M → Bool)).symm
  let A : Fin K → Set Ω := fun u ↦ boolAtom S (e u)
  have hAm : ∀ b, MeasurableSet[m] (boolAtom S b) := fun b ↦
    MeasurableSet.iInter fun k ↦ by cases b k <;> [exact (hS k).compl; exact hS k]
  have hAdisj : Pairwise (Disjoint on boolAtom S) := fun b₁ b₂ hne ↦ by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne; refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ ?_
    have h1 := Set.mem_iInter.mp hω₁ k; have h2 := Set.mem_iInter.mp hω₂ k
    cases hb1 : b₁ k <;> cases hb2 : b₂ k <;> simp_all
  have hAcov : (⋃ b : Fin M → Bool, boolAtom S b) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨fun k ↦ decide (ω ∈ S k),
      Set.mem_iInter.mpr fun k ↦ by by_cases h : ω ∈ S k <;> simp [h]⟩
  refine ⟨K, Fintype.card_pos, A, ⟨fun u ↦ hAm (e u),
    fun _ _ hu ↦ hAdisj (e.injective.ne hu), ?_⟩, fun k ↦ ?_⟩
  · rw [← hAcov]; ext ω; simp only [Set.mem_iUnion, A]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e u, hu⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩⟩
  · refine ⟨Finset.univ.filter (fun u ↦ (e u) k = true), ?_⟩
    have hSk : S k = ⋃ (b : Fin M → Bool) (_ : b k = true), boolAtom S b := by
      ext ω; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun hω ↦ ⟨fun j ↦ decide (ω ∈ S j), by simp [hω],
          Set.mem_iInter.mpr fun j ↦ by by_cases hj : ω ∈ S j <;> simp [hj]⟩,
        fun ⟨b, hbk, hωb⟩ ↦ by simpa [hbk] using Set.mem_iInter.mp hωb k⟩
    rw [hSk]; ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨b, hb, hω⟩ ↦ ⟨e.symm b, by simpa using hb, by simpa [A] using hω⟩,
      fun ⟨u, hu, hω⟩ ↦ ⟨e u, hu, hω⟩⟩

private def rectSemiring {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) : Set (Set Ω) :=
  {E : Set Ω | ∃ S₁ S₂ : Set Ω, MeasurableSet[m₁] S₁ ∧ MeasurableSet[m₂] S₂ ∧ E = S₁ ∩ S₂}

private lemma isSetSemiring_rectSemiring {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    MeasureTheory.IsSetSemiring (rectSemiring m₁ m₂) where
  empty_mem := ⟨∅, ∅, @MeasurableSet.empty _ m₁, @MeasurableSet.empty _ m₂,
    (Set.empty_inter _).symm⟩
  inter_mem := by
    rintro _ ⟨S₁, S₂, hS₁, hS₂, rfl⟩ _ ⟨T₁, T₂, hT₁, hT₂, rfl⟩
    exact ⟨S₁ ∩ T₁, S₂ ∩ T₂, @MeasurableSet.inter _ m₁ _ _ hS₁ hT₁,
      @MeasurableSet.inter _ m₂ _ _ hS₂ hT₂, by ext ω; simp only [Set.mem_inter_iff]; tauto⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨S₁, S₂, hS₁, hS₂, rfl⟩ _ ⟨T₁, T₂, hT₁, hT₂, rfl⟩
    refine ⟨{(S₁ \ T₁) ∩ S₂, (S₁ ∩ T₁) ∩ (S₂ \ T₂)}, ?_, ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨⟨S₁ \ T₁, S₂, @MeasurableSet.diff _ m₁ _ _ hS₁ hT₁, hS₂, rfl⟩, ⟨S₁ ∩ T₁, S₂ \ T₂,
        @MeasurableSet.inter _ m₁ _ _ hS₁ hT₁, @MeasurableSet.diff _ m₂ _ _ hS₂ hT₂, rfl⟩⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 h2.1.2 |
          exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2
    · ext ω; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_sUnion, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_, fun ⟨_, hmem, hω⟩ ↦ ?_⟩
      · by_cases hT : ω ∈ T₁
        · exact ⟨_, Or.inr rfl, ⟨h1, hT⟩, h2, fun hT2 ↦ hnot ⟨hT, hT2⟩⟩
        · exact ⟨_, Or.inl rfl, ⟨h1, hT⟩, h2⟩
      · exact hmem.elim (fun h ↦ by subst h; exact ⟨⟨hω.1.1, hω.2⟩, fun p ↦ hω.1.2 p.1⟩)
          (fun h ↦ by subst h; exact ⟨⟨hω.1.1, hω.2.1⟩, fun p ↦ hω.2.2 p.2⟩)

private def rectRing {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) : Set (Set Ω) :=
  supClosure (rectSemiring m₁ m₂)

private lemma isSetRing_rectRing {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    MeasureTheory.IsSetRing (rectRing m₁ m₂) :=
  (isSetSemiring_rectSemiring m₁ m₂).isSetRing_supClosure

private lemma univ_mem_rectRing {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    Set.univ ∈ rectRing m₁ m₂ :=
  subset_supClosure ⟨Set.univ, Set.univ, @MeasurableSet.univ _ m₁, @MeasurableSet.univ _ m₂,
    (Set.univ_inter _).symm⟩

private lemma sup'_finset_eq_biUnion {Ω : Type*} (t : Finset (Set Ω)) (ht : t.Nonempty) :
    t.sup' ht id = ⋃ r ∈ t, r := by
  ext ω; rw [Finset.sup'_eq_sup]; induction t using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ht)
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · simp only [Finset.sup_insert, id_eq, Set.mem_union, ih hs, Set.mem_iUnion, exists_prop]
      exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Finset.mem_insert_self _ _, ha⟩)
        (fun ⟨r, hr, hω⟩ ↦ ⟨r, Finset.mem_insert_of_mem hr, hω⟩),
        fun ⟨r, hr, hω⟩ ↦ (Finset.mem_insert.mp hr).elim (fun h ↦ Or.inl (h ▸ hω))
          (fun h ↦ Or.inr ⟨r, h, hω⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp

private lemma generateFrom_rectRing {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom (rectRing m₁ m₂) := by
  refine le_antisymm (sup_le
    (fun S₁ hS₁ ↦ MeasurableSpace.measurableSet_generateFrom
      (subset_supClosure ⟨S₁, Set.univ, hS₁, @MeasurableSet.univ _ m₂, (Set.inter_univ _).symm⟩))
    (fun S₂ hS₂ ↦ MeasurableSpace.measurableSet_generateFrom
      (subset_supClosure ⟨Set.univ, S₂, @MeasurableSet.univ _ m₁, hS₂, (Set.univ_inter _).symm⟩)))
    (MeasurableSpace.generateFrom_le ?_)
  rintro E ⟨t, ht, hts, rfl⟩; rw [sup'_finset_eq_biUnion t ht]
  refine MeasurableSet.biUnion t.countable_toSet fun r hr ↦ ?_
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := hts hr; exact measurableSet_inter_sup hS₁ hS₂

private lemma exists_partition_repr_of_mem_rectRing {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω)
    {I : ℕ} {E : Fin I → Set Ω} (hE : ∀ i, E i ∈ rectRing m₁ m₂) :
    ∃ (K₁ K₂ : ℕ) (_ : 0 < K₁) (_ : 0 < K₂) (A : Fin K₁ → Set Ω) (C : Fin K₂ → Set Ω),
      IsFiniteMeasurablePartition m₁ A ∧ IsFiniteMeasurablePartition m₂ C ∧
        ∃ T : Fin I → Finset (Fin K₁ × Fin K₂), ∀ i, E i = ⋃ p ∈ T i, (A p.1 ∩ C p.2) := by
  classical
  choose t ht ht_sub ht_eq using fun i : Fin I ↦ (hE i : ∃ t : Finset (Set Ω), ∃ ht : t.Nonempty,
    (t : Set (Set Ω)) ⊆ rectSemiring m₁ m₂ ∧ t.sup' ht id = E i)
  let allRects : Finset (Set Ω) := Finset.univ.biUnion t
  let M := allRects.card; let eR : Fin M ≃ allRects := allRects.equivFin.symm
  have hRect : ∀ k : Fin M, ∃ S₁ S₂ : Set Ω,
      MeasurableSet[m₁] S₁ ∧ MeasurableSet[m₂] S₂ ∧ (eR k).1 = S₁ ∩ S₂ := fun k ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (eR k).2; exact ht_sub i hi
  choose S₁ S₂ hS₁ hS₂ hS_eq using hRect
  obtain ⟨K₁, hK₁, A, hA, hA_repr⟩ := exists_finPartition_of_finFamily m₁ S₁ hS₁
  obtain ⟨K₂, hK₂, C, hC, hC_repr⟩ := exists_finPartition_of_finFamily m₂ S₂ hS₂
  choose U₁ hU₁ using hA_repr; choose U₂ hU₂ using hC_repr
  refine ⟨K₁, K₂, hK₁, hK₂, A, C, hA, hC, fun i ↦ (Finset.univ.filter fun k : Fin M ↦
    (eR k).1 ∈ t i).biUnion fun k ↦ U₁ k ×ˢ U₂ k, fun i ↦ ?_⟩
  rw [← ht_eq i, sup'_finset_eq_biUnion (t i) (ht i)]; ext ω
  simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product, Set.mem_inter_iff, exists_prop]
  refine ⟨fun ⟨r, hr, hωr⟩ ↦ ?_, fun ⟨⟨u, v⟩, ⟨k, hk, hu, hv⟩, hωu, hωv⟩ ↦ ?_⟩
  · let k := eR.symm ⟨r, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hr⟩⟩
    have hkr : (eR k).1 = r := by simp [k]
    rw [← hkr, hS_eq k] at hωr
    obtain ⟨u, hu, hωu⟩ := Set.mem_iUnion₂.mp (hU₁ k ▸ hωr.1)
    obtain ⟨v, hv, hωv⟩ := Set.mem_iUnion₂.mp (hU₂ k ▸ hωr.2)
    exact ⟨(u, v), ⟨k, hkr.symm ▸ hr, hu, hv⟩, hωu, hωv⟩
  · refine ⟨(eR k).1, hk, ?_⟩; rw [hS_eq k]
    exact ⟨hU₁ k ▸ Set.mem_iUnion₂.mpr ⟨u, hu, hωu⟩, hU₂ k ▸ Set.mem_iUnion₂.mpr ⟨v, hv, hωv⟩⟩

private lemma exists_disjoint_partition_repr_of_mem_rectRing {Ω : Type*}
    (m₁ m₂ : MeasurableSpace Ω) {I : ℕ} (hI : 0 < I) {E : Fin I → Set Ω}
    (hE : ∀ i, E i ∈ rectRing m₁ m₂) :
    ∃ (K₁ K₂ : ℕ) (_ : 0 < K₁) (_ : 0 < K₂) (A : Fin K₁ → Set Ω) (C : Fin K₂ → Set Ω),
      IsFiniteMeasurablePartition m₁ A ∧ IsFiniteMeasurablePartition m₂ C ∧
        ∃ R : Fin I → Finset (Fin K₁ × Fin K₂), Pairwise (Disjoint on R) ∧
          Finset.univ.biUnion R = Finset.univ ∧
          ∀ i, disjointify E i = ⋃ p ∈ R i, (A p.1 ∩ C p.2) := by
  classical
  obtain ⟨K₁, K₂, hK₁, hK₂, A, C, hA, hC, T, hT⟩ := exists_partition_repr_of_mem_rectRing m₁ m₂ hE
  let cell : Fin K₁ × Fin K₂ → Set Ω := fun p ↦ A p.1 ∩ C p.2
  have hcell_cov : (⋃ p : Fin K₁ × Fin K₂, cell p) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hA.2.2 ▸ Set.mem_univ ω)
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hC.2.2 ▸ Set.mem_univ ω); exact ⟨(u, v), hu, hv⟩
  let Tset : Fin I → Set (Fin K₁ × Fin K₂) := fun i ↦ (T i : Set (Fin K₁ × Fin K₂))
  let R : Fin I → Finset (Fin K₁ × Fin K₂) := fun i ↦ Finset.univ.filter (· ∈ disjointify Tset i)
  refine ⟨K₁, K₂, hK₁, hK₂, A, C, hA, hC, R, fun i₁ i₂ hne ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2; rw [Finset.mem_filter] at hp1 hp2
    exact Set.disjoint_left.mp (pairwise_disjoint_disjointify Tset hne) hp1.2 hp2.2
  · ext p; dsimp [R]; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
      iff_true]; exact Set.mem_iUnion.mp (iUnion_disjointify hI Tset ▸ Set.mem_univ p)
  · rw [show E = fun k ↦ ⋃ p ∈ Tset k, cell p from funext hT,
      disjointify_biUnion_partition (pairwiseDisjoint_inter_partition hA.2.1 hC.2.1)
        hcell_cov Tset i]; ext ω; simp [R]

private def finsetUnionRing {Ω ι : Type*} (m : ι → MeasurableSpace Ω) : Set (Set Ω) :=
  ⋃ s : Finset ι, {E : Set Ω | MeasurableSet[⨆ i ∈ s, m i] E}

private lemma finsetUnionRing_bin {Ω ι : Type*} (m : ι → MeasurableSpace Ω)
    {op : Set Ω → Set Ω → Set Ω} (hop : ∀ (m₀ : MeasurableSpace Ω) {A B : Set Ω},
      MeasurableSet[m₀] A → MeasurableSet[m₀] B → MeasurableSet[m₀] (op A B))
    {A B : Set Ω} (hA : A ∈ finsetUnionRing m) (hB : B ∈ finsetUnionRing m) :
    op A B ∈ finsetUnionRing m := by
  classical
  rcases Set.mem_iUnion.mp hA with ⟨s₁, hs₁⟩; rcases Set.mem_iUnion.mp hB with ⟨s₂, hs₂⟩
  exact Set.mem_iUnion.mpr ⟨s₁ ∪ s₂, hop (⨆ i ∈ s₁ ∪ s₂, m i)
    ((iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j (_ : j ∈ s₁ ∪ s₂) ↦ m j) i
      (Finset.mem_union_left s₂ hi)) A hs₁)
    ((iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j (_ : j ∈ s₁ ∪ s₂) ↦ m j) i
      (Finset.mem_union_right s₁ hi)) B hs₂)⟩

private lemma isSetRing_finsetUnionRing {Ω ι : Type*} (m : ι → MeasurableSpace Ω) :
    MeasureTheory.IsSetRing (finsetUnionRing m) where
  empty_mem := Set.mem_iUnion.mpr ⟨∅, @MeasurableSet.empty _ (⨆ i ∈ (∅ : Finset ι), m i)⟩
  union_mem := fun _ _ ↦ finsetUnionRing_bin m fun m₀ ↦ @MeasurableSet.union _ m₀
  sdiff_mem := fun _ _ ↦ finsetUnionRing_bin m fun m₀ ↦ @MeasurableSet.diff _ m₀

private lemma univ_mem_finsetUnionRing {Ω ι : Type*} (m : ι → MeasurableSpace Ω) :
    Set.univ ∈ finsetUnionRing m :=
  Set.mem_iUnion.mpr ⟨∅, @MeasurableSet.univ _ (⨆ i ∈ (∅ : Finset ι), m i)⟩

private lemma generateFrom_finsetUnionRing {Ω ι : Type*} (m : ι → MeasurableSpace Ω) :
    (⨆ i, m i) = MeasurableSpace.generateFrom (finsetUnionRing m) := by
  refine le_antisymm (iSup_le fun j E hE ↦ MeasurableSpace.measurableSet_generateFrom
      (Set.mem_iUnion.mpr ⟨{j}, (le_iSup₂ (f := fun i (_ : i ∈ ({j} : Finset ι)) ↦ m i) j
        (Finset.mem_singleton_self j)) E hE⟩))
    (MeasurableSpace.generateFrom_le fun E hE ↦ ?_)
  rcases Set.mem_iUnion.mp hE with ⟨s, hs⟩; exact (iSup₂_le fun i _ ↦ le_iSup m i) E hs

private lemma abs_measureReal_sub_le_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (X Y : Set Ω) :
    |P.real X - P.real Y| ≤ P.real (X ∆ Y) := by
  classical
  have h1 := (measureReal_mono (fun ω hω ↦ if hy : ω ∈ Y then Or.inl hy else Or.inr (Or.inl
    ⟨hω, hy⟩)) (measure_ne_top P _)).trans (measureReal_union_le Y (X ∆ Y))
  have h2 := (measureReal_mono (fun ω hω ↦ if hx : ω ∈ X then Or.inl hx else Or.inr (Or.inr
    ⟨hω, hx⟩)) (measure_ne_top P _)).trans (measureReal_union_le X (X ∆ Y))
  rw [abs_sub_le_iff]; constructor <;> linarith

private lemma abs_betaSum_sub_le {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I J : ℕ} {U U0 : Fin I → Set Ω} {V V0 : Fin J → Set Ω}
    (hU : IsFiniteMeasurablePartition mA U) (hV : IsFiniteMeasurablePartition mB V)
    {δ : ℝ} (hδU : ∀ i, P.real (U0 i ∆ U i) ≤ δ) (hδV : ∀ j, P.real (V0 j ∆ V j) ≤ δ) :
    (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
        |P.real (U i ∩ V j) - P.real (U i) * P.real (V j)| ≤
      (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
        |P.real (disjointify U0 i ∩ disjointify V0 j) -
          P.real (disjointify U0 i) * P.real (disjointify V0 j)| +
        (I : ℝ) * (J : ℝ) * ((I : ℝ) + (J : ℝ)) * δ := by
  let U' := disjointify U0; let V' := disjointify V0
  have hU'_diff (i : Fin I) : P.real (U i ∆ U' i) ≤ (I : ℝ) * δ := by
    rw [symmDiff_comm]
    exact ((measureReal_mono (disjointify_symmDiff_subset hU.2.1 hU.2.2 i)).trans
      (measureReal_iUnion_fintype_le _)).trans ((Finset.sum_le_sum fun k _ ↦ hδU k).trans_eq
        (by simp))
  have hV'_diff (j : Fin J) : P.real (V j ∆ V' j) ≤ (J : ℝ) * δ := by
    rw [symmDiff_comm]
    exact ((measureReal_mono (disjointify_symmDiff_subset hV.2.1 hV.2.2 j)).trans
      (measureReal_iUnion_fintype_le _)).trans ((Finset.sum_le_sum fun k _ ↦ hδV k).trans_eq
        (by simp))
  have hterm (i j) : |P.real (U i ∩ V j) - P.real (U i) * P.real (V j)| -
      |P.real (U' i ∩ V' j) - P.real (U' i) * P.real (V' j)| ≤ 2 * ((I : ℝ) + (J : ℝ)) * δ := by
    have hsym : (U i ∩ V j) ∆ (U' i ∩ V' j) ⊆ (U i ∆ U' i) ∪ (V j ∆ V' j) := fun _ hω ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢; tauto
    have hinter : |P.real (U i ∩ V j) - P.real (U' i ∩ V' j)| ≤ ((I : ℝ) + (J : ℝ)) * δ := by
      linarith [(abs_measureReal_sub_le_symmDiff (P := P) _ _).trans
        ((measureReal_mono hsym).trans (measureReal_union_le _ _)), hU'_diff i, hV'_diff j]
    have hprod : |P.real (U i) * P.real (V j) - P.real (U' i) * P.real (V' j)| ≤
        ((I : ℝ) + (J : ℝ)) * δ := by
      have htri := (congrArg abs (show P.real (U i) * P.real (V j) -
        P.real (U' i) * P.real (V' j) = P.real (U i) * (P.real (V j) - P.real (V' j)) +
          (P.real (U i) - P.real (U' i)) * P.real (V' j) by ring)).le.trans (abs_add_le _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg measureReal_nonneg] at htri
      have hU1 : P.real (U i) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
      have hV1 : P.real (V' j) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
      linarith [hU'_diff i, hV'_diff j, show P.real (U i) * |P.real (V j) - P.real (V' j)| +
        |P.real (U i) - P.real (U' i)| * P.real (V' j) ≤
        1 * P.real (V j ∆ V' j) + P.real (U i ∆ U' i) * 1 from by
          gcongr <;> exact abs_measureReal_sub_le_symmDiff _ _]
    linarith [abs_sub_abs_le_abs_sub (P.real (U i ∩ V j) - P.real (U i) * P.real (V j))
      (P.real (U' i ∩ V' j) - P.real (U' i) * P.real (V' j)),
      (congrArg abs (show (P.real (U i ∩ V j) - P.real (U i) * P.real (V j)) -
        (P.real (U' i ∩ V' j) - P.real (U' i) * P.real (V' j)) =
        (P.real (U i ∩ V j) - P.real (U' i ∩ V' j)) -
        (P.real (U i) * P.real (V j) - P.real (U' i) * P.real (V' j)) by ring)).le.trans
        (abs_sub _ _)]
  have hsum : ∑ i : Fin I, ∑ j : Fin J, |P.real (U i ∩ V j) - P.real (U i) * P.real (V j)| -
      ∑ i : Fin I, ∑ j : Fin J, |P.real (U' i ∩ V' j) - P.real (U' i) * P.real (V' j)| ≤
      2 * (I : ℝ) * (J : ℝ) * ((I : ℝ) + (J : ℝ)) * δ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin I, ((∑ j : Fin J, |P.real (U i ∩ V j) - P.real (U i) * P.real (V j)|) -
          (∑ j : Fin J, |P.real (U' i ∩ V' j) - P.real (U' i) * P.real (V' j)|))
        ≤ ∑ _ : Fin I, ((J : ℝ) * (2 * ((I : ℝ) + (J : ℝ)) * δ)) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact (Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq (by simp)
      _ = 2 * (I : ℝ) * (J : ℝ) * ((I : ℝ) + (J : ℝ)) * δ := by simp; ring
  linarith

private lemma exists_setRing_approx_partition {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {C : Set (Set Ω)} (hC : MeasureTheory.IsSetRing C) (hUniv : Set.univ ∈ C)
    (hgen : m = MeasurableSpace.generateFrom C) {I : ℕ} {U : Fin I → Set Ω}
    (hU : ∀ i, MeasurableSet[m] (U i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U0 : Fin I → Set Ω, (∀ i, U0 i ∈ C) ∧ (∀ i, P.real (U0 i ∆ U i) ≤ δ) := by
  choose U0 hU0C hU0lt using fun i : Fin I ↦
    @MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω m (P.trim hm) _ C
      hC ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr hUniv, by simp⟩
      hgen (U i) (hU i) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨U0, hU0C, fun i ↦ ?_⟩
  have hlt := hU0lt i; rw [trim_measurableSet_eq hm
    ((hgen ▸ MeasurableSpace.measurableSet_generateFrom (hU0C i)).symmDiff (hU i))] at hlt
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le).trans (ENNReal.toReal_ofReal hδ.le).le

private lemma exists_simpleFunc_trim_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : MeasureTheory.SimpleFunc Ω ℝ,
      eLpNorm (f - ⇑s) 2 μ < ENNReal.ofReal δ ∧ MemLp (⇑s) 2 μ :=
  hf.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'

private lemma exists_setRing_linComb_eLpNorm_lt {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {C : Set (Set Ω)} (hC : MeasureTheory.IsSetRing C) (hUniv : Set.univ ∈ C)
    (hgen : m = MeasurableSpace.generateFrom C) {f : Ω → ℝ}
    (hfm : Measurable[m] f) (hfL2 : MemLp f 2 P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (R : Fin N → Set Ω), (∀ k, R k ∈ C) ∧
      MemLp (fun ω ↦ ∑ k : Fin N, c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω) 2 P ∧
      (eLpNorm (f - fun ω ↦ ∑ k : Fin N, c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω)
        2 P).toReal < δ := by
  classical
  have hf_trim : MemLp f 2 (P.trim hm) := by
    unfold MemLp; rw [eLpNorm_trim hm hfm.stronglyMeasurable]; exact hfL2
  obtain ⟨s, hs_lt, hs_L2⟩ :=
    @exists_simpleFunc_trim_lt Ω m (P.trim hm) f hf_trim (δ / 2) (half_pos hδ)
  have hnorm_fs : (eLpNorm (f - ⇑s) 2 P).toReal < δ / 2 := by
    rw [eLpNorm_trim hm (by let _ := m; exact hfm.stronglyMeasurable.sub s.stronglyMeasurable)]
      at hs_lt
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hs_lt).trans_eq
      (ENNReal.toReal_ofReal (half_pos hδ).le)
  let vals := @MeasureTheory.SimpleFunc.range Ω ℝ m s; let N := vals.card
  let e : Fin N ≃ vals := vals.equivFin.symm; let c : Fin N → ℝ := fun k ↦ (e k).1
  let E : Fin N → Set Ω := fun k ↦ s ⁻¹' {c k}
  have hs_eq : ∀ ω, s ω = ∑ k : Fin N, c k * (E k).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    let k₀ : Fin N := e.symm ⟨s ω, @MeasureTheory.SimpleFunc.mem_range_self Ω ℝ m s ω⟩
    rw [Finset.sum_eq_single k₀]
    · simp [E, c, k₀]
    · intro k _ hk_ne; simp [E, show s ω ≠ c k from
        fun h ↦ hk_ne (e.injective (Subtype.ext (by simpa [c, k₀] using h.symm)))]
    · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
  let W : ℝ := ∑ k : Fin N, |c k| + 1
  have hW_pos : 0 < W := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  let η : ℝ := (δ / (2 * (W + 1))) ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos (div_pos hδ (by linarith))
  have hcover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ (P.trim hm) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr hUniv, by simp⟩
  choose R hRC hRlt using fun k : Fin N ↦
    @MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω m (P.trim hm) _ C
      hC hcover hgen (E k) (@MeasureTheory.SimpleFunc.measurableSet_fiber Ω ℝ m s (c k))
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
  let g : Ω → ℝ := fun ω ↦ ∑ k : Fin N, c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hRm (k) : MeasurableSet[m] (R k) :=
    hgen ▸ MeasurableSpace.measurableSet_generateFrom (hRC k)
  have hEm (k) : MeasurableSet[m] (E k) :=
    @MeasureTheory.SimpleFunc.measurableSet_fiber Ω ℝ m s (c k)
  have hterm_le : ∀ k : Fin N, (eLpNorm (fun ω ↦ c k * (E k).indicator (fun _ ↦ (1 : ℝ)) ω -
      c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω) 2 P).toReal ≤ |c k| * (δ / (2 * (W + 1))) :=
    fun k ↦ by
      have hpt : ∀ ω, ‖c k * (E k).indicator (fun _ ↦ (1 : ℝ)) ω -
          c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤
          ‖(R k ∆ E k).indicator (fun _ ↦ |c k|) ω‖ := fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
        by_cases h1 : ω ∈ E k <;> by_cases h2 : ω ∈ R k <;> simp [Set.mem_symmDiff, h1, h2]
      have heLp1 := (eLpNorm_mono_ae (((measurable_const.mul (measurable_const.indicator
        (hm _ (hEm k)))).sub (measurable_const.mul (measurable_const.indicator
        (hm _ (hRm k))))).aestronglyMeasurable) (ae_of_all P hpt)).trans_eq
        (eLpNorm_indicator_const (p := (2 : ℝ≥0∞))
          ((hm _ (hRm k)).symmDiff (hm _ (hEm k))).nullMeasurableSet (by norm_num) (by norm_num))
      have hP_real_lt : P.real (R k ∆ E k) < η :=
        (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (by
          have := hRlt k
          rwa [trim_measurableSet_eq hm ((hRm k).symmDiff (hEm k))] at this)).trans_eq
          (ENNReal.toReal_ofReal hη_pos.le)
      have hrpow_le : (P (R k ∆ E k) ^ ((2 : ℝ)⁻¹)).toReal ≤ δ / (2 * (W + 1)) := by
        rw [← ENNReal.toReal_rpow, ← Measure.real, ← one_div, ← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_sqrt hP_real_lt.le).trans
          (by rw [Real.sqrt_sq (div_pos hδ (by linarith)).le])
      have hto := ENNReal.toReal_mono (by
        rw [ENNReal.toReal_ofNat]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top P _))) heLp1
      simp only [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, abs_abs,
        ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofNat, one_div] at hto
      exact hto.trans (mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _))
  have hnorm_sg : (eLpNorm (⇑s - g) 2 P).toReal < δ / 2 := by
    have hdiff_sg : (⇑s - g) = ∑ k : Fin N, fun ω ↦
        c k * (E k).indicator (fun _ ↦ (1 : ℝ)) ω - c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω :=
      funext fun ω ↦ by simp [g, hs_eq ω, Finset.sum_sub_distrib]
    have hne_top : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        eLpNorm (fun ω ↦ c k * (E k).indicator (fun _ ↦ (1 : ℝ)) ω -
          c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω) 2 P ≠ ⊤ := fun k _ ↦
      ((MemLp.const_mul (memLp_ind1 (hm _ (hEm k))) _).sub
        (MemLp.const_mul (memLp_ind1 (hm _ (hRm k))) _)).eLpNorm_ne_top
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top)
      (hdiff_sg ▸ eLpNorm_sum_le (by norm_num))
    rw [ENNReal.toReal_sum hne_top] at hto
    exact hto.trans_lt ((Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_lt (by
      rw [← Finset.sum_mul]
      exact (mul_lt_mul_of_pos_right (show (∑ k : Fin N, |c k|) < W + 1 by dsimp [W]; linarith)
        (div_pos hδ (by linarith))).trans_eq (by field_simp)))
  have hgL2 : MemLp g 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ MemLp.const_mul (memLp_ind1 (hm _ (hRm k))) _
  refine ⟨N, c, R, hRC, hgL2, ?_⟩
  have htri := eLpNorm_add_le (f := f - ⇑s) (g := ⇑s - g) (p := 2) (μ := P) (by norm_num)
  rw [show (f - ⇑s) + (⇑s - g) = f - g from by ext ω; simp] at htri
  have hs_L2_P : MemLp (⇑s) 2 P := memLp_of_memLp_trim hm hs_L2
  have hfs_ne := (hfL2.sub hs_L2_P).eLpNorm_ne_top; have hsg_ne := (hs_L2_P.sub hgL2).eLpNorm_ne_top
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfs_ne, hsg_ne⟩) htri
  rw [ENNReal.toReal_add hfs_ne hsg_ne] at hto; linarith

private lemma eLpNorm_two_toReal_eq_sqrt_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} (hUL2 : MemLp U 2 P) :
    (eLpNorm U 2 P).toReal = √(∫ ω, U ω ^ 2 ∂P) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hUL2.aestronglyMeasurable,
    show (fun ω ↦ ‖U ω‖ ^ (2 : ℝ≥0∞).toReal) = fun ω ↦ U ω ^ 2 from by
      ext ω; simp [Real.norm_eq_abs, sq_abs], ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]; norm_num

private lemma eLpNorm_two_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} (hUL2 : MemLp U 2 P) :
    (eLpNorm U 2 P).toReal ^ 2 = ∫ ω, U ω ^ 2 ∂P :=
  by rw [eLpNorm_two_toReal_eq_sqrt_sq hUL2, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma eLpNorm_const_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) : (eLpNorm (fun _ : Ω ↦ c) 2 P).toReal = |c| :=
  by rw [eLpNorm_two_toReal_eq_sqrt_sq (memLp_const c), integral_const, probReal_univ, one_smul,
    Real.sqrt_sq_eq_abs]

private lemma abs_integral_mul_le_eLpNorm_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℝ} (hUL2 : MemLp U 2 P) (hVL2 : MemLp V 2 P) :
    |∫ ω, U ω * V ω ∂P| ≤ (eLpNorm U 2 P).toReal * (eLpNorm V 2 P).toReal := by
  have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hUL2) (by simpa using hVL2)
  have habs : |∫ ω, U ω * V ω ∂P| ≤ ∫ ω, ‖U ω‖ * ‖V ω‖ ∂P :=
    (MeasureTheory.abs_integral_le_integral_abs).trans_eq
      (integral_congr_ae (ae_of_all P fun ω ↦ by simp [Real.norm_eq_abs, abs_mul]))
  have heq : ∀ W : Ω → ℝ, MemLp W 2 P →
      (∫ ω, ‖W ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = (eLpNorm W 2 P).toReal := fun W hWL2 ↦ by
    rw [eLpNorm_two_toReal_eq_sqrt_sq hWL2, Real.sqrt_eq_rpow, show (fun ω ↦ ‖W ω‖ ^ (2 : ℝ)) =
      fun ω ↦ W ω ^ 2 from by ext ω; simp [Real.norm_eq_abs, sq_abs]]
  rw [heq U hUL2, heq V hVL2] at hhold; exact habs.trans hhold

private lemma eLpNorm_two_le_add_dist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Yc : Ω → ℝ} (hYL2 : MemLp Y 2 P) (hYcL2 : MemLp Yc 2 P) {δ : ℝ}
    (hdiff : (eLpNorm (Y - Yc) 2 P).toReal < δ) :
    (eLpNorm Yc 2 P).toReal ≤ (eLpNorm Y 2 P).toReal + δ := by
  have htri := eLpNorm_add_le (f := Y) (g := Yc - Y) (p := 2) (μ := P) (by norm_num)
  rw [show Y + (Yc - Y) = Yc from by ext ω; simp,
    show eLpNorm (Yc - Y) 2 P = eLpNorm (Y - Yc) 2 P from by rw [← eLpNorm_neg, neg_sub]] at htri
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hYL2.eLpNorm_ne_top,
    (hYL2.sub hYcL2).eLpNorm_ne_top⟩) htri
  rw [ENNReal.toReal_add hYL2.eLpNorm_ne_top (hYL2.sub hYcL2).eLpNorm_ne_top] at hto; linarith

private lemma abs_integral_mul_le_of_l2_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℝ} (hM : 0 ≤ M) {Y Z : Ω → ℝ} (hYL2 : MemLp Y 2 P)
    (hZL2 : MemLp Z 2 P)
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ Yc Zc : Ω → ℝ, MemLp Yc 2 P ∧ MemLp Zc 2 P ∧
      (eLpNorm (Y - Yc) 2 P).toReal < δ ∧ (eLpNorm (Z - Zc) 2 P).toReal < δ ∧
      |∫ ω, Yc ω * Zc ω ∂P| ≤ M * (eLpNorm Yc 2 P).toReal * (eLpNorm Zc 2 P).toReal) :
    |∫ ω, Y ω * Z ω ∂P| ≤ M * (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := (eLpNorm Z 2 P).toReal + (eLpNorm Y 2 P).toReal +
    M * (eLpNorm Z 2 P).toReal + M * (eLpNorm Y 2 P).toReal + M + 2
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (ε / C); have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨Yc, Zc, hYcL2, hZcL2, hY_diff, hZ_diff, hYcZc⟩ := happrox δ hδ_pos
  have hYc_norm := eLpNorm_two_le_add_dist hYL2 hYcL2 hY_diff
  have hZc_norm := eLpNorm_two_le_add_dist hZL2 hZcL2 hZ_diff
  have hinter : ∫ ω, Y ω * Z ω ∂P - ∫ ω, Yc ω * Zc ω ∂P =
      ∫ ω, (Y - Yc) ω * Z ω ∂P + ∫ ω, Yc ω * (Z - Zc) ω ∂P := by
    rw [show ∫ ω, Y ω * Z ω ∂P - ∫ ω, Yc ω * Zc ω ∂P = ∫ ω, (Y ω * Z ω - Yc ω * Zc ω) ∂P from
        (integral_sub (hYL2.integrable_mul hZL2) (hYcL2.integrable_mul hZcL2)).symm,
      show ∫ ω, (Y - Yc) ω * Z ω ∂P + ∫ ω, Yc ω * (Z - Zc) ω ∂P =
        ∫ ω, ((Y - Yc) ω * Z ω + Yc ω * (Z - Zc) ω) ∂P from (integral_add
          ((hYL2.sub hYcL2).integrable_mul hZL2) (hYcL2.integrable_mul (hZL2.sub hZcL2))).symm]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have hdiff : |∫ ω, Y ω * Z ω ∂P| - |∫ ω, Yc ω * Zc ω ∂P| ≤
      δ * (eLpNorm Z 2 P).toReal + ((eLpNorm Y 2 P).toReal + δ) * δ := by
    have ha := abs_sub_abs_le_abs_sub (∫ ω, Y ω * Z ω ∂P) (∫ ω, Yc ω * Zc ω ∂P); rw [hinter] at ha
    exact (ha.trans (abs_add_le _ _)).trans (add_le_add
      ((abs_integral_mul_le_eLpNorm_mul (hYL2.sub hYcL2) hZL2).trans
        (mul_le_mul_of_nonneg_right hY_diff.le ENNReal.toReal_nonneg))
      ((abs_integral_mul_le_eLpNorm_mul hYcL2 (hZL2.sub hZcL2)).trans
        (mul_le_mul hYc_norm hZ_diff.le ENNReal.toReal_nonneg (by positivity))))
  have hexpand : M * (eLpNorm Yc 2 P).toReal * (eLpNorm Zc 2 P).toReal ≤
      M * (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal +
        δ * (M * (eLpNorm Z 2 P).toReal + M * (eLpNorm Y 2 P).toReal + M * δ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hYc_norm hZc_norm ENNReal.toReal_nonneg (by positivity)) hM; linarith
  have hδC : δ * C ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le).trans_eq
    (div_mul_cancel₀ ε hC_pos.ne')
  have hδ_sq : δ * δ ≤ δ := by nlinarith
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm Y 2 P), ENNReal.toReal_nonneg (a := eLpNorm Z 2 P)]

private lemma centered_sub_mean_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Y_app : Ω → ℝ}
    (hYL2 : MemLp Y 2 P) (hY0 : ∫ ω, Y ω ∂P = 0) (hYapp_L2 : MemLp Y_app 2 P)
    {δ : ℝ} (happrox : (eLpNorm (Y - Y_app) 2 P).toReal < δ / 2) :
    let Yc : Ω → ℝ := fun ω ↦ Y_app ω - ∫ ω', Y_app ω' ∂P
    MemLp Yc 2 P ∧ ∫ ω, Yc ω ∂P = 0 ∧ (eLpNorm (Y - Yc) 2 P).toReal < δ := by
  intro Yc; refine ⟨hYapp_L2.sub (memLp_const _), by
    dsimp [Yc]; rw [integral_sub (hYapp_L2.integrable one_le_two) (integrable_const _)]
    simp [integral_const, probReal_univ], ?_⟩
  have hm_abs : |∫ ω, Y_app ω ∂P| ≤ (eLpNorm (Y - Y_app) 2 P).toReal := by
    have hm_eq : ∫ ω, Y_app ω ∂P = -∫ ω, (Y ω - Y_app ω) * 1 ∂P := by
      simp only [mul_one]
      rw [integral_sub (hYL2.integrable one_le_two) (hYapp_L2.integrable one_le_two), hY0,
        zero_sub, neg_neg]
    simpa [hm_eq, abs_neg, eLpNorm_const_two] using
      abs_integral_mul_le_eLpNorm_mul (hYL2.sub hYapp_L2) (memLp_const (1 : ℝ))
  have htri := eLpNorm_add_le (f := Y - Y_app) (g := fun _ ↦ ∫ ω', Y_app ω' ∂P) (p := 2)
    (μ := P) (by norm_num)
  rw [show ((Y - Y_app) + fun _ : Ω ↦ ∫ ω', Y_app ω' ∂P) = (Y - Yc : Ω → ℝ) from by
    ext ω; simp [Yc]; ring] at htri
  have h1 := (hYL2.sub hYapp_L2).eLpNorm_ne_top
  have h2 := (memLp_const (∫ ω', Y_app ω' ∂P) (p := 2) (μ := P)).eLpNorm_ne_top
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) htri
  rw [ENNReal.toReal_add h1 h2, eLpNorm_const_two] at hto; linarith

private lemma integral_mul_eq_of_indep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : ProbabilityTheory.Indep m₁ m₂ P) {f g : Ω → ℝ}
    (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) :
    ∫ ω, f ω * g ω ∂P = (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) := by
  have hfg_indep : f ⟂ᵢ[P] g := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le hind hf.comap_le hg.comap_le
  exact hfg_indep.integral_fun_mul_eq_mul_integral
    (hf.mono hm₁ le_rfl).aestronglyMeasurable (hg.mono hm₂ le_rfl).aestronglyMeasurable

private lemma measureReal_inter_eq_of_indep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (hind : ProbabilityTheory.Indep m₁ m₂ P) {A B : Set Ω}
    (hA : MeasurableSet[m₁] A) (hB : MeasurableSet[m₂] B) :
    P.real (A ∩ B) = P.real A * P.real B := by
  have hP := (ProbabilityTheory.Indep_iff m₁ m₂ P).mp hind A B hA hB
  simp only [Measure.real, hP, ENNReal.toReal_mul]

private lemma betaDep_le_of_setRing_approx {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) {C₁ C₂ : Set (Set Ω)}
    (hC₁ : MeasureTheory.IsSetRing C₁) (hU₁ : Set.univ ∈ C₁)
    (hg₁ : mA = MeasurableSpace.generateFrom C₁) (hC₂ : MeasureTheory.IsSetRing C₂)
    (hU₂ : Set.univ ∈ C₂) (hg₂ : mB = MeasurableSpace.generateFrom C₂) {M : ℝ}
    (hstep : ∀ (I J : ℕ), 0 < I → 0 < J → ∀ (U0 : Fin I → Set Ω) (V0 : Fin J → Set Ω),
      (∀ i, U0 i ∈ C₁) → (∀ j, V0 j ∈ C₂) → (1 / 2 : ℝ) * ∑ i : Fin I, ∑ j : Fin J,
        |P.real (disjointify U0 i ∩ disjointify V0 j) -
          P.real (disjointify U0 i) * P.real (disjointify V0 j)| ≤ M) :
    betaDep mA mB P ≤ M := by
  rw [betaDep_le_iff hmA hmB]; intro I J hI hJ U V hU hV
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let denom : ℝ := (I : ℝ) * (J : ℝ) * ((I : ℝ) + (J : ℝ)) + 1
  have hdp : 0 < denom := by positivity
  let δ : ℝ := ε / denom; have hδp : 0 < δ := div_pos hε hdp
  obtain ⟨U0, hU0r, hU0a⟩ := exists_setRing_approx_partition (P := P) hmA hC₁ hU₁ hg₁ hU.1 hδp
  obtain ⟨V0, hV0r, hV0a⟩ := exists_setRing_approx_partition (P := P) hmB hC₂ hU₂ hg₂ hV.1 hδp
  have herr := abs_betaSum_sub_le hU hV hU0a hV0a
  have herr_eps : (I : ℝ) * (J : ℝ) * ((I : ℝ) + (J : ℝ)) * δ ≤ ε := by
    dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ hdp]
    nlinarith [show (0 : ℝ) ≤ (I : ℝ) * (J : ℝ) * ((I : ℝ) + (J : ℝ)) by positivity]
  linarith [hstep I J hI hJ U0 V0 hU0r hV0r]

end Helpers

/-! ### 2. Two-Factor Independent Joins -/

section TwoFactor

/-- Two-factor independent-join subadditivity for `betaDep`: if `mA₁ ⊔ mB₁` and `mA₂ ⊔ mB₂`
are independent under a probability measure `P`, then
`betaDep (mA₁ ⊔ mA₂) (mB₁ ⊔ mB₂) P ≤ betaDep mA₁ mB₁ P + betaDep mA₂ mB₂ P`. -/
theorem betaDep_sup_le_add {Ω : Type*} {mA₁ mA₂ mB₁ mB₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA₁ : mA₁ ≤ mΩ) (hmA₂ : mA₂ ≤ mΩ) (hmB₁ : mB₁ ≤ mΩ) (hmB₂ : mB₂ ≤ mΩ)
    (hind : ProbabilityTheory.Indep (mA₁ ⊔ mB₁) (mA₂ ⊔ mB₂) P) :
    betaDep (mA₁ ⊔ mA₂) (mB₁ ⊔ mB₂) P ≤ betaDep mA₁ mB₁ P + betaDep mA₂ mB₂ P := by
  refine betaDep_le_of_setRing_approx (sup_le hmA₁ hmA₂) (sup_le hmB₁ hmB₂)
    (isSetRing_rectRing mA₁ mA₂) (univ_mem_rectRing mA₁ mA₂) (generateFrom_rectRing mA₁ mA₂)
    (isSetRing_rectRing mB₁ mB₂) (univ_mem_rectRing mB₁ mB₂) (generateFrom_rectRing mB₁ mB₂) ?_
  intro I J hI hJ U0 V0 hU0_ring hV0_ring
  obtain ⟨K₁, K₂, hK₁, hK₂, A, C, hA, hC, R, hR_disj, hR_cov, hU'_eq⟩ :=
    exists_disjoint_partition_repr_of_mem_rectRing mA₁ mA₂ hI hU0_ring
  obtain ⟨L₁, L₂, hL₁, hL₂, B, D, hB, hD, S, hS_disj, hS_cov, hV'_eq⟩ :=
    exists_disjoint_partition_repr_of_mem_rectRing mB₁ mB₂ hJ hV0_ring
  let U' := disjointify U0; let V' := disjointify V0
  have hcell_AC := pairwiseDisjoint_inter_partition hA.2.1 hC.2.1
  have hcell_BD := pairwiseDisjoint_inter_partition hB.2.1 hD.2.1
  have hP_U' : ∀ i : Fin I, P.real (U' i) = ∑ p ∈ R i, P.real (A p.1) * P.real (C p.2) := fun i ↦ by
    rw [show U' i = disjointify U0 i from rfl, hU'_eq i, MeasureTheory.measureReal_biUnion_finset
      (hcell_AC.set_pairwise _) (fun p _ ↦ (hmA₁ _ (hA.1 p.1)).inter (hmA₂ _ (hC.1 p.2)))
      (fun _ _ ↦ measure_ne_top P _)]
    exact Finset.sum_congr rfl fun p _ ↦ measureReal_inter_eq_of_indep hind
      (le_sup_left (a := mA₁) (b := mB₁) _ (hA.1 p.1))
      (le_sup_left (a := mA₂) (b := mB₂) _ (hC.1 p.2))
  have hP_V' : ∀ j : Fin J, P.real (V' j) = ∑ q ∈ S j, P.real (B q.1) * P.real (D q.2) := fun j ↦ by
    rw [show V' j = disjointify V0 j from rfl, hV'_eq j, MeasureTheory.measureReal_biUnion_finset
      (hcell_BD.set_pairwise _) (fun q _ ↦ (hmB₁ _ (hB.1 q.1)).inter (hmB₂ _ (hD.1 q.2)))
      (fun _ _ ↦ measure_ne_top P _)]
    exact Finset.sum_congr rfl fun q _ ↦ measureReal_inter_eq_of_indep hind
      (le_sup_right (a := mA₁) (b := mB₁) _ (hB.1 q.1))
      (le_sup_right (a := mA₂) (b := mB₂) _ (hD.1 q.2))
  have hP_U'V' : ∀ (i : Fin I) (j : Fin J), P.real (U' i ∩ V' j) =
      ∑ p ∈ R i, ∑ q ∈ S j, P.real (A p.1 ∩ B q.1) * P.real (C p.2 ∩ D q.2) := fun i j ↦ by
    have hinter_eq : U' i ∩ V' j =
        ⋃ r ∈ R i ×ˢ S j, ((A r.1.1 ∩ C r.1.2) ∩ (B r.2.1 ∩ D r.2.2)) := by
      dsimp [U', V']; rw [hU'_eq i, hV'_eq j]; ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product, exists_prop]
      exact ⟨fun ⟨⟨p, hp, hωp⟩, q, hq, hωq⟩ ↦ ⟨(p, q), ⟨hp, hq⟩, hωp, hωq⟩,
        fun ⟨⟨p, q⟩, ⟨hp, hq⟩, hωp, hωq⟩ ↦ ⟨⟨p, hp, hωp⟩, q, hq, hωq⟩⟩
    rw [hinter_eq, MeasureTheory.measureReal_biUnion_finset
      ((pairwiseDisjoint_inter_partition hcell_AC hcell_BD).set_pairwise _)
      (fun r _ ↦ ((hmA₁ _ (hA.1 r.1.1)).inter (hmA₂ _ (hC.1 r.1.2))).inter
        ((hmB₁ _ (hB.1 r.2.1)).inter (hmB₂ _ (hD.1 r.2.2))))
      (fun _ _ ↦ measure_ne_top P _), Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show (A p.1 ∩ C p.2) ∩ (B q.1 ∩ D q.2) = (A p.1 ∩ B q.1) ∩ (C p.2 ∩ D q.2) from by
      ext ω; simp only [Set.mem_inter_iff]; tauto]
    exact measureReal_inter_eq_of_indep hind (measurableSet_inter_sup (hA.1 p.1) (hB.1 q.1))
      (measurableSet_inter_sup (hC.1 p.2) (hD.1 q.2))
  let F : (Fin K₁ × Fin K₂) → (Fin L₁ × Fin L₂) → ℝ := fun p q ↦
    P.real (C p.2 ∩ D q.2) * |P.real (A p.1 ∩ B q.1) - P.real (A p.1) * P.real (B q.1)| +
      (P.real (A p.1) * P.real (B q.1)) *
        |P.real (C p.2 ∩ D q.2) - P.real (C p.2) * P.real (D q.2)|
  have hterm_U'V' : ∀ (i : Fin I) (j : Fin J),
      |P.real (U' i ∩ V' j) - P.real (U' i) * P.real (V' j)| ≤ ∑ p ∈ R i, ∑ q ∈ S j, F p q := by
    intro i j; rw [hP_U'V' i j, hP_U' i, hP_V' j, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [show P.real (A p.1 ∩ B q.1) * P.real (C p.2 ∩ D q.2) -
        (P.real (A p.1) * P.real (C p.2)) * (P.real (B q.1) * P.real (D q.2)) =
        P.real (C p.2 ∩ D q.2) * (P.real (A p.1 ∩ B q.1) - P.real (A p.1) * P.real (B q.1)) +
          (P.real (A p.1) * P.real (B q.1)) *
            (P.real (C p.2 ∩ D q.2) - P.real (C p.2) * P.real (D q.2)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  have hsum_R_S : ∑ i : Fin I, ∑ j : Fin J, ∑ p ∈ R i, ∑ q ∈ S j, F p q =
      ∑ p : Fin K₁ × Fin K₂, ∑ q : Fin L₁ × Fin L₂, F p q := by
    have hinner (p) : ∑ j : Fin J, ∑ q ∈ S j, F p q = ∑ q : Fin L₁ × Fin L₂, F p q := by
      rw [← Finset.sum_biUnion (s := Finset.univ) fun _ _ _ _ h ↦ hS_disj h, hS_cov]
    calc ∑ i : Fin I, ∑ j : Fin J, ∑ p ∈ R i, ∑ q ∈ S j, F p q
        = ∑ i : Fin I, ∑ p ∈ R i, ∑ q : Fin L₁ × Fin L₂, F p q :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_comm]; simp_rw [hinner]
      _ = _ := by rw [← Finset.sum_biUnion (s := Finset.univ) fun _ _ _ _ h ↦ hR_disj h, hR_cov]
  have hsum_F : (1 / 2 : ℝ) * ∑ p : Fin K₁ × Fin K₂, ∑ q : Fin L₁ × Fin L₂, F p q ≤
      betaDep mA₁ mB₁ P + betaDep mA₂ mB₂ P := by
    simp_rw [F, Finset.sum_add_distrib]
    have h1 : ∑ p : Fin K₁ × Fin K₂, ∑ q : Fin L₁ × Fin L₂,
        P.real (C p.2 ∩ D q.2) * |P.real (A p.1 ∩ B q.1) - P.real (A p.1) * P.real (B q.1)| =
        ∑ u : Fin K₁, ∑ p : Fin L₁, |P.real (A u ∩ B p) - P.real (A u) * P.real (B p)| := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      calc ∑ u : Fin K₁, ∑ v : Fin K₂, ∑ p : Fin L₁, ∑ q : Fin L₂,
            P.real (C v ∩ D q) * |P.real (A u ∩ B p) - P.real (A u) * P.real (B p)|
          = ∑ u : Fin K₁, ∑ p : Fin L₁, (∑ v : Fin K₂, ∑ q : Fin L₂, P.real (C v ∩ D q)) *
              |P.real (A u ∩ B p) - P.real (A u) * P.real (B p)| :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ by simp_rw [Finset.sum_mul]
        _ = _ := by rw [sum_measureReal_inter_partition hmA₂ hmB₂ hC hD]; simp
    have h2 : ∑ p : Fin K₁ × Fin K₂, ∑ q : Fin L₁ × Fin L₂, (P.real (A p.1) * P.real (B q.1)) *
          |P.real (C p.2 ∩ D q.2) - P.real (C p.2) * P.real (D q.2)| =
        ∑ v : Fin K₂, ∑ q : Fin L₂, |P.real (C v ∩ D q) - P.real (C v) * P.real (D q)| := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      calc ∑ u : Fin K₁, ∑ v : Fin K₂, ∑ p : Fin L₁, ∑ q : Fin L₂,
            (P.real (A u) * P.real (B p)) * |P.real (C v ∩ D q) - P.real (C v) * P.real (D q)|
          = (∑ u : Fin K₁, ∑ p : Fin L₁, P.real (A u) * P.real (B p)) * (∑ v : Fin K₂,
              ∑ q : Fin L₂, |P.real (C v ∩ D q) - P.real (C v) * P.real (D q)|) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.mul_sum]
        _ = _ := by rw [← Finset.sum_mul_sum, sum_measureReal_partition hmA₁ hA,
            sum_measureReal_partition hmB₁ hB, one_mul, one_mul]
    rw [mul_add, h1, h2]
    exact add_le_add (le_betaDep (P := P) hmA₁ hmB₁ hK₁ hL₁ hA hB)
      (le_betaDep (P := P) hmA₂ hmB₂ hK₂ hL₂ hC hD)
  exact ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    hterm_U'V' i j) (by norm_num)).trans (by rw [hsum_R_S]; exact hsum_F))

private lemma sum_ind_mul_sq_partition {Ω : Type*} {K : ℕ} {A : Fin K → Set Ω}
    (hdisj : Pairwise (Disjoint on A)) (f g : Fin K → Ω → ℝ) (ω : Ω) :
    (∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * f u ω) *
      (∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω) =
      ∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * (f u ω * g u ω) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single u]
  · by_cases hω : ω ∈ A u <;> simp [hω]
  · intro v _ hvu; by_cases h1 : ω ∈ A u
    · simp [show ω ∉ A v from fun hv ↦ Set.disjoint_left.mp (hdisj hvu) hv h1]
    · simp [h1]
  · intro h; exact False.elim (h (Finset.mem_univ u))

private lemma partition_orth_decomp {Ω : Type*}
    {m₁ m₂ mS₁ mS₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (h1S : m₁ ≤ mS₁)
    (h2S : m₂ ≤ mS₂) (hmS₁ : mS₁ ≤ mΩ) (hmS₂ : mS₂ ≤ mΩ)
    (hind : ProbabilityTheory.Indep mS₁ mS₂ P)
    {K : ℕ} {A : Fin K → Set Ω} (hA : IsFiniteMeasurablePartition m₁ A)
    {g : Fin K → Ω → ℝ} (hg_m : ∀ u, Measurable[m₂] (g u)) (hg_L2 : ∀ u, MemLp (g u) 2 P)
    (hY0 : ∫ ω, (∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω) ∂P = 0) :
    let μ : Fin K → ℝ := fun u ↦ ∫ ω, g u ω ∂P
    let g' : Fin K → Ω → ℝ := fun u ω ↦ g u ω - μ u
    let Y : Ω → ℝ := fun ω ↦ ∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω
    let Y₁ : Ω → ℝ := fun ω ↦ ∑ u : Fin K, μ u * (A u).indicator (fun _ ↦ (1 : ℝ)) ω
    let Y₂ : Ω → ℝ := fun ω ↦ ∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g' u ω
    Y = Y₁ + Y₂ ∧ Measurable[m₁] Y₁ ∧ MemLp Y₁ 2 P ∧ MemLp Y₂ 2 P ∧ MemLp Y 2 P ∧
      ∫ ω, Y₁ ω ∂P = 0 ∧ ∫ ω, Y₂ ω ∂P = 0 ∧
      (∀ u, Measurable[m₂] (g' u) ∧ MemLp (g' u) 2 P ∧ ∫ ω, g' u ω ∂P = 0) ∧
      (eLpNorm Y 2 P).toReal ^ 2 = (eLpNorm Y₁ 2 P).toReal ^ 2 + (eLpNorm Y₂ 2 P).toReal ^ 2 ∧
      (eLpNorm Y₂ 2 P).toReal ^ 2 =
        ∑ u : Fin K, P.real (A u) * (eLpNorm (g' u) 2 P).toReal ^ 2 := by
  intro μ g' Y Y₁ Y₂
  have hAmΩ (u) : MeasurableSet (A u) := hm₁ _ (hA.1 u)
  have hg'_m (u) : Measurable[m₂] (g' u) := (hg_m u).sub measurable_const
  have hg'_L2 (u) : MemLp (g' u) 2 P := (hg_L2 u).sub (memLp_const _)
  have hg'_int : ∀ u, ∫ ω, g' u ω ∂P = 0 := fun u ↦ by
    rw [integral_sub ((hg_L2 u).integrable one_le_two) (integrable_const _)]
    simp [μ, integral_const, probReal_univ]
  have hmemLp_ind_mul : ∀ u : Fin K,
      MemLp (fun ω ↦ (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g' u ω) 2 P := fun u ↦ by
    refine (hg'_L2 u).mono ((measurable_const.indicator (hAmΩ u)).aestronglyMeasurable.mul
      (hg'_L2 u).aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]; by_cases hω : ω ∈ A u <;> simp [hω]
  have hY₁_m : Measurable[m₁] Y₁ :=
    Finset.measurable_sum _ fun u _ ↦ measurable_const.mul (measurable_const.indicator (hA.1 u))
  have hY₁_L2 : MemLp Y₁ 2 P := memLp_finsetSum _ fun u _ ↦ MemLp.const_mul (memLp_ind1 (hAmΩ u)) _
  have hY₂_L2 : MemLp Y₂ 2 P := memLp_finsetSum _ fun u _ ↦ hmemLp_ind_mul u
  have hY_eq : Y = Y₁ + Y₂ := by
    ext ω; simp only [Y, Y₁, Y₂, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by dsimp [g']; ring
  have hY_L2 : MemLp Y 2 P := hY_eq ▸ hY₁_L2.add hY₂_L2
  have hY₂_int : ∫ ω, Y₂ ω ∂P = 0 := by
    have hsum := integral_finsetSum Finset.univ fun u _ ↦ (hmemLp_ind_mul u).integrable one_le_two
    have hzero (u : Fin K) : ∫ ω, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g' u ω ∂P = 0 := by
      rw [integral_mul_eq_of_indep hmS₁ hmS₂ hind ((measurable_const.indicator (hA.1 u)).mono h1S
        le_rfl) ((hg'_m u).mono h2S le_rfl), hg'_int u, mul_zero]
    simp [Y₂, hsum, hzero]
  have hY₁_int : ∫ ω, Y₁ ω ∂P = 0 := by
    have hint := integral_add (hY₁_L2.integrable one_le_two) (hY₂_L2.integrable one_le_two)
    have hcongr : ∫ ω, Y ω ∂P = ∫ ω, (Y₁ ω + Y₂ ω) ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ congrFun hY_eq ω)
    change ∫ ω, Y ω ∂P = 0 at hY0; linarith
  have hYY_orth : ∫ ω, Y₁ ω * Y₂ ω ∂P = 0 := by
    have hmul : (fun ω ↦ Y₁ ω * Y₂ ω) =
        fun ω ↦ ∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * (μ u * g' u ω) :=
      funext fun ω ↦ by
        dsimp [Y₁, Y₂]; simp_rw [mul_comm (μ _) ((A _).indicator _ _)]
        exact sum_ind_mul_sq_partition hA.2.1 (fun u _ ↦ μ u) g' ω
    rw [hmul, integral_finsetSum _ fun u _ ↦ (((hmemLp_ind_mul u).integrable one_le_two).const_mul
      (μ u)).congr (ae_of_all P fun ω ↦ by dsimp; ring)]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [show (fun ω ↦ (A u).indicator (fun _ ↦ (1 : ℝ)) ω * (μ u * g' u ω)) =
        fun ω ↦ μ u * ((A u).indicator (fun _ ↦ (1 : ℝ)) ω * g' u ω) from funext fun _ ↦ by ring,
      integral_const_mul, integral_mul_eq_of_indep hmS₁ hmS₂ hind
      ((measurable_const.indicator (hA.1 u)).mono h1S le_rfl) ((hg'_m u).mono h2S le_rfl),
      hg'_int u, mul_zero, mul_zero]
  have hY_sq : (eLpNorm Y 2 P).toReal ^ 2 =
      (eLpNorm Y₁ 2 P).toReal ^ 2 + (eLpNorm Y₂ 2 P).toReal ^ 2 := by
    rw [eLpNorm_two_sq_eq_integral hY_L2, eLpNorm_two_sq_eq_integral hY₁_L2,
      eLpNorm_two_sq_eq_integral hY₂_L2]
    have hadd1 := integral_add ((hY₁_L2.integrable_mul hY₁_L2).add
      ((hY₁_L2.integrable_mul hY₂_L2).const_mul 2)) (hY₂_L2.integrable_mul hY₂_L2)
    have hadd2 := integral_add (hY₁_L2.integrable_mul hY₁_L2)
      ((hY₁_L2.integrable_mul hY₂_L2).const_mul 2)
    have h20 : ∫ ω, 2 * (Y₁ ω * Y₂ ω) ∂P = 0 := by rw [integral_const_mul, hYY_orth, mul_zero]
    have hcongr : ∫ ω, Y ω ^ 2 ∂P = ∫ ω, ((Y₁ * Y₁ + fun ω' ↦ 2 * (Y₁ * Y₂) ω') + Y₂ * Y₂) ω ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by
        dsimp only; rw [show Y ω = Y₁ ω + Y₂ ω from congrFun hY_eq ω]; simp; ring)
    have hsq1 : ∫ ω, Y₁ ω ^ 2 ∂P = ∫ ω, (Y₁ * Y₁) ω ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by simp [sq])
    have hsq2 : ∫ ω, Y₂ ω ^ 2 ∂P = ∫ ω, (Y₂ * Y₂) ω ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by simp [sq])
    simp only [Pi.add_apply, Pi.mul_apply] at hadd1 hadd2 hcongr hsq1 hsq2; linarith
  have hY₂_sq : (eLpNorm Y₂ 2 P).toReal ^ 2 =
      ∑ u : Fin K, P.real (A u) * (eLpNorm (g' u) 2 P).toReal ^ 2 := by
    rw [eLpNorm_two_sq_eq_integral hY₂_L2]
    have hsq : (fun ω ↦ Y₂ ω ^ 2) =
        fun ω ↦ ∑ u : Fin K, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * (g' u ω ^ 2) :=
      funext fun ω ↦ by dsimp [Y₂]; rw [sq, sum_ind_mul_sq_partition hA.2.1 g' g' ω]; simp_rw [sq]
    have hint_u : ∀ u : Fin K,
        Integrable (fun ω ↦ (A u).indicator (fun _ ↦ (1 : ℝ)) ω * (g' u ω ^ 2)) P := fun u ↦ by
      refine ((hg'_L2 u).integrable_mul (hg'_L2 u)).mono ((measurable_const.indicator (hAmΩ u)).mul
        (((hg'_m u).mono hm₂ le_rfl).pow_const (2 : ℕ))).aestronglyMeasurable
        (ae_of_all P fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_sq]
      by_cases hω : ω ∈ A u <;> simp [hω, sq, mul_self_nonneg]
    rw [hsq, integral_finsetSum _ fun u _ ↦ hint_u u]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_mul_eq_of_indep hmS₁ hmS₂ hind ((measurable_const.indicator (hA.1 u)).mono h1S
      le_rfl) (((hg'_m u).pow_const (2 : ℕ)).mono h2S le_rfl),
      show ∫ ω, (A u).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A u) from by
        simpa only [Pi.one_def] using integral_indicator_one (hAmΩ u),
      eLpNorm_two_sq_eq_integral (hg'_L2 u)]
  exact ⟨hY_eq, hY₁_m, hY₁_L2, hY₂_L2, hY_L2, hY₁_int, hY₂_int,
    fun u ↦ ⟨hg'_m u, hg'_L2 u, hg'_int u⟩, hY_sq, hY₂_sq⟩

private lemma integral_part_const_mul_part_orth {Ω : Type*}
    {m₁ m₂ m₃ m₄ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (hm₄ : m₄ ≤ mΩ) (hind : ProbabilityTheory.Indep (m₁ ⊔ m₂) (m₃ ⊔ m₄) P)
    {K L : ℕ} {A : Fin K → Set Ω} {B : Fin L → Set Ω}
    (hA : ∀ u, MeasurableSet[m₁] (A u)) (hB : ∀ p, MeasurableSet[m₂] (B p))
    (c : Fin K → ℝ) {h : Fin L → Ω → ℝ}
    (hh_m : ∀ p, Measurable[m₄] (h p)) (hh_L2 : ∀ p, MemLp (h p) 2 P)
    (hh_int : ∀ p, ∫ ω, h p ω ∂P = 0) :
    ∫ ω, (∑ u : Fin K, c u * (A u).indicator (fun _ ↦ (1 : ℝ)) ω) *
      (∑ p : Fin L, (B p).indicator (fun _ ↦ (1 : ℝ)) ω * h p ω) ∂P = 0 := by
  have hmS₁ : m₁ ⊔ m₂ ≤ mΩ := sup_le hm₁ hm₂; have hmS₂ : m₃ ⊔ m₄ ≤ mΩ := sup_le hm₃ hm₄
  have hmul : (fun ω ↦ (∑ u : Fin K, c u * (A u).indicator (fun _ ↦ (1 : ℝ)) ω) *
      (∑ p : Fin L, (B p).indicator (fun _ ↦ (1 : ℝ)) ω * h p ω)) =
      fun ω ↦ ∑ u : Fin K, ∑ p : Fin L,
        c u * ((A u ∩ B p).indicator (fun _ ↦ (1 : ℝ)) ω * h p ω) := by
    ext ω; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      by_cases h1 : ω ∈ A u <;> by_cases h2 : ω ∈ B p <;> simp [h1, h2]
  have hint_up : ∀ u p, Integrable
      (fun ω ↦ c u * ((A u ∩ B p).indicator (fun _ ↦ (1 : ℝ)) ω * h p ω)) P := fun u p ↦ by
    refine (((hh_L2 p).integrable one_le_two).mono
      ((measurable_const.indicator ((hm₁ _ (hA u)).inter (hm₂ _ (hB p)))).mul
        ((hh_m p).mono hm₄ le_rfl)).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)).const_mul _
    simp only [Real.norm_eq_abs]; by_cases hω : ω ∈ A u ∩ B p <;> simp [hω]
  rw [hmul, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun p _ ↦ hint_up u p]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [integral_finsetSum _ fun p _ ↦ hint_up u p]; refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_const_mul, integral_mul_eq_of_indep hmS₁ hmS₂ hind
    (measurable_ind1 (m₁ ⊔ m₂) (measurableSet_inter_sup (hA u) (hB p)))
    ((hh_m p).mono le_sup_right le_rfl), hh_int p, mul_zero, mul_zero]

private lemma sum_prod_sqrt_inter_sq {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hmA : mA ≤ mΩ)
    (hmB : mB ≤ mΩ) {K L : ℕ} {A : Fin K → Set Ω} {B : Fin L → Set Ω}
    (hA : IsFiniteMeasurablePartition mA A) (hB : IsFiniteMeasurablePartition mB B)
    (c : Fin K → ℝ) :
    ∑ r : Fin K × Fin L, (√(P.real (A r.1 ∩ B r.2)) * c r.1) ^ 2 =
      ∑ u : Fin K, P.real (A u) * c u ^ 2 := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [mul_pow, Real.sq_sqrt measureReal_nonneg, ← Finset.sum_mul,
    sum_measureReal_inter_left hmA hmB hA hB u]

private lemma abs_integral_mul_le_max_rhoDep_of_partition_sum {Ω : Type*}
    {mA₁ mA₂ mB₁ mB₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hmA₁ : mA₁ ≤ mΩ) (hmA₂ : mA₂ ≤ mΩ) (hmB₁ : mB₁ ≤ mΩ)
    (hmB₂ : mB₂ ≤ mΩ) (hind : ProbabilityTheory.Indep (mA₁ ⊔ mB₁) (mA₂ ⊔ mB₂) P)
    {K₁ L₁ : ℕ} {A : Fin K₁ → Set Ω} {B : Fin L₁ → Set Ω}
    (hA : IsFiniteMeasurablePartition mA₁ A) (hB : IsFiniteMeasurablePartition mB₁ B)
    {g : Fin K₁ → Ω → ℝ} {k : Fin L₁ → Ω → ℝ}
    (hg_m : ∀ u, Measurable[mA₂] (g u)) (hg_L2 : ∀ u, MemLp (g u) 2 P)
    (hk_m : ∀ p, Measurable[mB₂] (k p)) (hk_L2 : ∀ p, MemLp (k p) 2 P)
    (hY0 : ∫ ω, (∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω) ∂P = 0)
    (hZ0 : ∫ ω, (∑ p : Fin L₁, (B p).indicator (fun _ ↦ (1 : ℝ)) ω * k p ω) ∂P = 0) :
    |∫ ω, (∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω) *
        (∑ p : Fin L₁, (B p).indicator (fun _ ↦ (1 : ℝ)) ω * k p ω) ∂P| ≤
      max (rhoDep mA₁ mB₁ P) (rhoDep mA₂ mB₂ P) *
        (eLpNorm (fun ω ↦ ∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω)
          2 P).toReal *
        (eLpNorm (fun ω ↦ ∑ p : Fin L₁, (B p).indicator (fun _ ↦ (1 : ℝ)) ω * k p ω)
          2 P).toReal := by
  have hmS₁ : mA₁ ⊔ mB₁ ≤ mΩ := sup_le hmA₁ hmB₁; have hmS₂ : mA₂ ⊔ mB₂ ≤ mΩ := sup_le hmA₂ hmB₂
  obtain ⟨hY_eq, hY₁_m, hY₁_L2, hY₂_L2, _, hY₁_int, _, hg'_props, hY_sq, hY₂_sq⟩ :=
    partition_orth_decomp hmA₁ hmA₂ le_sup_left le_sup_left hmS₁ hmS₂ hind hA hg_m hg_L2 hY0
  obtain ⟨hZ_eq, hZ₁_m, hZ₁_L2, hZ₂_L2, _, hZ₁_int, _, hk'_props, hZ_sq, hZ₂_sq⟩ :=
    partition_orth_decomp hmB₁ hmB₂ le_sup_right le_sup_right hmS₁ hmS₂ hind hB hk_m hk_L2 hZ0
  let μ := fun u ↦ ∫ ω, g u ω ∂P; let ν := fun p ↦ ∫ ω, k p ω ∂P
  let g' := fun u ω ↦ g u ω - μ u; let k' := fun p ω ↦ k p ω - ν p
  let Y := fun ω ↦ ∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω
  let Z := fun ω ↦ ∑ p : Fin L₁, (B p).indicator (fun _ ↦ (1 : ℝ)) ω * k p ω
  let Y₁ := fun ω ↦ ∑ u : Fin K₁, μ u * (A u).indicator (fun _ ↦ (1 : ℝ)) ω
  let Y₂ := fun ω ↦ ∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g' u ω
  let Z₁ := fun ω ↦ ∑ p : Fin L₁, ν p * (B p).indicator (fun _ ↦ (1 : ℝ)) ω
  let Z₂ := fun ω ↦ ∑ p : Fin L₁, (B p).indicator (fun _ ↦ (1 : ℝ)) ω * k' p ω
  have hY₁Z₂ : ∫ ω, Y₁ ω * Z₂ ω ∂P = 0 := integral_part_const_mul_part_orth hmA₁ hmB₁ hmA₂ hmB₂ hind
    hA.1 hB.1 μ (fun p ↦ (hk'_props p).1) (fun p ↦ (hk'_props p).2.1) (fun p ↦ (hk'_props p).2.2)
  have hY₂Z₁ : ∫ ω, Y₂ ω * Z₁ ω ∂P = 0 := by
    simp_rw [mul_comm (Y₂ _) (Z₁ _)]
    exact integral_part_const_mul_part_orth hmB₁ hmA₁ hmB₂ hmA₂ (by rwa [sup_comm mB₁ mA₁,
      sup_comm mB₂ mA₂]) hB.1 hA.1 ν (fun u ↦ (hg'_props u).1) (fun u ↦ (hg'_props u).2.1)
      (fun u ↦ (hg'_props u).2.2)
  have hYZ_split : ∫ ω, Y ω * Z ω ∂P = ∫ ω, Y₁ ω * Z₁ ω ∂P + ∫ ω, Y₂ ω * Z₂ ω ∂P := by
    have hadd1 := integral_add ((hY₁_L2.integrable_mul hZ₁_L2).add (hY₁_L2.integrable_mul hZ₂_L2))
      ((hY₂_L2.integrable_mul hZ₁_L2).add (hY₂_L2.integrable_mul hZ₂_L2))
    have hadd2 := integral_add (hY₁_L2.integrable_mul hZ₁_L2) (hY₁_L2.integrable_mul hZ₂_L2)
    have hadd3 := integral_add (hY₂_L2.integrable_mul hZ₁_L2) (hY₂_L2.integrable_mul hZ₂_L2)
    have hcongr : ∫ ω, Y ω * Z ω ∂P = ∫ ω, ((Y₁ * Z₁ + Y₁ * Z₂) + (Y₂ * Z₁ + Y₂ * Z₂)) ω ∂P :=
      integral_congr_ae (ae_of_all P fun ω ↦ by
        dsimp only; rw [show Y ω = Y₁ ω + Y₂ ω from congrFun hY_eq ω,
          show Z ω = Z₁ ω + Z₂ ω from congrFun hZ_eq ω]; simp only [Pi.add_apply, Pi.mul_apply]
        ring)
    simp only [Pi.add_apply, Pi.mul_apply] at hadd1 hadd2 hadd3 hcongr; linarith
  let M := max (rhoDep mA₁ mB₁ P) (rhoDep mA₂ mB₂ P)
  have hM_nonneg : 0 ≤ M := (rhoDep_nonneg mA₁ mB₁ P).trans (le_max_left _ _)
  have hb1 : |∫ ω, Y₁ ω * Z₁ ω ∂P| ≤ M * (eLpNorm Y₁ 2 P).toReal * (eLpNorm Z₁ 2 P).toReal :=
    (abs_integral_mul_le_rhoDep_mul_eLpNorm hY₁_m hZ₁_m hY₁_L2 hZ₁_L2 hY₁_int hZ₁_int).trans
      (by have : rhoDep mA₁ mB₁ P ≤ M := le_max_left _ _; gcongr)
  have hb2 : |∫ ω, Y₂ ω * Z₂ ω ∂P| ≤ M * (eLpNorm Y₂ 2 P).toReal * (eLpNorm Z₂ 2 P).toReal := by
    have hmul : (fun ω ↦ Y₂ ω * Z₂ ω) = fun ω ↦ ∑ u : Fin K₁, ∑ p : Fin L₁,
        (A u ∩ B p).indicator (fun _ ↦ (1 : ℝ)) ω * (g' u ω * k' p ω) := by
      ext ω; dsimp [Y₂, Z₂]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
        by_cases h1 : ω ∈ A u <;> by_cases h2 : ω ∈ B p <;> simp [h1, h2]
    have hint_up : ∀ u p, Integrable
        (fun ω ↦ (A u ∩ B p).indicator (fun _ ↦ (1 : ℝ)) ω * (g' u ω * k' p ω)) P := fun u p ↦ by
      refine (((hg'_props u).2.1).integrable_mul (hk'_props p).2.1).mono
        ((measurable_const.indicator ((hmA₁ _ (hA.1 u)).inter (hmB₁ _ (hB.1 p)))).mul
          ((((hg'_props u).1).mono hmA₂ le_rfl).mul
            (((hk'_props p).1).mono hmB₂ le_rfl))).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, Pi.mul_apply]; by_cases hω : ω ∈ A u ∩ B p
      · simp only [hω, Set.indicator_of_mem, one_mul, abs_mul]; rfl
      · simp only [hω, Set.indicator_of_notMem, not_false_eq_true, zero_mul, abs_zero]; positivity
    have hint_eq : ∫ ω, Y₂ ω * Z₂ ω ∂P =
        ∑ u : Fin K₁, ∑ p : Fin L₁, P.real (A u ∩ B p) * ∫ ω, g' u ω * k' p ω ∂P := by
      rw [hmul, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun p _ ↦ hint_up u p]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [integral_finsetSum _ fun p _ ↦ hint_up u p]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 := integral_mul_eq_of_indep hmS₁ hmS₂ hind
        (measurable_ind1 (mA₁ ⊔ mB₁) (measurableSet_inter_sup (hA.1 u) (hB.1 p)))
        ((((hg'_props u).1).mono le_sup_left le_rfl).mul
          (((hk'_props p).1).mono le_sup_right le_rfl))
      have h2 : ∫ ω, (A u ∩ B p).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A u ∩ B p) := by
        simpa only [Pi.one_def] using
          integral_indicator_one ((hmA₁ _ (hA.1 u)).inter (hmB₁ _ (hB.1 p)))
      exact h1.trans (by rw [h2]; rfl)
    let a : Fin K₁ → Fin L₁ → ℝ := fun u p ↦ √(P.real (A u ∩ B p)) * (eLpNorm (g' u) 2 P).toReal
    let b : Fin K₁ → Fin L₁ → ℝ := fun u p ↦ √(P.real (A u ∩ B p)) * (eLpNorm (k' p) 2 P).toReal
    have habs_sum : |∫ ω, Y₂ ω * Z₂ ω ∂P| ≤ M * ∑ u : Fin K₁, ∑ p : Fin L₁, a u p * b u p := by
      rw [hint_eq]
      calc |∑ u : Fin K₁, ∑ p : Fin L₁, P.real (A u ∩ B p) * ∫ ω, g' u ω * k' p ω ∂P|
          ≤ ∑ u : Fin K₁, ∑ p : Fin L₁, P.real (A u ∩ B p) * |∫ ω, g' u ω * k' p ω ∂P| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
                rw [abs_mul, abs_of_nonneg measureReal_nonneg]))
        _ ≤ ∑ u : Fin K₁, ∑ p : Fin L₁, P.real (A u ∩ B p) *
              (M * (eLpNorm (g' u) 2 P).toReal * (eLpNorm (k' p) 2 P).toReal) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_left ((abs_integral_mul_le_rhoDep_mul_eLpNorm (hg'_props u).1
                (hk'_props p).1 (hg'_props u).2.1 (hk'_props p).2.1 (hg'_props u).2.2
                (hk'_props p).2.2).trans
                (by have : rhoDep mA₂ mB₂ P ≤ M := le_max_right _ _; gcongr)) measureReal_nonneg
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by
              rw [← Real.mul_self_sqrt measureReal_nonneg]; dsimp [a, b]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K₁ × Fin L₁))
      (fun r ↦ a r.1 r.2) (fun r ↦ b r.1 r.2)
    have hsum1 : ∑ r : Fin K₁ × Fin L₁, a r.1 r.2 ^ 2 = (eLpNorm Y₂ 2 P).toReal ^ 2 :=
      (sum_prod_sqrt_inter_sq hmA₁ hmB₁ hA hB fun u ↦ (eLpNorm (g' u) 2 P).toReal).trans
        hY₂_sq.symm
    have hsum2 : ∑ r : Fin K₁ × Fin L₁, b r.1 r.2 ^ 2 = (eLpNorm Z₂ 2 P).toReal ^ 2 := by
      rw [← (Equiv.prodComm (Fin L₁) (Fin K₁)).sum_comp]
      simp_rw [b, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Set.inter_comm (A _)]
      exact (sum_prod_sqrt_inter_sq hmB₁ hmA₁ hB hA fun p ↦ (eLpNorm (k' p) 2 P).toReal).trans
        hZ₂_sq.symm
    have hcs_lin : ∑ u : Fin K₁, ∑ p : Fin L₁, a u p * b u p ≤
        (eLpNorm Y₂ 2 P).toReal * (eLpNorm Z₂ 2 P).toReal :=
      (Fintype.sum_prod_type (fun r ↦ a r.1 r.2 * b r.1 r.2)).symm.trans_le
        (le_of_sq_le_sq (by rw [hsum1, hsum2, ← mul_pow] at hcs; exact hcs) (by positivity))
    exact (habs_sum.trans (mul_le_mul_of_nonneg_left hcs_lin hM_nonneg)).trans_eq (by ring)
  have hnorm_cs : (eLpNorm Y₁ 2 P).toReal * (eLpNorm Z₁ 2 P).toReal +
      (eLpNorm Y₂ 2 P).toReal * (eLpNorm Z₂ 2 P).toReal ≤
      (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal := by
    refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow, hY_sq, hZ_sq]
    nlinarith [sq_nonneg ((eLpNorm Y₁ 2 P).toReal * (eLpNorm Z₂ 2 P).toReal -
      (eLpNorm Y₂ 2 P).toReal * (eLpNorm Z₁ 2 P).toReal)]
  calc |∫ ω, Y ω * Z ω ∂P| = |∫ ω, Y₁ ω * Z₁ ω ∂P + ∫ ω, Y₂ ω * Z₂ ω ∂P| := by rw [hYZ_split]
    _ ≤ |∫ ω, Y₁ ω * Z₁ ω ∂P| + |∫ ω, Y₂ ω * Z₂ ω ∂P| := abs_add_le _ _
    _ ≤ M * ((eLpNorm Y₁ 2 P).toReal * (eLpNorm Z₁ 2 P).toReal +
          (eLpNorm Y₂ 2 P).toReal * (eLpNorm Z₂ 2 P).toReal) := by linarith
    _ ≤ M * ((eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal) :=
          mul_le_mul_of_nonneg_left hnorm_cs hM_nonneg
    _ = M * (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal := by ring

private lemma rectRing_linComb_partition_decomp {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm₂ : m₂ ≤ mΩ)
    {K₁ K₂ N : ℕ} {A : Fin K₁ → Set Ω} {C : Fin K₂ → Set Ω}
    (hA : IsFiniteMeasurablePartition m₁ A) (hC : IsFiniteMeasurablePartition m₂ C)
    {c : Fin N → ℝ} {R : Fin N → Set Ω} {T : Fin N → Finset (Fin K₁ × Fin K₂)}
    (hT : ∀ i : Fin N, R i = ⋃ p ∈ T i, (A p.1 ∩ C p.2)) (m₀ : ℝ) :
    let g : Fin K₁ → Ω → ℝ := fun u ω ↦ (∑ k : Fin N, ∑ v : Fin K₂,
      if (u, v) ∈ T k then c k * (C v).indicator (fun _ ↦ (1 : ℝ)) ω else 0) - m₀
    (∀ u, Measurable[m₂] (g u) ∧ MemLp (g u) 2 P) ∧
      (fun ω ↦ ∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω) =
        fun ω ↦ (∑ k : Fin N, c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω) - m₀ := by
  intro g; refine ⟨fun u ↦ ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun v _ ↦ ?_).sub
      measurable_const
    split_ifs <;> [exact measurable_const.mul (measurable_const.indicator (hC.1 v));
      exact measurable_const]
  · refine (memLp_finsetSum _ fun k _ ↦ memLp_finsetSum _ fun v _ ↦ ?_).sub (memLp_const _)
    split_ifs <;> [exact MemLp.const_mul (memLp_ind1 (hm₂ _ (hC.1 v))) _; exact MemLp.zero]
  · ext ω
    have hR_ind (k : Fin N) : (R k).indicator (fun _ ↦ (1 : ℝ)) ω = ∑ u : Fin K₁, ∑ v : Fin K₂,
        if (u, v) ∈ T k then (A u).indicator (fun _ ↦ (1 : ℝ)) ω *
          (C v).indicator (fun _ ↦ (1 : ℝ)) ω else 0 := by
      rw [hT k]
      rcases Set.mem_iUnion.mp (hA.2.2 ▸ Set.mem_univ ω) with ⟨u₀, hu₀⟩
      rcases Set.mem_iUnion.mp (hC.2.2 ▸ Set.mem_univ ω) with ⟨v₀, hv₀⟩
      have hu_uniq (u) : ω ∈ A u ↔ u = u₀ :=
        ⟨fun hu ↦ by by_contra hne; exact Set.disjoint_left.mp (hA.2.1 hne) hu hu₀, fun h ↦ h ▸ hu₀⟩
      have hv_uniq (v) : ω ∈ C v ↔ v = v₀ :=
        ⟨fun hv ↦ by by_contra hne; exact Set.disjoint_left.mp (hC.2.1 hne) hv hv₀, fun h ↦ h ▸ hv₀⟩
      have hterm (u v) : (if (u, v) ∈ T k then (A u).indicator (fun _ ↦ (1 : ℝ)) ω *
          (C v).indicator (fun _ ↦ (1 : ℝ)) ω else 0) =
          if u = u₀ ∧ v = v₀ then (if (u₀, v₀) ∈ T k then 1 else 0) else 0 := by
        by_cases hu : u = u₀ <;> by_cases hv : v = v₀
        · subst hu hv; simp [hu₀, hv₀]
        · simp [hu, hv, hv_uniq v]
        · simp [hu, hv, hu_uniq u]
        · simp [hu, hv, hu_uniq u]
      simp_rw [hterm]
      rw [Finset.sum_eq_single u₀ _ (fun h ↦ False.elim (h (Finset.mem_univ u₀))),
        Finset.sum_eq_single v₀ _ (fun h ↦ False.elim (h (Finset.mem_univ v₀)))]
      · by_cases hmem : (u₀, v₀) ∈ T k
        · simp [hmem, show ω ∈ ⋃ p ∈ T k, (A p.1 ∩ C p.2) from
            Set.mem_iUnion₂.mpr ⟨(u₀, v₀), hmem, hu₀, hv₀⟩]
        · simp [hmem, show ω ∉ ⋃ p ∈ T k, (A p.1 ∩ C p.2) from by
            simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop, not_exists, not_and]
            rintro ⟨u, v⟩ hp h1 h2; exact hmem ((hu_uniq u).mp h1 ▸ (hv_uniq v).mp h2 ▸ hp)]
      · intro v _ hv; simp [hv]
      · intro u _ hu; simp [hu]
    calc ∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * g u ω
        = (∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω * ∑ k : Fin N, ∑ v : Fin K₂,
            if (u, v) ∈ T k then c k * (C v).indicator (fun _ ↦ (1 : ℝ)) ω else 0) -
            (∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ)) ω) * m₀ := by
          simp only [g, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (∑ k : Fin N, c k * ∑ u : Fin K₁, ∑ v : Fin K₂, if (u, v) ∈ T k then
            (A u).indicator (fun _ ↦ (1 : ℝ)) ω * (C v).indicator (fun _ ↦ (1 : ℝ)) ω else 0) -
            m₀ := by
          rw [sum_indicator_partition hA.2.1 hA.2.2 ω, one_mul]; congr 1
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      _ = (∑ k : Fin N, c k * (R k).indicator (fun _ ↦ (1 : ℝ)) ω) - m₀ := by simp_rw [← hR_ind]

private lemma rhoDep_le_of_l2_approx {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ Y Z : Ω → ℝ, Measurable[mA] Y → Measurable[mB] Z → MemLp Y 2 P → MemLp Z 2 P →
      ∫ ω, Y ω ∂P = 0 → ∫ ω, Z ω ∂P = 0 → ∀ δ : ℝ, 0 < δ → ∃ Yc Zc : Ω → ℝ,
        MemLp Yc 2 P ∧ MemLp Zc 2 P ∧ (eLpNorm (Y - Yc) 2 P).toReal < δ ∧
          (eLpNorm (Z - Zc) 2 P).toReal < δ ∧
          |∫ ω, Yc ω * Zc ω ∂P| ≤ M * (eLpNorm Yc 2 P).toReal * (eLpNorm Zc 2 P).toReal) :
    rhoDep mA mB P ≤ M := by
  rw [rhoDep_eq_sSup_centered]
  refine csSup_le ⟨0, 0, 0, measurable_const, measurable_const, MemLp.zero, MemLp.zero,
    by simp, by simp, by simp⟩ ?_
  rintro _ ⟨Y, Z, hYm, hZm, hYL2, hZL2, hY0, hZ0, rfl⟩
  by_cases hden : (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal = 0
  · rw [hden, div_zero]; exact hM
  rw [div_le_iff₀ (mul_pos (ENNReal.toReal_nonneg.lt_of_ne' (left_ne_zero_of_mul hden))
    (ENNReal.toReal_nonneg.lt_of_ne' (right_ne_zero_of_mul hden)))]
  change |∫ ω, Y ω * Z ω ∂P| ≤ M * ((eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal)
  rw [← mul_assoc]
  exact abs_integral_mul_le_of_l2_approx hM hYL2 hZL2 (hstep Y Z hYm hZm hYL2 hZL2 hY0 hZ0)

/-- Two-factor Csáki–Fischer identity for `rhoDep`: if `mA₁ ⊔ mB₁` and `mA₂ ⊔ mB₂` are
independent under a probability measure `P`, then
`rhoDep (mA₁ ⊔ mA₂) (mB₁ ⊔ mB₂) P = max (rhoDep mA₁ mB₁ P) (rhoDep mA₂ mB₂ P)`. -/
theorem rhoDep_sup_eq_max {Ω : Type*} {mA₁ mA₂ mB₁ mB₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA₁ : mA₁ ≤ mΩ) (hmA₂ : mA₂ ≤ mΩ) (hmB₁ : mB₁ ≤ mΩ) (hmB₂ : mB₂ ≤ mΩ)
    (hind : ProbabilityTheory.Indep (mA₁ ⊔ mB₁) (mA₂ ⊔ mB₂) P) :
    rhoDep (mA₁ ⊔ mA₂) (mB₁ ⊔ mB₂) P = max (rhoDep mA₁ mB₁ P) (rhoDep mA₂ mB₂ P) := by
  refine le_antisymm ?_ (max_le (rhoDep_mono le_sup_left le_sup_left)
    (rhoDep_mono le_sup_right le_sup_right))
  refine rhoDep_le_of_l2_approx ((rhoDep_nonneg mA₁ mB₁ P).trans (le_max_left _ _)) ?_
  intro Y Z hYm hZm hYL2 hZL2 hY0 hZ0 δ hδ
  obtain ⟨N₁, c₁, R₁, hR₁, hY_app_L2, hY_approx⟩ := exists_setRing_linComb_eLpNorm_lt
    (sup_le hmA₁ hmA₂) (isSetRing_rectRing mA₁ mA₂) (univ_mem_rectRing mA₁ mA₂)
    (generateFrom_rectRing mA₁ mA₂) hYm hYL2 (half_pos hδ)
  obtain ⟨N₂, c₂, R₂, hR₂, hZ_app_L2, hZ_approx⟩ := exists_setRing_linComb_eLpNorm_lt
    (sup_le hmB₁ hmB₂) (isSetRing_rectRing mB₁ mB₂) (univ_mem_rectRing mB₁ mB₂)
    (generateFrom_rectRing mB₁ mB₂) hZm hZL2 (half_pos hδ)
  obtain ⟨K₁, _, _, _, A, C_A, hA, hC_A, T₁, hT₁⟩ :=
    exists_partition_repr_of_mem_rectRing mA₁ mA₂ hR₁
  obtain ⟨L₁, _, _, _, B, D_B, hB, hD_B, T₂, hT₂⟩ :=
    exists_partition_repr_of_mem_rectRing mB₁ mB₂ hR₂
  let Y_app := fun ω ↦ ∑ k : Fin N₁, c₁ k * (R₁ k).indicator (fun _ ↦ (1 : ℝ)) ω
  let Z_app := fun ω ↦ ∑ k : Fin N₂, c₂ k * (R₂ k).indicator (fun _ ↦ (1 : ℝ)) ω
  obtain ⟨hYc_L2, hYc_int, hY_diff⟩ := centered_sub_mean_approx hYL2 hY0 hY_app_L2 hY_approx
  obtain ⟨hZc_L2, hZc_int, hZ_diff⟩ := centered_sub_mean_approx hZL2 hZ0 hZ_app_L2 hZ_approx
  obtain ⟨hg_props, hYc_eq⟩ :=
    rectRing_linComb_partition_decomp (P := P) hmA₂ hA hC_A hT₁ (∫ ω, Y_app ω ∂P)
  obtain ⟨hk_props, hZc_eq⟩ :=
    rectRing_linComb_partition_decomp (P := P) hmB₂ hB hD_B hT₂ (∫ ω, Z_app ω ∂P)
  refine ⟨_, _, hYc_L2, hZc_L2, hY_diff, hZ_diff, ?_⟩
  have hYc_pt (ω) : (Y_app ω - ∫ ω', Y_app ω' ∂P) = ∑ u : Fin K₁, (A u).indicator (fun _ ↦ (1 : ℝ))
      ω * ((∑ k, ∑ v, if (u, v) ∈ T₁ k then c₁ k * (C_A v).indicator (fun _ ↦ (1 : ℝ)) ω else 0) -
        ∫ ω', Y_app ω' ∂P) := congrFun hYc_eq.symm ω
  have hZc_pt (ω) : (Z_app ω - ∫ ω', Z_app ω' ∂P) = ∑ p : Fin L₁, (B p).indicator (fun _ ↦ (1 : ℝ))
      ω * ((∑ k, ∑ v, if (p, v) ∈ T₂ k then c₂ k * (D_B v).indicator (fun _ ↦ (1 : ℝ)) ω else 0) -
        ∫ ω', Z_app ω' ∂P) := congrFun hZc_eq.symm ω
  simp only [Y_app, Z_app] at hYc_pt hZc_pt hYc_int hZc_int ⊢
  simp_rw [hYc_pt, hZc_pt] at hYc_int hZc_int ⊢
  exact abs_integral_mul_le_max_rhoDep_of_partition_sum hmA₁ hmA₂ hmB₁ hmB₂ hind hA hB
    (fun u ↦ (hg_props u).1) (fun u ↦ (hg_props u).2)
    (fun p ↦ (hk_props p).1) (fun p ↦ (hk_props p).2) hYc_int hZc_int

end TwoFactor

/-! ### 3. Finite-Set Independent Joins -/

section FiniteFinset

private lemma iSup_finset_sup_eq {Ω ι : Type*} (mA mB : ι → MeasurableSpace Ω) (s : Finset ι) :
    (⨆ i ∈ s, mA i) ⊔ (⨆ i ∈ s, mB i) = ⨆ i ∈ s, (mA i ⊔ mB i) :=
  le_antisymm (sup_le (iSup₂_le fun i hi ↦ (le_sup_left (a := mA i) (b := mB i)).trans
      (le_iSup₂ (f := fun j (_ : j ∈ s) ↦ mA j ⊔ mB j) i hi))
    (iSup₂_le fun i hi ↦ (le_sup_right (a := mA i) (b := mB i)).trans
      (le_iSup₂ (f := fun j (_ : j ∈ s) ↦ mA j ⊔ mB j) i hi)))
    (iSup₂_le fun i hi ↦ sup_le ((le_iSup₂ (f := fun j (_ : j ∈ s) ↦ mA j) i hi).trans le_sup_left)
      ((le_iSup₂ (f := fun j (_ : j ∈ s) ↦ mB j) i hi).trans le_sup_right))

private lemma indep_singleton_sup_finset {Ω ι : Type*} {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P) {a : ι} {s : Finset ι}
    (ha : a ∉ s) :
    ProbabilityTheory.Indep (mA a ⊔ mB a) ((⨆ i ∈ s, mA i) ⊔ ⨆ i ∈ s, mB i) P := by
  rw [iSup_finset_sup_eq]
  simpa only [show (⨆ i ∈ ({a} : Set ι), (mA i ⊔ mB i)) = mA a ⊔ mB a from by
      simp only [Set.mem_singleton_iff, iSup_iSup_eq_left], Finset.mem_coe] using
    ProbabilityTheory.indep_iSup_of_disjoint (fun i ↦ sup_le (hmA i) (hmB i)) hind
      (Set.disjoint_singleton_left.mpr ha)

/-- Finite-index independent-join subadditivity for `betaDep`: if `(mA i ⊔ mB i)` are mutually
independent under a probability measure `P`, then
`betaDep (⨆ i ∈ s, mA i) (⨆ i ∈ s, mB i) P ≤ ∑ i ∈ s, betaDep (mA i) (mB i) P`. -/
theorem betaDep_iSup_finset_le_sum {Ω ι : Type*} {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P) (s : Finset ι) :
    betaDep (⨆ i ∈ s, mA i) (⨆ i ∈ s, mB i) P ≤ ∑ i ∈ s, betaDep (mA i) (mB i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iSup_false, iSup_bot, Finset.sum_empty]
             exact (betaDep_bot_left ⊥ P bot_le).le
  | insert a s ha ih =>
    have hsplitA : (⨆ i ∈ insert a s, mA i) = mA a ⊔ ⨆ i ∈ s, mA i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have hsplitB : (⨆ i ∈ insert a s, mB i) = mB a ⊔ ⨆ i ∈ s, mB i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have hle := betaDep_sup_le_add (hmA a) (iSup₂_le fun i _ ↦ hmA i) (hmB a)
      (iSup₂_le fun i _ ↦ hmB i) (indep_singleton_sup_finset hmA hmB hind ha)
    rw [hsplitA, hsplitB, Finset.sum_insert ha]; linarith

/-- Finite-index Csáki–Fischer identity (`Finset.sup'` form) for `rhoDep`: for nonempty
`s : Finset ι`,
`rhoDep (⨆ i ∈ s, mA i) (⨆ i ∈ s, mB i) P = s.sup' hs (fun i ↦ rhoDep (mA i) (mB i) P)`. -/
theorem rhoDep_iSup_finset_eq_sup' {Ω ι : Type*} {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P)
    {s : Finset ι} (hs : s.Nonempty) :
    rhoDep (⨆ i ∈ s, mA i) (⨆ i ∈ s, mB i) P = s.sup' hs (fun i ↦ rhoDep (mA i) (mB i) P) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp only [Finset.mem_singleton, iSup_iSup_eq_left, Finset.sup'_singleton]
  | cons a s ha hs_ne ih =>
    have hsplitA : (⨆ i ∈ Finset.cons a s ha, mA i) = mA a ⊔ ⨆ i ∈ s, mA i := by
      simp only [Finset.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have hsplitB : (⨆ i ∈ Finset.cons a s ha, mB i) = mB a ⊔ ⨆ i ∈ s, mB i := by
      simp only [Finset.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have heq := rhoDep_sup_eq_max (hmA a) (iSup₂_le fun i _ ↦ hmA i) (hmB a)
      (iSup₂_le fun i _ ↦ hmB i) (indep_singleton_sup_finset hmA hmB hind ha)
    rw [hsplitA, hsplitB, heq, ih, Finset.sup'_cons (f := fun i ↦ rhoDep (mA i) (mB i) P)]

/-- Finite-index Csáki–Fischer identity (`iSup` form) for `rhoDep`: for nonempty `s : Finset ι`,
`rhoDep (⨆ i ∈ s, mA i) (⨆ i ∈ s, mB i) P = ⨆ i ∈ s, rhoDep (mA i) (mB i) P`. -/
theorem rhoDep_iSup_finset_eq {Ω ι : Type*} {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P)
    {s : Finset ι} (hs : s.Nonempty) :
    rhoDep (⨆ i ∈ s, mA i) (⨆ i ∈ s, mB i) P = ⨆ i ∈ s, rhoDep (mA i) (mB i) P := by
  have hι : Nonempty ι := ⟨hs.choose⟩; rw [rhoDep_iSup_finset_eq_sup' hmA hmB hind hs]
  have hsup_bdd : BddAbove (Set.range fun i : ι ↦ ⨆ (_ : i ∈ s), rhoDep (mA i) (mB i) P) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; by_cases hi : i ∈ s <;> simp [hi, rhoDep_le_one]⟩
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ ?_) (@ciSup_le ℝ ι _ hι _ _ fun i ↦ ?_)
  · rw [(ciSup_pos (f := fun _ : i ∈ s ↦ rhoDep (mA i) (mB i) P) hi).symm]
    exact le_ciSup hsup_bdd i
  · by_cases hi : i ∈ s
    · rw [ciSup_pos (f := fun _ : i ∈ s ↦ rhoDep (mA i) (mB i) P) hi]
      exact Finset.le_sup' (fun j ↦ rhoDep (mA j) (mB j) P) hi
    · rw [ciSup_neg (f := fun _ : i ∈ s ↦ rhoDep (mA i) (mB i) P) hi, Real.sSup_empty]
      exact (rhoDep_nonneg (mA hs.choose) (mB hs.choose) P).trans
        (Finset.le_sup' (fun j ↦ rhoDep (mA j) (mB j) P) hs.choose_spec)

end FiniteFinset

/-! ### 4. General Independent Joins -/

section GeneralJoins

/-- Monotonicity of `alphaDep` from `(mA i, mB i)` to `(⨆ j, mA j, ⨆ j, mB j)`. -/
theorem alphaDep_le_alphaDep_iSup {Ω ι : Type*} (mA mB : ι → MeasurableSpace Ω)
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (i : ι) :
    alphaDep (mA i) (mB i) P ≤ alphaDep (⨆ j, mA j) (⨆ j, mB j) P :=
  alphaDep_mono (le_iSup mA i) (le_iSup mB i)

/-- Monotonicity of `betaDep` from `(mA i, mB i)` to `(⨆ j, mA j, ⨆ j, mB j)`. -/
theorem betaDep_le_betaDep_iSup {Ω ι : Type*} (mA mB : ι → MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hmA : ∀ j, mA j ≤ mΩ) (hmB : ∀ j, mB j ≤ mΩ) (i : ι) :
    betaDep (mA i) (mB i) P ≤ betaDep (⨆ j, mA j) (⨆ j, mB j) P :=
  betaDep_mono (iSup_le hmA) (iSup_le hmB) (le_iSup mA i) (le_iSup mB i)

/-- Monotonicity of `rhoDep` from `(mA i, mB i)` to `(⨆ j, mA j, ⨆ j, mB j)`. -/
theorem rhoDep_le_rhoDep_iSup {Ω ι : Type*} (mA mB : ι → MeasurableSpace Ω)
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (i : ι) :
    rhoDep (mA i) (mB i) P ≤ rhoDep (⨆ j, mA j) (⨆ j, mB j) P :=
  rhoDep_mono (le_iSup mA i) (le_iSup mB i)

private lemma betaDep_iSup_le_of_finset_sum_le {Ω ι : Type*} {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P) {t : ℝ}
    (ht : ∀ s : Finset ι, ∑ i ∈ s, betaDep (mA i) (mB i) P ≤ t) :
    betaDep (⨆ i, mA i) (⨆ i, mB i) P ≤ t := by
  classical
  refine betaDep_le_of_setRing_approx (iSup_le hmA) (iSup_le hmB) (isSetRing_finsetUnionRing mA)
    (univ_mem_finsetUnionRing mA) (generateFrom_finsetUnionRing mA) (isSetRing_finsetUnionRing mB)
    (univ_mem_finsetUnionRing mB) (generateFrom_finsetUnionRing mB) ?_
  intro I J hI hJ U0 V0 hU0_ring hV0_ring
  choose sU hsU using fun i : Fin I ↦ Set.mem_iUnion.mp (hU0_ring i)
  choose sV hsV using fun j : Fin J ↦ Set.mem_iUnion.mp (hV0_ring j)
  let s : Finset ι := (Finset.univ.biUnion sU) ∪ (Finset.univ.biUnion sV)
  have hU0_s (i) : MeasurableSet[⨆ k ∈ s, mA k] (U0 i) := (iSup₂_le fun k hk ↦ le_iSup₂
    (f := fun r (_ : r ∈ s) ↦ mA r) k (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hk⟩))) _ (hsU i)
  have hV0_s (j) : MeasurableSet[⨆ k ∈ s, mB k] (V0 j) := (iSup₂_le fun k hk ↦ le_iSup₂
    (f := fun r (_ : r ∈ s) ↦ mB r) k (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hk⟩))) _ (hsV j)
  exact (le_betaDep (P := P) (iSup₂_le fun k _ ↦ hmA k) (iSup₂_le fun k _ ↦ hmB k) hI hJ
    ⟨measurableSet_disjointify _ hU0_s, pairwise_disjoint_disjointify U0, iUnion_disjointify hI U0⟩
    ⟨measurableSet_disjointify _ hV0_s, pairwise_disjoint_disjointify V0,
      iUnion_disjointify hJ V0⟩).trans ((betaDep_iSup_finset_le_sum hmA hmB hind s).trans (ht s))

/-- Arbitrary-index independent-join subadditivity for `betaDep` in `ℝ≥0∞` (unconditional). -/
theorem betaDep_iSup_le_tsum_ennreal {Ω ι : Type*} {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P) :
    ENNReal.ofReal (betaDep (⨆ i, mA i) (⨆ i, mB i) P) ≤
      ∑' i : ι, ENNReal.ofReal (betaDep (mA i) (mB i) P) := by
  set T : ℝ≥0∞ := ∑' i : ι, ENNReal.ofReal (betaDep (mA i) (mB i) P)
  by_cases hT : T = ⊤; · rw [hT]; exact le_top
  have ht_fin (s : Finset ι) : ∑ i ∈ s, betaDep (mA i) (mB i) P ≤ T.toReal := by
    have hsum_le : ∑ i ∈ s, ENNReal.ofReal (betaDep (mA i) (mB i) P) ≤ T := sum_le_tsum s
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ betaDep_nonneg (mA i) (mB i) P] at hsum_le
    have hto := ENNReal.toReal_mono hT hsum_le
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ betaDep_nonneg _ _ _)] at hto
  simpa [ENNReal.ofReal_toReal hT] using
    ENNReal.ofReal_le_ofReal (betaDep_iSup_le_of_finset_sum_le hmA hmB hind ht_fin)

/-- Countable/arbitrary-index independent-join subadditivity for `betaDep` when summable. -/
theorem betaDep_iSup_le_tsum {Ω ι : Type*} {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P)
    (hsum : Summable fun i ↦ betaDep (mA i) (mB i) P) :
    betaDep (⨆ i, mA i) (⨆ i, mB i) P ≤ ∑' i : ι, betaDep (mA i) (mB i) P := by
  have hnn := betaDep_iSup_le_tsum_ennreal hmA hmB hind
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ betaDep_nonneg (mA i) (mB i) P) hsum] at hnn
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun i ↦ betaDep_nonneg (mA i) (mB i) P)).mp hnn

/-- Csáki–Fischer theorem for arbitrary nonempty independent families. -/
theorem rhoDep_iSup_eq_iSup {Ω ι : Type*} [Nonempty ι] {mA mB : ι → MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : ∀ i, mA i ≤ mΩ) (hmB : ∀ i, mB i ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (fun i ↦ mA i ⊔ mB i) P) :
    rhoDep (⨆ i, mA i) (⨆ i, mB i) P = ⨆ i : ι, rhoDep (mA i) (mB i) P := by
  classical
  let M : ℝ := ⨆ i : ι, rhoDep (mA i) (mB i) P
  have hb_range : BddAbove (Set.range fun i : ι ↦ rhoDep (mA i) (mB i) P) :=
    ⟨1, fun _ ⟨i, hr⟩ ↦ hr ▸ rhoDep_le_one (mA i) (mB i) P⟩
  have hM_nonneg : 0 ≤ M := (rhoDep_nonneg (mA (Classical.arbitrary ι))
    (mB (Classical.arbitrary ι)) P).trans (le_ciSup hb_range (Classical.arbitrary ι))
  refine le_antisymm ?_ (ciSup_le fun i ↦ rhoDep_le_rhoDep_iSup mA mB i)
  refine rhoDep_le_of_l2_approx hM_nonneg ?_
  intro Y Z hYm hZm hYL2 hZL2 hY0 hZ0 δ hδ
  obtain ⟨N₁, c₁, R₁, hR₁, hY_app_L2, hY_approx⟩ := exists_setRing_linComb_eLpNorm_lt (iSup_le hmA)
    (isSetRing_finsetUnionRing mA) (univ_mem_finsetUnionRing mA) (generateFrom_finsetUnionRing mA)
    hYm hYL2 (half_pos hδ)
  obtain ⟨N₂, c₂, R₂, hR₂, hZ_app_L2, hZ_approx⟩ := exists_setRing_linComb_eLpNorm_lt (iSup_le hmB)
    (isSetRing_finsetUnionRing mB) (univ_mem_finsetUnionRing mB) (generateFrom_finsetUnionRing mB)
    hZm hZL2 (half_pos hδ)
  choose s₁ hs₁ using fun k : Fin N₁ ↦ Set.mem_iUnion.mp (hR₁ k)
  choose s₂ hs₂ using fun k : Fin N₂ ↦ Set.mem_iUnion.mp (hR₂ k)
  let s : Finset ι :=
    insert (Classical.arbitrary ι) ((Finset.univ.biUnion s₁) ∪ (Finset.univ.biUnion s₂))
  have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
  have hR₁_s (k) : MeasurableSet[⨆ i ∈ s, mA i] (R₁ k) := (iSup₂_le fun i hi ↦ le_iSup₂
    (f := fun j (_ : j ∈ s) ↦ mA j) i (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hi⟩)))) _ (hs₁ k)
  have hR₂_s (k) : MeasurableSet[⨆ i ∈ s, mB i] (R₂ k) := (iSup₂_le fun i hi ↦ le_iSup₂
    (f := fun j (_ : j ∈ s) ↦ mB j) i (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hi⟩)))) _ (hs₂ k)
  let Y_app := fun ω ↦ ∑ k : Fin N₁, c₁ k * (R₁ k).indicator (fun _ ↦ (1 : ℝ)) ω
  let Z_app := fun ω ↦ ∑ k : Fin N₂, c₂ k * (R₂ k).indicator (fun _ ↦ (1 : ℝ)) ω
  obtain ⟨hYc_L2, hYc_int, hY_diff⟩ := centered_sub_mean_approx hYL2 hY0 hY_app_L2 hY_approx
  obtain ⟨hZc_L2, hZc_int, hZ_diff⟩ := centered_sub_mean_approx hZL2 hZ0 hZ_app_L2 hZ_approx
  have hYc_ms : Measurable[⨆ i ∈ s, mA i] (fun ω ↦ Y_app ω - ∫ ω', Y_app ω' ∂P) :=
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
      (measurable_const.indicator (hR₁_s k))).sub measurable_const
  have hZc_ms : Measurable[⨆ i ∈ s, mB i] (fun ω ↦ Z_app ω - ∫ ω', Z_app ω' ∂P) :=
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
      (measurable_const.indicator (hR₂_s k))).sub measurable_const
  refine ⟨_, _, hYc_L2, hZc_L2, hY_diff, hZ_diff, (abs_integral_mul_le_rhoDep_mul_eLpNorm hYc_ms
    hZc_ms hYc_L2 hZc_L2 hYc_int hZc_int).trans ?_⟩
  have hrho_le : rhoDep (⨆ i ∈ s, mA i) (⨆ i ∈ s, mB i) P ≤ M := by
    rw [rhoDep_iSup_finset_eq_sup' hmA hmB hind hs_ne]
    exact Finset.sup'_le hs_ne _ fun i _ ↦ le_ciSup hb_range i
  gcongr

end GeneralJoins

end Papers.arxiv_2210_00355
