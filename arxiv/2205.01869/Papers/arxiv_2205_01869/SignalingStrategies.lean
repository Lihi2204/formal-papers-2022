module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic

/-!
# Signaling Strategies and Matroid Intersection

Formalizes Section 6.2 (lines 1879–1903) of Max Kapur and Sung-Pil Hong,
*The College Application Problem* (`arXiv:2205.01869`, 2022-05-03, English branch): signaling
priority constraints (`x_{j+} + x_{j-} ≤ 1` and `∑_{j=1}^m x_{j+} ≤ 1`), disproof of the
single-matroid claim for `m ≥ 2` and `h ≥ 2`, degenerate boundary characterization
(`m ≤ 1 ∨ h ≤ 1`), and matroid-intersection equivalence. All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `IsSignalingValid`, `IsSignalingCardFeasible`, `IsSignalingKnapsackFeasible`: signaling
  feasibility predicates on `Finset (Fin m × Bool)`.
* `not_exists_matroid_signalingCard`: disproof showing that for `m ≥ 2` and `h ≥ 2`,
  `IsSignalingCardFeasible h` is not the independent-set family of any matroid.
* `exists_matroid_signalingCard_of_le_one`: degenerate boundary sharpness (`m ≤ 1 ∨ h ≤ 1`).
* `signalingPartitionMatroid`, `signalingPartitionTruncMatroid`, `signalingEarlyMatroid`,
  `isSignalingCardFeasible_iff_inter_matroids`: exact characterization of
  `IsSignalingCardFeasible h` as the intersection of two matroids.
* `signaling_inter_matroids_benchmark`: non-vacuity witness on `m = 2, h = 2`.

## Formalization Notes

* **Section 6.2 matroid claim (lines 1893–1896)**: Adding the signaling constraints
  `x_{j+} + x_{j-} ≤ 1` (`j = 1 … m`) and `∑_{j=1}^m x_{j+} ≤ 1` to the cardinality constraint
  `|S| ≤ h` does not yield a single matroid whenever `m ≥ 2` and `h ≥ 2`: `I = {(0, true)}` and
  `J = {(0, false), (1, true)}` are feasible with `|I| < |J|`, yet neither `I ∪ {(0, false)}` nor
  `I ∪ {(1, true)}` is feasible (`not_exists_matroid_signalingCard`). Rather, the feasible sets
  are the common independent sets of two matroids: the rank-`h` truncated partition matroid
  `signalingPartitionTruncMatroid m h` and the early-decision constraint matroid
  `signalingEarlyMatroid m` (`isSignalingCardFeasible_iff_inter_matroids`).
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

section SignalingStrategies

/-- A signaling portfolio `S : Finset (Fin m × Bool)` is valid if at most one priority (`true`
for high priority / early decision, `false` for low priority / regular) is chosen per school and
at most one high-priority application is submitted overall (Eq. (1894)). -/
def IsSignalingValid {m : ℕ} (S : Finset (Fin m × Bool)) : Prop :=
  (∀ j, ¬ ((j, true) ∈ S ∧ (j, false) ∈ S)) ∧ (S.filter (fun p ↦ p.2 = true)).card ≤ 1
/-- Definitional formula for `IsSignalingValid`. -/
theorem isSignalingValid_def {m : ℕ} (S : Finset (Fin m × Bool)) :
    IsSignalingValid S =
      ((∀ j, ¬ ((j, true) ∈ S ∧ (j, false) ∈ S)) ∧
        (S.filter (fun p ↦ p.2 = true)).card ≤ 1) := rfl
/-- Characterization of `IsSignalingValid`. -/
@[simp, grind =] theorem isSignalingValid_iff {m : ℕ} (S : Finset (Fin m × Bool)) :
    IsSignalingValid S ↔
      (∀ j, ¬ ((j, true) ∈ S ∧ (j, false) ∈ S)) ∧
        (S.filter (fun p ↦ p.2 = true)).card ≤ 1 := Iff.rfl

/-- The empty signaling portfolio is valid. -/
theorem isSignalingValid_empty (m : ℕ) : IsSignalingValid (∅ : Finset (Fin m × Bool)) := by simp

/-- Hereditary closure of `IsSignalingValid`. -/
theorem IsSignalingValid.subset {m : ℕ} {A B : Finset (Fin m × Bool)} (hB : IsSignalingValid B)
    (hAB : A ⊆ B) : IsSignalingValid A := by
  rw [isSignalingValid_iff] at hB ⊢
  exact ⟨fun j hj ↦ hB.1 j ⟨hAB hj.1, hAB hj.2⟩,
    (Finset.card_le_card (Finset.filter_subset_filter _ hAB)).trans hB.2⟩

/-- Cardinality-constrained signaling feasibility: `S` is signaling-valid and `S.card ≤ h`. -/
def IsSignalingCardFeasible {m : ℕ} (h : ℕ) (S : Finset (Fin m × Bool)) : Prop :=
  IsSignalingValid S ∧ S.card ≤ h
/-- Definitional formula for `IsSignalingCardFeasible`. -/
theorem isSignalingCardFeasible_def {m : ℕ} (h : ℕ) (S : Finset (Fin m × Bool)) :
    IsSignalingCardFeasible h S = (IsSignalingValid S ∧ S.card ≤ h) := rfl
/-- Characterization of `IsSignalingCardFeasible`. -/
@[simp, grind =] theorem isSignalingCardFeasible_iff {m : ℕ} (h : ℕ)
    (S : Finset (Fin m × Bool)) :
    IsSignalingCardFeasible h S ↔ IsSignalingValid S ∧ S.card ≤ h := Iff.rfl

/-- Hereditary closure of `IsSignalingCardFeasible`. -/
theorem IsSignalingCardFeasible.subset {m h : ℕ} {A B : Finset (Fin m × Bool)}
    (hB : IsSignalingCardFeasible h B) (hAB : A ⊆ B) : IsSignalingCardFeasible h A :=
  ⟨hB.1.subset hAB, (Finset.card_le_card hAB).trans hB.2⟩

/-- Knapsack-constrained signaling feasibility: `S` is signaling-valid and `∑ p ∈ S, g p ≤ H`. -/
def IsSignalingKnapsackFeasible {m : ℕ} (g : Fin m × Bool → ℝ) (H : ℝ)
    (S : Finset (Fin m × Bool)) : Prop :=
  IsSignalingValid S ∧ ∑ p ∈ S, g p ≤ H
/-- Definitional formula for `IsSignalingKnapsackFeasible`. -/
theorem isSignalingKnapsackFeasible_def {m : ℕ} (g : Fin m × Bool → ℝ) (H : ℝ)
    (S : Finset (Fin m × Bool)) :
    IsSignalingKnapsackFeasible g H S = (IsSignalingValid S ∧ ∑ p ∈ S, g p ≤ H) := rfl
/-- Characterization of `IsSignalingKnapsackFeasible`. -/
@[simp, grind =] theorem isSignalingKnapsackFeasible_iff {m : ℕ} (g : Fin m × Bool → ℝ) (H : ℝ)
    (S : Finset (Fin m × Bool)) :
    IsSignalingKnapsackFeasible g H S ↔ IsSignalingValid S ∧ ∑ p ∈ S, g p ≤ H := Iff.rfl

/-- Unit-cost knapsack signaling feasibility coincides with cardinality signaling feasibility. -/
theorem isSignalingKnapsackFeasible_one_iff_card {m : ℕ} (h : ℕ) (S : Finset (Fin m × Bool)) :
    IsSignalingKnapsackFeasible (fun _ ↦ (1 : ℝ)) (h : ℝ) S ↔ IsSignalingCardFeasible h S := by
  rw [isSignalingKnapsackFeasible_iff, isSignalingCardFeasible_iff]; simp

/-- **Erratum disproof for Section 6.2 (lines 1893–1896)**: for all `m ≥ 2` and `h ≥ 2`, the
cardinality-constrained signaling family `IsSignalingCardFeasible h` is **not** the family of
independent sets of any matroid on `Fin m × Bool`. -/
theorem not_exists_matroid_signalingCard {m h : ℕ} (hm : 2 ≤ m) (hh : 2 ≤ h) :
    ¬ ∃ M : Matroid (Fin m × Bool),
      ∀ S : Finset (Fin m × Bool),
        M.Indep (S : Set (Fin m × Bool)) ↔ IsSignalingCardFeasible h S := by
  rintro ⟨M, hM⟩
  let j₀ : Fin m := ⟨0, by omega⟩; let j₁ : Fin m := ⟨1, by omega⟩
  have hj_ne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let I : Finset (Fin m × Bool) := {(j₀, true)}
  let J : Finset (Fin m × Bool) := {(j₀, false), (j₁, true)}
  have hI_feas : IsSignalingCardFeasible h I := by
    rw [isSignalingCardFeasible_iff, isSignalingValid_iff]
    refine ⟨⟨fun j hj ↦ ?_, (Finset.card_filter_le I _).trans (by simp [I])⟩, by simp [I]; omega⟩
    rcases hj with ⟨h1, h2⟩
    simp only [I, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    exact Bool.false_ne_true h2.2
  have hJ_feas : IsSignalingCardFeasible h J := by
    rw [isSignalingCardFeasible_iff, isSignalingValid_iff]
    have hpair_ne : (j₀, false) ≠ (j₁, true) := by simp
    refine ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
    · rcases hj with ⟨h1, h2⟩
      simp only [J, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, h1b⟩ | ⟨rfl, _⟩
      · exact Bool.false_ne_true h1b.symm
      · rcases h2 with ⟨heq, _⟩ | ⟨_, h2b⟩
        · exact hj_ne heq.symm
        · exact Bool.false_ne_true h2b
    · have hfilt : J.filter (fun p ↦ p.2 = true) = {(j₁, true)} := by
        ext p; simp only [J, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hp, hpt⟩ ↦ hp.elim (fun h ↦ by simp [h] at hpt) id,
          fun h ↦ ⟨Or.inr h, by simp [h]⟩⟩
      rw [hfilt, Finset.card_singleton]
    · rw [Finset.card_pair hpair_ne]; exact hh
  have hlt : I.card < J.card := by
    rw [Finset.card_singleton, Finset.card_pair (by simp)]; omega
  obtain ⟨e, heJ, _, hins⟩ := ((hM I).mpr hI_feas).augment_finset ((hM J).mpr hJ_feas) hlt
  have hins_feas : IsSignalingCardFeasible h (insert e I) :=
    (hM (insert e I)).mp (by simpa using hins)
  rw [isSignalingCardFeasible_iff, isSignalingValid_iff] at hins_feas
  rcases Finset.mem_insert.mp heJ with rfl | heJ'
  · exact hins_feas.1.1 j₀ ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      Finset.mem_insert_self _ _⟩
  · have he_eq : e = (j₁, true) := Finset.mem_singleton.mp heJ'; subst he_eq
    have hsub : {(j₀, true), (j₁, true)} ⊆ (insert (j₁, true) I).filter (fun p ↦ p.2 = true) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [I]
    have hcard_ge : 2 ≤ ((insert (j₁, true) I).filter (fun p ↦ p.2 = true)).card := by
      have hpair_ne : (j₀, true) ≠ (j₁, true) := fun h ↦ hj_ne (congr_arg Prod.fst h)
      simpa [Finset.card_pair hpair_ne] using Finset.card_le_card hsub
    omega

/-- Degenerate boundary sharpness: when `m ≤ 1` or `h ≤ 1`, `IsSignalingCardFeasible h` **is**
matroidal on `Fin m × Bool`. -/
theorem exists_matroid_signalingCard_of_le_one {m h : ℕ} (hmh : m ≤ 1 ∨ h ≤ 1) :
    ∃ M : Matroid (Fin m × Bool),
      ∀ S : Finset (Fin m × Bool),
        M.Indep (S : Set (Fin m × Bool)) ↔ IsSignalingCardFeasible h S := by
  refine ⟨Matroid.unifOn (Set.univ : Set (Fin m × Bool)) (min h 1), fun S ↦ ?_⟩
  rw [Matroid.unifOn_indep_iff, and_iff_right (Set.subset_univ _), Set.encard_coe_eq_coe_finsetCard,
    Nat.cast_le, isSignalingCardFeasible_iff, isSignalingValid_iff]
  have hfwd : S.card ≤ min h 1 →
      ((∀ j, ¬ ((j, true) ∈ S ∧ (j, false) ∈ S)) ∧
        (S.filter (fun p ↦ p.2 = true)).card ≤ 1) ∧ S.card ≤ h := fun hle ↦ by
    have hS1 : S.card ≤ 1 := hle.trans (Nat.min_le_right h 1)
    refine ⟨⟨fun j hj ↦ ?_, (Finset.card_filter_le S _).trans hS1⟩, hle.trans (Nat.min_le_left h 1)⟩
    have hpair : ({(j, true), (j, false)} : Finset (Fin m × Bool)) ⊆ S := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hj.1; exact hj.2]
    have h2 := (Finset.card_pair (by simp : (j, true) ≠ (j, false))).symm.trans_le
      ((Finset.card_le_card hpair).trans hS1)
    omega
  rcases hmh with hm | hh
  · refine ⟨hfwd, fun ⟨⟨hpair, _⟩, hSh⟩ ↦ le_min hSh ?_⟩
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (not_le.mp hgt)
    have hfst : a.1 = b.1 := by omega
    cases ha2 : a.2 <;> cases hb2 : b.2
    · exact hab (Prod.ext hfst (ha2.trans hb2.symm))
    · exact hpair a.1 ⟨hb2 ▸ hfst ▸ hb, ha2 ▸ ha⟩
    · exact hpair a.1 ⟨ha2 ▸ ha, hb2 ▸ hfst ▸ hb⟩
    · exact hab (Prod.ext hfst (ha2.trans hb2.symm))
  · exact ⟨hfwd, fun ⟨_, hSh⟩ ↦ le_min hSh (hSh.trans hh)⟩

/-- School-wise partition matroid on `Fin m × Bool`, allowing at most one application `(j, true)`
or `(j, false)` per school `j : Fin m`. -/
noncomputable def signalingPartitionMatroid (m : ℕ) : Matroid (Fin m × Bool) :=
  Matroid.sum' (fun _ : Fin m ↦ Matroid.unifOn (Set.univ : Set Bool) 1)

/-- Ground set of `signalingPartitionMatroid m` is `Set.univ`. -/
@[simp] theorem signalingPartitionMatroid_ground (m : ℕ) :
    (signalingPartitionMatroid m).E = Set.univ := by
  simp only [signalingPartitionMatroid, Matroid.sum'_ground_eq, Matroid.unifOn_ground]
  exact Set.ext fun ⟨j, b⟩ ↦
    ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_iUnion.mpr ⟨j, b, Set.mem_univ _, rfl⟩⟩

/-- Independence characterization of `signalingPartitionMatroid m` on sets. -/
theorem signalingPartitionMatroid_indep_iff (m : ℕ) (I : Set (Fin m × Bool)) :
    (signalingPartitionMatroid m).Indep I ↔
      ∀ j : Fin m, (Prod.mk j ⁻¹' I).encard ≤ 1 := by
  rw [signalingPartitionMatroid, Matroid.sum'_indep_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Matroid.unifOn_indep_iff, and_iff_right (Set.subset_univ _), Nat.cast_one]

/-- Independence characterization of `signalingPartitionMatroid m` on finsets. -/
theorem signalingPartitionMatroid_indep_finset_iff (m : ℕ) (S : Finset (Fin m × Bool)) :
    (signalingPartitionMatroid m).Indep (S : Set (Fin m × Bool)) ↔
      ∀ j : Fin m, ¬ ((j, true) ∈ S ∧ (j, false) ∈ S) := by
  rw [signalingPartitionMatroid_indep_iff]
  refine forall_congr' fun j ↦ ⟨?_, ?_⟩
  · rintro hle ⟨ht, hf⟩
    have hsub : ({true, false} : Set Bool) ⊆ Prod.mk j ⁻¹' (S : Set (Fin m × Bool)) :=
      fun b hb ↦ by rcases hb with rfl | rfl <;> simpa using (by assumption)
    have h2 : (2 : ℕ∞) ≤ (Prod.mk j ⁻¹' (S : Set (Fin m × Bool))).encard := by
      simpa [Set.encard_pair (by decide : true ≠ false)] using Set.encard_mono hsub
    have h12 : (2 : ℕ∞) ≤ 1 := h2.trans hle
    norm_num at h12
  · intro hnot
    by_cases ht : (j, true) ∈ S
    · have hsub : Prod.mk j ⁻¹' (S : Set (Fin m × Bool)) ⊆ {true} := fun b hb ↦ by
        cases b with
        | false => exact absurd ⟨ht, by simpa using hb⟩ hnot
        | true => exact Set.mem_singleton true
      exact (Set.encard_mono hsub).trans (by simp)
    · have hsub : Prod.mk j ⁻¹' (S : Set (Fin m × Bool)) ⊆ {false} := fun b hb ↦ by
        cases b with
        | false => exact Set.mem_singleton false
        | true => exact absurd (by simpa using hb) ht
      exact (Set.encard_mono hsub).trans (by simp)

/-- Rank-`h` truncated school-partition matroid on `Fin m × Bool`, capturing both per-school
mutual exclusion `x_{j+} + x_{j-} ≤ 1` and total portfolio cardinality `|S| ≤ h`. -/
noncomputable def signalingPartitionTruncMatroid (m h : ℕ) : Matroid (Fin m × Bool) :=
  (IndepMatroid.ofBddAugment (Set.univ : Set (Fin m × Bool))
    (fun I ↦ (signalingPartitionMatroid m).Indep I ∧ I.encard ≤ h)
    ⟨(signalingPartitionMatroid m).empty_indep, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hJ.1.subset hIJ, (Set.encard_mono hIJ).trans hJ.2⟩)
    (fun {I J} hI hJ hIJ ↦ by
      obtain ⟨e, ⟨heJ, heI⟩, hins⟩ := hI.1.exists_insert_of_encard_lt hJ.1 hIJ
      exact ⟨e, heJ, heI, hins,
        (Set.encard_insert_of_notMem heI).trans_le
          (Order.add_one_le_of_lt (hIJ.trans_le hJ.2))⟩)
    ⟨h, fun _ hI ↦ hI.2⟩ (fun _ _ ↦ Set.subset_univ _)).matroid

/-- Ground set of `signalingPartitionTruncMatroid m h` is `Set.univ`. -/
@[simp] theorem signalingPartitionTruncMatroid_ground (m h : ℕ) :
    (signalingPartitionTruncMatroid m h).E = Set.univ := rfl

/-- Independence characterization of `signalingPartitionTruncMatroid m h` on sets. -/
theorem signalingPartitionTruncMatroid_indep_iff (m h : ℕ) (I : Set (Fin m × Bool)) :
    (signalingPartitionTruncMatroid m h).Indep I ↔
      (signalingPartitionMatroid m).Indep I ∧ I.encard ≤ h := Iff.rfl

/-- Independence characterization of `signalingPartitionTruncMatroid m h` on finsets. -/
theorem signalingPartitionTruncMatroid_indep_finset_iff (m h : ℕ) (S : Finset (Fin m × Bool)) :
    (signalingPartitionTruncMatroid m h).Indep (S : Set (Fin m × Bool)) ↔
      (∀ j : Fin m, ¬ ((j, true) ∈ S ∧ (j, false) ∈ S)) ∧ S.card ≤ h := by
  rw [signalingPartitionTruncMatroid_indep_iff, signalingPartitionMatroid_indep_finset_iff,
    Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Early-decision / high-priority matroid on `Fin m × Bool`, allowing at most one element with
second coordinate `true` and arbitrary subsets of low-priority elements (`false`). -/
def signalingEarlyMatroid (m : ℕ) : Matroid (Fin m × Bool) :=
  (Matroid.unifOn {p : Fin m × Bool | p.2 = true} 1).disjointSum
    (Matroid.freeOn {p : Fin m × Bool | p.2 = false})
    (Set.disjoint_left.mpr fun p h1 h2 ↦ by
      have ht : p.2 = true := h1; have hf : p.2 = false := h2
      exact Bool.false_ne_true (hf.symm.trans ht))

/-- Ground set of `signalingEarlyMatroid m` is `Set.univ`. -/
@[simp] theorem signalingEarlyMatroid_ground (m : ℕ) :
    (signalingEarlyMatroid m).E = Set.univ := by
  rw [signalingEarlyMatroid, Matroid.disjointSum_ground_eq, Matroid.unifOn_ground,
    Matroid.freeOn_ground]
  ext p; cases p.2 <;> simp

/-- Independence characterization of `signalingEarlyMatroid m` on sets. -/
theorem signalingEarlyMatroid_indep_iff (m : ℕ) (I : Set (Fin m × Bool)) :
    (signalingEarlyMatroid m).Indep I ↔
      (I ∩ {p : Fin m × Bool | p.2 = true}).encard ≤ 1 := by
  rw [signalingEarlyMatroid, Matroid.disjointSum_indep_iff, Matroid.unifOn_indep_iff,
    Matroid.freeOn_indep_iff, Matroid.unifOn_ground, Matroid.freeOn_ground]
  have huniv : {p : Fin m × Bool | p.2 = true} ∪ {p : Fin m × Bool | p.2 = false} = Set.univ := by
    ext p; cases p.2 <;> simp
  rw [huniv, Nat.cast_one]
  simp only [Set.inter_subset_right, Set.subset_univ, true_and, and_true]

/-- Independence characterization of `signalingEarlyMatroid m` on finsets. -/
theorem signalingEarlyMatroid_indep_finset_iff (m : ℕ) (S : Finset (Fin m × Bool)) :
    (signalingEarlyMatroid m).Indep (S : Set (Fin m × Bool)) ↔
      (S.filter (fun p ↦ p.2 = true)).card ≤ 1 := by
  rw [signalingEarlyMatroid_indep_iff]
  have heq : (S : Set (Fin m × Bool)) ∩ {p : Fin m × Bool | p.2 = true} =
      ((S.filter (fun p ↦ p.2 = true) : Finset (Fin m × Bool)) : Set (Fin m × Bool)) := by
    ext p; simp
  rw [heq, Set.encard_coe_eq_coe_finsetCard, ← Nat.cast_one, Nat.cast_le]

/-- **Positive matroid-intersection characterization (Section 6.2)**: cardinality-constrained
signaling portfolios are precisely the common independent sets of `signalingPartitionTruncMatroid`
and `signalingEarlyMatroid`. -/
theorem isSignalingCardFeasible_iff_inter_matroids (m h : ℕ) (S : Finset (Fin m × Bool)) :
    IsSignalingCardFeasible h S ↔
      (signalingPartitionTruncMatroid m h).Indep (S : Set (Fin m × Bool)) ∧
        (signalingEarlyMatroid m).Indep (S : Set (Fin m × Bool)) := by
  rw [isSignalingCardFeasible_iff, isSignalingValid_iff,
    signalingPartitionTruncMatroid_indep_finset_iff, signalingEarlyMatroid_indep_finset_iff]
  tauto

/-- Non-vacuity benchmark for Section 6.2: on `m = 2`, `h = 2`, `{(0, true), (1, false)}` is
signaling-feasible and independent in both `signalingPartitionTruncMatroid` and
`signalingEarlyMatroid`. -/
theorem signaling_inter_matroids_benchmark :
    let S : Finset (Fin 2 × Bool) := {((0 : Fin 2), true), ((1 : Fin 2), false)}
    IsSignalingCardFeasible 2 S ∧
      (signalingPartitionTruncMatroid 2 2).Indep (S : Set (Fin 2 × Bool)) ∧
      (signalingEarlyMatroid 2).Indep (S : Set (Fin 2 × Bool)) := by
  intro S
  have hS : IsSignalingCardFeasible 2 S := by
    rw [isSignalingCardFeasible_iff, isSignalingValid_iff]
    refine ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
    · fin_cases j <;> simp_all [S]
    · have hfilt : S.filter (fun p ↦ p.2 = true) = {(0, true)} := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hp, hpt⟩ ↦ hp.elim id (fun h ↦ by simp [h] at hpt),
          fun h ↦ ⟨Or.inl h, by simp [h]⟩⟩
      rw [hfilt, Finset.card_singleton]
    · rw [Finset.card_pair (by simp)]
  exact ⟨hS, (isSignalingCardFeasible_iff_inter_matroids 2 2 S).mp hS⟩

end SignalingStrategies

end Papers.arxiv_2205_01869
