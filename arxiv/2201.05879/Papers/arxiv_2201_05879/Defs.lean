module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, Alexei Vernitski,
   "Orientation-preserving and orientation-reversing mappings: a new description",
   arXiv:2201.05879v1, https://arxiv.org/abs/2201.05879v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cyclic Sequences, Orientation Mappings, and Circle Chords

This module formalizes the sequence-orientation foundations, Section 1 algebraic identities, and
Section 3 Euclidean circle-chord definitions from Peter M. Higgins and Alexei Vernitski,
*Orientation-preserving and orientation-reversing mappings: a new description*
(`arXiv:2201.05879v1`).

## Main declarations

- `Papers.arxiv_2201_05879.isRotated_iff_exists_fin`, `Papers.arxiv_2201_05879.IsCyclicSeq`,
  `Papers.arxiv_2201_05879.IsAntiCyclicSeq`, `Papers.arxiv_2201_05879.IsOrientedSeq`,
  `Papers.arxiv_2201_05879.IsUniquelyOrientedSeq`, `Papers.arxiv_2201_05879.SameOrientation`,
  `uniquelyOrientedSetoid`: modulo-$t$ cyclic-variant indexing for `List.IsRotated`,
  cyclic/anti-cyclic/oriented/uniquely oriented sequences, and the same-orientation setoid.
- `Papers.arxiv_2201_05879.isCyclicSeq_iff_exists_isRotated_isChain`,
  `Papers.arxiv_2201_05879.isAntiCyclicSeq_iff_exists_isRotated_isChain`,
  `Papers.arxiv_2201_05879.IsCyclicSeq.sublist`, `Papers.arxiv_2201_05879.IsAntiCyclicSeq.sublist`,
  `IsOrientedSeq.sublist`: chain characterizations and subsequence inheritance.
- `IsOrientationPreserving`, `IsOrientationReversing`,
  `orientationPreservingSet`, `orientationReversingSet`,
  `orientationSet`, `orientationPreservingSubmonoid`,
  `Papers.arxiv_2201_05879.orientationSubmonoid`,
  `Papers.arxiv_2201_05879.orientationReversingSet_eq_univ_of_le_two`,
  `Papers.arxiv_2201_05879.mulClosed_orientationReversingSet_of_le_two`,
  `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet`,
  `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet_iff`,
  `Papers.arxiv_2201_05879.sameOrientation_map_of_isOrientationPreserving`,
  `sameOrientation_map_reverse_of_isOrientationReversing`: orientation-preserving and
  orientation-reversing transformations on $\mathrm{Fin}\,n$, action on oriented sequences, and
  submonoid / pointwise product structure.
- `circleVertex`, `circleChord`, `HasChordProperty`:
  clockwise unit-circle vertices in $\mathbb{R}^2$, Euclidean chords, and the chord property.

## Source correspondence

- `Orientation-preserving-version-January-2022.tex`, Section 1
  (lines 50–76, 91, 98–99): `List.IsRotated`, `Papers.arxiv_2201_05879.isRotated_iff_exists_fin`,
  `Papers.arxiv_2201_05879.IsCyclicSeq`, `Papers.arxiv_2201_05879.IsAntiCyclicSeq`,
  `Papers.arxiv_2201_05879.IsOrientedSeq`, `Papers.arxiv_2201_05879.IsUniquelyOrientedSeq`,
  `Papers.arxiv_2201_05879.SameOrientation`, `Papers.arxiv_2201_05879.uniquelyOrientedSetoid`,
  `Papers.arxiv_2201_05879.isCyclicSeq_iff_exists_isRotated_isChain`,
  `Papers.arxiv_2201_05879.isAntiCyclicSeq_iff_exists_isRotated_isChain`,
  `Papers.arxiv_2201_05879.IsCyclicSeq.sublist`,
  `Papers.arxiv_2201_05879.isCyclicSeq_iff_isAntiCyclicSeq_of_card_toFinset_le_two`,
  `Papers.arxiv_2201_05879.sameOrientation_of_isRotated`.
- `Orientation-preserving-version-January-2022.tex`, Section 1,
  Definition 1, Lemma 2, and lines 77–108:
  `IsOrientationPreserving`, `IsOrientationReversing`,
  `orientationPreservingSet`, `orientationReversingSet`,
  `Papers.arxiv_2201_05879.orientationSet`,
  `Papers.arxiv_2201_05879.sameOrientation_map_of_isOrientationPreserving`,
  `Papers.arxiv_2201_05879.sameOrientation_map_reverse_of_isOrientationReversing`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_isAntiCyclicSeq`,
  `Papers.arxiv_2201_05879.orientationPreservingSubmonoid`,
  `Papers.arxiv_2201_05879.orientationReversingSet_eq_univ_of_le_two`,
  `Papers.arxiv_2201_05879.mulClosed_orientationReversingSet_of_le_two`,
  `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet`,
  `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet_iff`,
  `Papers.arxiv_2201_05879.orientationReversingSet_mul_self`,
  `Papers.arxiv_2201_05879.orientationReversingSet_mul_orientationPreservingSet`,
  `Papers.arxiv_2201_05879.orientationPreservingSet_mul_orientationReversingSet`,
  `Papers.arxiv_2201_05879.orientationPreservingSet_inter_orientationReversingSet`,
  `Papers.arxiv_2201_05879.orientationSubmonoid`.
- `Orientation-preserving-version-January-2022.tex`, Section 3,
  Definition 4 (lines 180–186, 200–203): `Papers.arxiv_2201_05879.circleVertex`,
  `Papers.arxiv_2201_05879.circleChord`, `Papers.arxiv_2201_05879.HasChordProperty`.
-/

public section

namespace Papers.arxiv_2201_05879

/-! ### Cyclic variants of finite sequences -/

section IsRotated

variable {α : Type*}

/-- For a nonempty list $S = (a_0, \dots, a_{t-1})$, $T$ is a cyclic variant (`List.IsRotated`) of
$S$ if and only if $T = \mathrm{rotate}(S, i + 1) = (a_{i+1}, a_{i+2}, \dots, a_i)$ for some
$0 \le i < t$. -/
theorem isRotated_iff_exists_fin {S T : List α} (hS : S ≠ []) :
    S.IsRotated T ↔ ∃ i : Fin S.length, S.rotate (i.val + 1) = T := by
  have hpos : 0 < S.length := List.length_pos_iff.mpr hS
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.val + 1, hi⟩⟩
  rw [← List.rotate_mod S k] at hk
  have hmod : k % S.length < S.length := Nat.mod_lt k hpos
  rcases Nat.eq_zero_or_pos (k % S.length) with h0 | hgt
  · refine ⟨⟨S.length - 1, by omega⟩, ?_⟩
    rw [Nat.sub_add_cancel hpos, List.rotate_length]; simpa [h0] using hk
  · exact ⟨⟨k % S.length - 1, by omega⟩, by rwa [Nat.sub_add_cancel hgt]⟩

end IsRotated

/-! ### Sequence orientation over a preorder -/

section Preorder

variable {α : Type*} [Preorder α]

/-- A sequence $S = (a_0, \dots, a_{t-1})$ is *cyclic* if there is at most one index
$i \in \{0, \dots, t - 1\}$ such that $a_{(i + 1) \bmod t} < a_i$. -/
@[expose] def IsCyclicSeq (S : List α) : Prop :=
  Set.Subsingleton {i : Fin S.length | S[(i.val + 1) % S.length]'(Nat.mod_lt _ i.pos) < S[i.val]}
lemma isCyclicSeq_def (S : List α) :
    IsCyclicSeq S = Set.Subsingleton
      {i : Fin S.length | S[(i.val + 1) % S.length]'(Nat.mod_lt _ i.pos) < S[i.val]} := rfl
@[grind =] lemma isCyclicSeq_iff {S : List α} :
    IsCyclicSeq S ↔ Set.Subsingleton
      {i : Fin S.length | S[(i.val + 1) % S.length]'(Nat.mod_lt _ i.pos) < S[i.val]} := Iff.rfl
/-- A sequence $S = (a_0, \dots, a_{t-1})$ is *anti-cyclic* if there is at most one index
$i \in \{0, \dots, t - 1\}$ such that $a_i < a_{(i + 1) \bmod t}$. -/
@[expose] def IsAntiCyclicSeq (S : List α) : Prop :=
  Set.Subsingleton {i : Fin S.length | S[i.val] < S[(i.val + 1) % S.length]'(Nat.mod_lt _ i.pos)}
lemma isAntiCyclicSeq_def (S : List α) :
    IsAntiCyclicSeq S = Set.Subsingleton
      {i : Fin S.length | S[i.val] < S[(i.val + 1) % S.length]'(Nat.mod_lt _ i.pos)} := rfl
@[grind =] lemma isAntiCyclicSeq_iff {S : List α} :
    IsAntiCyclicSeq S ↔ Set.Subsingleton
      {i : Fin S.length | S[i.val] < S[(i.val + 1) % S.length]'(Nat.mod_lt _ i.pos)} := Iff.rfl
/-- A sequence $S$ is *oriented* if it is cyclic or anti-cyclic. -/
@[expose] def IsOrientedSeq (S : List α) : Prop := IsCyclicSeq S ∨ IsAntiCyclicSeq S
lemma isOrientedSeq_def (S : List α) : IsOrientedSeq S = (IsCyclicSeq S ∨ IsAntiCyclicSeq S) := rfl
@[grind =] lemma isOrientedSeq_iff {S : List α} :
    IsOrientedSeq S ↔ IsCyclicSeq S ∨ IsAntiCyclicSeq S := Iff.rfl
/-- A sequence $S$ is *uniquely oriented* if it is cyclic and not anti-cyclic, or anti-cyclic and
not cyclic. -/
@[expose] def IsUniquelyOrientedSeq (S : List α) : Prop :=
  (IsCyclicSeq S ∧ ¬ IsAntiCyclicSeq S) ∨ (IsAntiCyclicSeq S ∧ ¬ IsCyclicSeq S)
lemma isUniquelyOrientedSeq_def (S : List α) :
    IsUniquelyOrientedSeq S =
      ((IsCyclicSeq S ∧ ¬ IsAntiCyclicSeq S) ∨ (IsAntiCyclicSeq S ∧ ¬ IsCyclicSeq S)) := rfl
@[grind =] lemma isUniquelyOrientedSeq_iff {S : List α} :
    IsUniquelyOrientedSeq S ↔
      (IsCyclicSeq S ∧ ¬ IsAntiCyclicSeq S) ∨ (IsAntiCyclicSeq S ∧ ¬ IsCyclicSeq S) := Iff.rfl
/-- Two uniquely oriented sequences $S$ and $T$ have the *same orientation* ($S \sim T$) if both
are cyclic and not anti-cyclic, or both are anti-cyclic and not cyclic. -/
@[expose] def SameOrientation (S T : List α) : Prop :=
  (IsCyclicSeq S ∧ ¬ IsAntiCyclicSeq S ∧ IsCyclicSeq T ∧ ¬ IsAntiCyclicSeq T) ∨
    (IsAntiCyclicSeq S ∧ ¬ IsCyclicSeq S ∧ IsAntiCyclicSeq T ∧ ¬ IsCyclicSeq T)
lemma sameOrientation_def (S T : List α) :
    SameOrientation S T =
      ((IsCyclicSeq S ∧ ¬ IsAntiCyclicSeq S ∧ IsCyclicSeq T ∧ ¬ IsAntiCyclicSeq T) ∨
        (IsAntiCyclicSeq S ∧ ¬ IsCyclicSeq S ∧ IsAntiCyclicSeq T ∧ ¬ IsCyclicSeq T)) := rfl
@[simp, grind =] lemma sameOrientation_iff {S T : List α} :
    SameOrientation S T ↔
      (IsCyclicSeq S ∧ ¬ IsAntiCyclicSeq S ∧ IsCyclicSeq T ∧ ¬ IsAntiCyclicSeq T) ∨
        (IsAntiCyclicSeq S ∧ ¬ IsCyclicSeq S ∧ IsAntiCyclicSeq T ∧ ¬ IsCyclicSeq T) := Iff.rfl

/-- Symmetry of `SameOrientation`. -/
lemma SameOrientation.symm {S T : List α} (h : SameOrientation S T) : SameOrientation T S :=
  h.imp (fun ⟨a, b, c, d⟩ ↦ ⟨c, d, a, b⟩) (fun ⟨a, b, c, d⟩ ↦ ⟨c, d, a, b⟩)
/-- Transitivity of `SameOrientation`. -/
lemma SameOrientation.trans {R S T : List α} (h₁ : SameOrientation R S)
    (h₂ : SameOrientation S T) : SameOrientation R T := by
  rcases h₁ with ⟨hcR, haR, _, haS⟩ | ⟨haR, hcR, _, hcS⟩ <;>
    rcases h₂ with ⟨hcS', _, hcT, haT⟩ | ⟨haS', _, haT, hcT⟩
  · exact Or.inl ⟨hcR, haR, hcT, haT⟩
  · exact absurd haS' haS
  · exact absurd hcS' hcS
  · exact Or.inr ⟨haR, hcR, haT, hcT⟩
/-- Left projection from `SameOrientation` to `IsUniquelyOrientedSeq`. -/
lemma SameOrientation.isUniquelyOrientedSeq_left {S T : List α} (h : SameOrientation S T) :
    IsUniquelyOrientedSeq S := h.imp (fun ⟨a, b, _, _⟩ ↦ ⟨a, b⟩) (fun ⟨a, b, _, _⟩ ↦ ⟨a, b⟩)
/-- Right projection from `SameOrientation` to `IsUniquelyOrientedSeq`. -/
lemma SameOrientation.isUniquelyOrientedSeq_right {S T : List α} (h : SameOrientation S T) :
    IsUniquelyOrientedSeq T := h.symm.isUniquelyOrientedSeq_left

variable (α) in
/-- Equivalence relation (`Setoid`) on the subtype of uniquely oriented sequences identifying two
sequences whenever they have the same orientation. -/
@[expose] def uniquelyOrientedSetoid : Setoid {S : List α // IsUniquelyOrientedSeq S} where
  r S T := SameOrientation S.1 T.1
  iseqv :=
    { refl := fun ⟨_, hS⟩ ↦ hS.imp (fun ⟨a, b⟩ ↦ ⟨a, b, a, b⟩) (fun ⟨a, b⟩ ↦ ⟨a, b, a, b⟩)
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

variable (α) in
lemma uniquelyOrientedSetoid_def :
    (uniquelyOrientedSetoid α).r = fun S T ↦ SameOrientation S.1 T.1 := rfl
@[simp, grind =] lemma uniquelyOrientedSetoid_r_iff
    {S T : {S : List α // IsUniquelyOrientedSeq S}} :
    (uniquelyOrientedSetoid α).r S T ↔ SameOrientation S.1 T.1 := Iff.rfl

private lemma isAntiCyclicSeq_iff_toDual {S : List α} :
    IsAntiCyclicSeq S ↔ IsCyclicSeq (S.map OrderDual.toDual) :=
  ⟨fun h i hi j hj ↦ Fin.ext (congrArg (Fin.val : Fin S.length → ℕ)
    (h (x := ⟨i.1, by simpa using i.2⟩) (by simpa using hi)
      (y := ⟨j.1, by simpa using j.2⟩) (by simpa using hj))),
   fun h i hi j hj ↦ Fin.ext (congrArg (Fin.val : Fin (S.map OrderDual.toDual).length → ℕ)
    (h (x := ⟨i.1, by simp⟩) (by simpa using hi)
      (y := ⟨j.1, by simp⟩) (by simpa using hj)))⟩

end Preorder

/-! ### Monotonic cyclic variants, rotation, reversal, subsequences, and cardinality -/

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- Over a linear order, $S$ is cyclic if and only if some rotation `S.rotate k` is
non-decreasing. -/
theorem isCyclicSeq_iff_exists_rotate_isChain (S : List α) :
    IsCyclicSeq S ↔ ∃ k : ℕ, (S.rotate k).IsChain (· ≤ ·) := by
  by_cases hne : S = []
  · subst hne; exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ i ↦ Fin.elim0 i⟩
  have hn : 0 < S.length := List.length_pos_iff.mpr hne
  refine ⟨fun hS ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · by_cases hempty :
        ∃ i₀ : Fin S.length, S[(i₀.val + 1) % S.length]'(Nat.mod_lt _ i₀.pos) < S[i₀.val]
    · obtain ⟨i₀, hi₀⟩ := hempty
      refine ⟨i₀.val + 1, List.isChain_iff_getElem.mpr fun j hj ↦ ?_⟩
      rw [List.length_rotate] at hj
      rw [List.getElem_rotate, List.getElem_rotate, ← not_lt]
      intro hlt
      have hmod : ((j + (i₀.val + 1)) % S.length + 1) % S.length =
          (j + 1 + (i₀.val + 1)) % S.length := by rw [Nat.mod_add_mod]; congr 1; omega
      have hval : (j + (i₀.val + 1)) % S.length = i₀.val := congrArg Fin.val
        (hS (x := ⟨(j + (i₀.val + 1)) % S.length, Nat.mod_lt _ hn⟩)
          (by simpa only [Set.mem_ofPred_eq, hmod] using hlt) hi₀)
      rcases lt_or_ge (j + (i₀.val + 1)) S.length with h1 | h2
      · rw [Nat.mod_eq_of_lt h1] at hval; omega
      · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · push Not at hempty
      refine ⟨0, ?_⟩; rw [List.rotate_zero]
      exact List.isChain_iff_getElem.mpr fun j hj ↦ by
        simpa [Nat.mod_eq_of_lt hj] using hempty ⟨j, by omega⟩
  · rw [List.isChain_iff_getElem] at hk
    have hpos_val : ∀ i : Fin S.length,
        S[(i.val + 1) % S.length]'(Nat.mod_lt _ i.pos) < S[i.val] →
          i.val = (S.length - 1 + k) % S.length := by
      intro i hi
      let km := k % S.length
      have hkm : km < S.length := Nat.mod_lt k hn
      let j := if km ≤ i.val then i.val - km else i.val + S.length - km
      have hjk : (j + k) % S.length = i.val := by
        rw [← Nat.add_mod_mod]; change (j + km) % S.length = i.val; dsimp [j]
        split_ifs with hle
        · rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt i.2]
        · rw [show i.val + S.length - km + km = i.val + S.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      by_cases hj1 : j + 1 < S.length
      · have hstep := hk j (by rwa [List.length_rotate])
        rw [List.getElem_rotate, List.getElem_rotate] at hstep
        have hjk1 : (j + 1 + k) % S.length = (i.val + 1) % S.length := by
          rw [show j + 1 + k = j + k + 1 by omega, ← Nat.mod_add_mod, hjk]
        simp only [hjk, hjk1] at hstep; exact absurd hi (not_lt_of_ge hstep)
      · have hj_lt : j < S.length := by dsimp [j]; split_ifs <;> omega
        rwa [show j = S.length - 1 by omega, eq_comm] at hjk
    exact fun i₁ hi₁ i₂ hi₂ ↦ Fin.ext ((hpos_val i₁ hi₁).trans (hpos_val i₂ hi₂).symm)

/-- Over a linear order, $S$ is cyclic if and only if some cyclic variant (`List.IsRotated`) of $S$
is non-decreasing. -/
theorem isCyclicSeq_iff_exists_isRotated_isChain (S : List α) :
    IsCyclicSeq S ↔ ∃ T, S.IsRotated T ∧ T.IsChain (· ≤ ·) := by
  rw [isCyclicSeq_iff_exists_rotate_isChain]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨S.rotate k, ⟨k, rfl⟩, hk⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩
/-- Over a linear order, $S$ is anti-cyclic if and only if some rotation `S.rotate k` is
non-increasing. -/
theorem isAntiCyclicSeq_iff_exists_rotate_isChain (S : List α) :
    IsAntiCyclicSeq S ↔ ∃ k : ℕ, (S.rotate k).IsChain (· ≥ ·) := by
  rw [isAntiCyclicSeq_iff_toDual, isCyclicSeq_iff_exists_rotate_isChain]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rwa [← List.map_rotate, List.isChain_map] at hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rwa [← List.map_rotate, List.isChain_map]⟩⟩
/-- Over a linear order, $S$ is anti-cyclic if and only if some cyclic variant (`List.IsRotated`)
of $S$ is non-increasing. -/
theorem isAntiCyclicSeq_iff_exists_isRotated_isChain (S : List α) :
    IsAntiCyclicSeq S ↔ ∃ T, S.IsRotated T ∧ T.IsChain (· ≥ ·) := by
  rw [isAntiCyclicSeq_iff_exists_rotate_isChain]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨S.rotate k, ⟨k, rfl⟩, hk⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩

@[simp] lemma isCyclicSeq_nil : IsCyclicSeq ([] : List α) :=
  (isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp⟩
@[simp] lemma isAntiCyclicSeq_nil : IsAntiCyclicSeq ([] : List α) :=
  (isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp⟩
@[simp] lemma isOrientedSeq_nil : IsOrientedSeq ([] : List α) := Or.inl isCyclicSeq_nil
@[simp] lemma isCyclicSeq_singleton (a : α) : IsCyclicSeq [a] :=
  (isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp⟩
@[simp] lemma isAntiCyclicSeq_singleton (a : α) : IsAntiCyclicSeq [a] :=
  (isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp⟩
@[simp] lemma isOrientedSeq_singleton (a : α) : IsOrientedSeq [a] :=
  Or.inl (isCyclicSeq_singleton a)
@[simp] lemma isCyclicSeq_pair (a b : α) : IsCyclicSeq [a, b] := by
  rw [isCyclicSeq_iff_exists_rotate_isChain]
  exact (le_total a b).elim (fun h ↦ ⟨0, by simpa using h⟩) (fun h ↦ ⟨1, by simpa using h⟩)
@[simp] lemma isAntiCyclicSeq_pair (a b : α) : IsAntiCyclicSeq [a, b] := by
  rw [isAntiCyclicSeq_iff_exists_rotate_isChain]
  exact (le_total b a).elim (fun h ↦ ⟨0, by simpa using h⟩) (fun h ↦ ⟨1, by simpa using h⟩)
@[simp] lemma isOrientedSeq_pair (a b : α) : IsOrientedSeq [a, b] := Or.inl (isCyclicSeq_pair a b)

/-- Every three-element sequence over a linear order is oriented. -/
theorem isOrientedSeq_triple (a b c : α) : IsOrientedSeq [a, b, c] := by
  rcases le_total a b with hab | hba <;>
    rcases le_total b c with hbc | hcb <;>
    rcases le_total c a with hca | hac
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hab, hbc]⟩)
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hab, hbc]⟩)
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨2, by simp [hca, hab]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨1, by simp [hcb, hac]⟩)
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨1, by simp [hbc, hca]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨2, by simp [hba, hac]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hba, hcb]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hba, hcb]⟩)

@[simp] lemma isCyclicSeq_rotate_iff (S : List α) (k : ℕ) :
    IsCyclicSeq (S.rotate k) ↔ IsCyclicSeq S := by
  rw [isCyclicSeq_iff_exists_rotate_isChain, isCyclicSeq_iff_exists_rotate_isChain]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨k + m, by rwa [← List.rotate_rotate]⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := List.IsRotated.forall S k
  exact ⟨r + m, by rwa [← List.rotate_rotate, hr]⟩
@[simp] lemma isAntiCyclicSeq_rotate_iff (S : List α) (k : ℕ) :
    IsAntiCyclicSeq (S.rotate k) ↔ IsAntiCyclicSeq S := by
  rw [isAntiCyclicSeq_iff_toDual, List.map_rotate, isCyclicSeq_rotate_iff,
    ← isAntiCyclicSeq_iff_toDual]
@[simp] lemma isOrientedSeq_rotate_iff (S : List α) (k : ℕ) :
    IsOrientedSeq (S.rotate k) ↔ IsOrientedSeq S := by simp [IsOrientedSeq]
@[simp] lemma isUniquelyOrientedSeq_rotate_iff (S : List α) (k : ℕ) :
    IsUniquelyOrientedSeq (S.rotate k) ↔ IsUniquelyOrientedSeq S := by simp [IsUniquelyOrientedSeq]

/-- Cyclic variants (`List.IsRotated`) preserve and reflect `IsCyclicSeq`. -/
lemma isCyclicSeq_iff_of_isRotated {S T : List α} (h : S.IsRotated T) :
    IsCyclicSeq S ↔ IsCyclicSeq T := by
  obtain ⟨k, rfl⟩ := h; exact (isCyclicSeq_rotate_iff S k).symm
/-- Cyclic variants (`List.IsRotated`) preserve and reflect `IsAntiCyclicSeq`. -/
lemma isAntiCyclicSeq_iff_of_isRotated {S T : List α} (h : S.IsRotated T) :
    IsAntiCyclicSeq S ↔ IsAntiCyclicSeq T := by
  obtain ⟨k, rfl⟩ := h; exact (isAntiCyclicSeq_rotate_iff S k).symm
/-- Cyclic variants (`List.IsRotated`) preserve and reflect `IsOrientedSeq`. -/
lemma isOrientedSeq_iff_of_isRotated {S T : List α} (h : S.IsRotated T) :
    IsOrientedSeq S ↔ IsOrientedSeq T := by
  obtain ⟨k, rfl⟩ := h; exact (isOrientedSeq_rotate_iff S k).symm
/-- Cyclic variants (`List.IsRotated`) preserve and reflect `IsUniquelyOrientedSeq`. -/
lemma isUniquelyOrientedSeq_iff_of_isRotated {S T : List α} (h : S.IsRotated T) :
    IsUniquelyOrientedSeq S ↔ IsUniquelyOrientedSeq T := by
  obtain ⟨k, rfl⟩ := h; exact (isUniquelyOrientedSeq_rotate_iff S k).symm

/-- Every cyclic variant (`List.IsRotated`) of a uniquely oriented sequence has the same
orientation as the original sequence. -/
theorem sameOrientation_of_isRotated {S T : List α} (hS : IsUniquelyOrientedSeq S)
    (hT : S.IsRotated T) : SameOrientation S T :=
  hS.imp (fun ⟨hc, ha⟩ ↦ ⟨hc, ha, (isCyclicSeq_iff_of_isRotated hT).mp hc,
      mt (isAntiCyclicSeq_iff_of_isRotated hT).mpr ha⟩)
    (fun ⟨ha, hc⟩ ↦ ⟨ha, hc, (isAntiCyclicSeq_iff_of_isRotated hT).mp ha,
      mt (isCyclicSeq_iff_of_isRotated hT).mpr hc⟩)

@[simp] lemma isCyclicSeq_reverse_iff (S : List α) :
    IsCyclicSeq S.reverse ↔ IsAntiCyclicSeq S := by
  rw [isCyclicSeq_iff_exists_isRotated_isChain, isAntiCyclicSeq_iff_exists_isRotated_isChain]
  refine ⟨fun ⟨T, hT, hchain⟩ ↦
    ⟨T.reverse, by simpa using hT.reverse, List.isChain_reverse.mp (by simpa using hchain)⟩,
    fun ⟨T, hT, hchain⟩ ↦ ⟨T.reverse, hT.reverse, List.isChain_reverse.mpr hchain⟩⟩

@[simp] lemma isAntiCyclicSeq_reverse_iff (S : List α) :
    IsAntiCyclicSeq S.reverse ↔ IsCyclicSeq S := by
  rw [← isCyclicSeq_reverse_iff, List.reverse_reverse]

@[simp] lemma isOrientedSeq_reverse_iff (S : List α) :
    IsOrientedSeq S.reverse ↔ IsOrientedSeq S := by
  rw [isOrientedSeq_iff, isOrientedSeq_iff, isCyclicSeq_reverse_iff, isAntiCyclicSeq_reverse_iff,
    or_comm]

/-- Subsequences (`List.Sublist`) of a cyclic sequence are cyclic. -/
theorem IsCyclicSeq.sublist {S T : List α} (hS : IsCyclicSeq S) (hTS : T.Sublist S) :
    IsCyclicSeq T := by
  by_cases hne : S = []
  · subst hne; cases List.sublist_nil.mp hTS; simp
  obtain ⟨k, hk⟩ := (isCyclicSeq_iff_exists_rotate_isChain S).mp hS
  let m := k % S.length
  have hm : m ≤ S.length := Nat.le_of_lt (Nat.mod_lt k (List.length_pos_iff.mpr hne))
  rw [← List.rotate_mod S k] at hk
  obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := List.sublist_append_iff.mp (List.take_append_drop m S ▸ hTS)
  have hsub : (t₂ ++ t₁).Sublist (S.rotate m) := by
    simpa [List.rotate_eq_drop_append_take hm] using ht₂.append ht₁
  exact (isCyclicSeq_iff_exists_isRotated_isChain _).mpr
    ⟨t₂ ++ t₁, List.isRotated_append, hk.sublist hsub⟩

/-- Subsequences (`List.Sublist`) of an anti-cyclic sequence are anti-cyclic. -/
theorem IsAntiCyclicSeq.sublist {S T : List α} (hS : IsAntiCyclicSeq S) (hTS : T.Sublist S) :
    IsAntiCyclicSeq T := by
  rw [← isCyclicSeq_reverse_iff] at hS ⊢; exact hS.sublist (List.reverse_sublist.mpr hTS)

/-- Subsequences (`List.Sublist`) of an oriented sequence are oriented. -/
theorem IsOrientedSeq.sublist {S T : List α} (hS : IsOrientedSeq S) (hTS : T.Sublist S) :
    IsOrientedSeq T := hS.imp (·.sublist hTS) (·.sublist hTS)

private lemma dedup_pairwise_lt_of_isChain {T : List α}
    (hchain : T.IsChain (· ≤ ·)) : T.dedup.Pairwise (· < ·) :=
  List.Pairwise.imp₂ (fun _ _ hle hne ↦ lt_of_le_of_ne hle hne)
    ((List.isChain_iff_pairwise.mp hchain).sublist (List.dedup_sublist T)) (List.nodup_dedup T)

/-- A sequence over a linear order that is simultaneously cyclic and anti-cyclic contains at most
two distinct elements. -/
theorem card_toFinset_le_two_of_isCyclicSeq_of_isAntiCyclicSeq {S : List α}
    (hc : IsCyclicSeq S) (ha : IsAntiCyclicSeq S) : S.toFinset.card ≤ 2 := by
  obtain ⟨T, hST, hchain⟩ := (isCyclicSeq_iff_exists_isRotated_isChain S).mp hc
  rw [show S.toFinset = T.toFinset by ext; simp [hST.mem_iff], ← List.toFinset_dedup,
    List.toFinset_card_of_nodup (List.nodup_dedup T)]
  have haD : IsAntiCyclicSeq T.dedup :=
    ((isAntiCyclicSeq_iff_of_isRotated hST).mp ha).sublist (List.dedup_sublist T)
  have hlt := List.pairwise_iff_getElem.mp (dedup_pairwise_lt_of_isChain hchain)
  by_contra hgt
  have h01 : T.dedup[0]'(by omega) <
      T.dedup[(0 + 1) % T.dedup.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < T.dedup.length)]
    exact hlt 0 1 (by omega) (by omega) (by omega)
  have h12 : T.dedup[1]'(by omega) <
      T.dedup[(1 + 1) % T.dedup.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [Nat.mod_eq_of_lt (by omega : 2 < T.dedup.length)]
    exact hlt 1 2 (by omega) (by omega) (by omega)
  exact absurd (congrArg Fin.val (haD (x := ⟨0, by omega⟩) h01 (y := ⟨1, by omega⟩) h12)) (by simp)

private lemma isAntiCyclicSeq_of_isCyclicSeq_of_card_toFinset_le_two
    {S : List α} (h : S.toFinset.card ≤ 2) (hc : IsCyclicSeq S) : IsAntiCyclicSeq S := by
  obtain ⟨T, hST, hchain⟩ := (isCyclicSeq_iff_exists_isRotated_isChain S).mp hc
  rw [isAntiCyclicSeq_iff_of_isRotated hST]
  rw [show S.toFinset = T.toFinset by ext; simp [hST.mem_iff]] at h
  have hmono : ∀ ⦃u v : ℕ⦄ (hu : u < T.length) (hv : v < T.length), u ≤ v → T[u] ≤ T[v] := by
    intro u v hu hv huv; rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hchain) u v hu hv hlt
  have hlt_len : ∀ i : Fin T.length,
      T[i.val] < T[(i.val + 1) % T.length]'(Nat.mod_lt _ i.pos) → i.val + 1 < T.length := by
    intro i hi; by_contra hge
    simp only [show i.val + 1 = T.length by omega, Nat.mod_self] at hi
    exact not_lt_of_ge (hmono i.pos i.2 (Nat.zero_le _)) hi
  intro i₁ hi₁ i₂ hi₂
  by_contra hne; change i₁ ≠ i₂ at hne
  wlog hlt : i₁.val < i₂.val generalizing i₁ i₂
  · exact this hi₂ hi₁ (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
  have h1 : i₁.val + 1 < T.length := hlt_len i₁ hi₁
  have h2 : i₂.val + 1 < T.length := hlt_len i₂ hi₂
  simp only [Set.mem_ofPred_eq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hi₁ hi₂
  have hb_lt_c : T[i₁.val + 1] < T[i₂.val + 1] := lt_of_le_of_lt (hmono h1 i₂.2 (by omega)) hi₂
  have h3 : ({T[i₁.val], T[i₁.val + 1], T[i₂.val + 1]} : Finset α) ⊆ T.toFinset := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hcard3 : ({T[i₁.val], T[i₁.val + 1], T[i₂.val + 1]} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt hb_lt_c]
    · simp [ne_of_lt hi₁, ne_of_lt (lt_trans hi₁ hb_lt_c)]
  have := (hcard3 ▸ Finset.card_le_card h3).trans h
  omega

/-- Over a linear order, any sequence with at most two distinct elements is cyclic if and only if
it is anti-cyclic. -/
theorem isCyclicSeq_iff_isAntiCyclicSeq_of_card_toFinset_le_two {S : List α}
    (h : S.toFinset.card ≤ 2) : IsCyclicSeq S ↔ IsAntiCyclicSeq S :=
  ⟨isAntiCyclicSeq_of_isCyclicSeq_of_card_toFinset_le_two h, fun ha ↦
    (isAntiCyclicSeq_reverse_iff S).mp
      (isAntiCyclicSeq_of_isCyclicSeq_of_card_toFinset_le_two (by simpa using h)
        ((isCyclicSeq_reverse_iff S).mpr ha))⟩

/-- No sequence with at most two distinct elements is uniquely oriented. -/
theorem not_isUniquelyOrientedSeq_of_card_toFinset_le_two {S : List α}
    (h : S.toFinset.card ≤ 2) : ¬ IsUniquelyOrientedSeq S := by
  rw [isUniquelyOrientedSeq_iff, isCyclicSeq_iff_isAntiCyclicSeq_of_card_toFinset_le_two h]; tauto

/-- An oriented sequence over a linear order is uniquely oriented if and only if it has at least
three distinct elements. -/
theorem isUniquelyOrientedSeq_iff_three_le_card_toFinset {S : List α}
    (hS : IsOrientedSeq S) : IsUniquelyOrientedSeq S ↔ 3 ≤ S.toFinset.card := by
  refine ⟨fun hu ↦ ?_, fun h3 ↦ ?_⟩
  · by_contra hlt; exact not_isUniquelyOrientedSeq_of_card_toFinset_le_two (by omega) hu
  · have hnb : ¬ (IsCyclicSeq S ∧ IsAntiCyclicSeq S) := fun ⟨hc, ha⟩ ↦ by
      have := card_toFinset_le_two_of_isCyclicSeq_of_isAntiCyclicSeq hc ha; omega
    exact hS.imp (fun hc ↦ ⟨hc, fun ha ↦ hnb ⟨hc, ha⟩⟩) (fun ha ↦ ⟨ha, fun hc ↦ hnb ⟨hc, ha⟩⟩)

/-- A four-element alternating zig-zag sequence $a < b > c < d > a$ is not oriented. -/
theorem not_isOrientedSeq_quadruple_of_zig_zag {a b c d : α} (h1 : a < b) (h2 : c < b)
    (h3 : c < d) (h4 : a < d) : ¬ IsOrientedSeq [a, b, c, d] := by
  rintro (hc | ha)
  · exact absurd (congrArg Fin.val
      (hc (x := ⟨1, by simp⟩) (by simpa using h2) (y := ⟨3, by simp⟩) (by simpa using h4)))
      (by simp)
  · exact absurd (congrArg Fin.val
      (ha (x := ⟨0, by simp⟩) (by simpa using h1) (y := ⟨2, by simp⟩) (by simpa using h3)))
      (by simp)

/-- Dual four-element alternating zig-zag sequence $a > b < c > d < a$ is not oriented. -/
theorem not_isOrientedSeq_quadruple_of_zig_zag' {a b c d : α} (h1 : b < a) (h2 : b < c)
    (h3 : d < c) (h4 : d < a) : ¬ IsOrientedSeq [a, b, c, d] :=
  (isOrientedSeq_rotate_iff [a, b, c, d] 1).not.mp
    (not_isOrientedSeq_quadruple_of_zig_zag h2 h3 h4 h1)
/-- A four-element up-up-down-down sequence $a < b < c > d > a$ is not oriented. -/
theorem not_isOrientedSeq_quadruple_of_up_up_down_down {a b c d : α} (h1 : a < b) (h2 : b < c)
    (h3 : d < c) (h4 : a < d) : ¬ IsOrientedSeq [a, b, c, d] := by
  rintro (hc | ha)
  · exact absurd (congrArg Fin.val
      (hc (x := ⟨2, by simp⟩) (by simpa using h3) (y := ⟨3, by simp⟩) (by simpa using h4)))
      (by simp)
  · exact absurd (congrArg Fin.val
      (ha (x := ⟨0, by simp⟩) (by simpa using h1) (y := ⟨1, by simp⟩) (by simpa using h2)))
      (by simp)

end LinearOrder

/-- Concrete two-letter example $S = (0, 1)$ over $\mathrm{Fin}\,2$: $S$ is both cyclic and
anti-cyclic. -/
theorem isCyclicSeq_zero_one :
    IsCyclicSeq ([0, 1] : List (Fin 2)) ∧ IsAntiCyclicSeq ([0, 1] : List (Fin 2)) :=
  ⟨isCyclicSeq_pair 0 1, isAntiCyclicSeq_pair 0 1⟩
/-- Concrete two-letter example $S = (0, 1, 0, 1)$ over $\mathrm{Fin}\,2$: $S$ is not oriented. -/
theorem not_isOrientedSeq_zero_one_zero_one : ¬ IsOrientedSeq ([0, 1, 0, 1] : List (Fin 2)) :=
  not_isOrientedSeq_quadruple_of_zig_zag (by decide) (by decide) (by decide) (by decide)

/-! ### Orientation-preserving and orientation-reversing mappings on `Fin n` -/

section OrientationMappings

open scoped Pointwise

/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is *orientation-preserving*
($\alpha \in \mathcal{OP}_n$) if $(0, 1, \dots, n - 1)\alpha$ is cyclic. -/
@[expose] def IsOrientationPreserving {n : ℕ} (α : Fin n → Fin n) : Prop :=
  IsCyclicSeq ((List.finRange n).map α)
lemma isOrientationPreserving_def {n : ℕ} (α : Fin n → Fin n) :
    IsOrientationPreserving α = IsCyclicSeq ((List.finRange n).map α) := rfl
@[grind =] lemma isOrientationPreserving_iff {n : ℕ} {α : Fin n → Fin n} :
    IsOrientationPreserving α ↔ IsCyclicSeq ((List.finRange n).map α) := Iff.rfl
/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is *orientation-reversing*
($\alpha \in \mathcal{OR}_n$) if $(0, 1, \dots, n - 1)\alpha$ is anti-cyclic. -/
@[expose] def IsOrientationReversing {n : ℕ} (α : Fin n → Fin n) : Prop :=
  IsAntiCyclicSeq ((List.finRange n).map α)
lemma isOrientationReversing_def {n : ℕ} (α : Fin n → Fin n) :
    IsOrientationReversing α = IsAntiCyclicSeq ((List.finRange n).map α) := rfl
@[grind =] lemma isOrientationReversing_iff {n : ℕ} {α : Fin n → Fin n} :
    IsOrientationReversing α ↔ IsAntiCyclicSeq ((List.finRange n).map α) := Iff.rfl
/-- The set $\mathcal{OP}_n \subseteq \mathrm{End}(\mathrm{Fin}\,n)$ of orientation-preserving
transformations on $\mathrm{Fin}\,n$. -/
@[expose] def orientationPreservingSet (n : ℕ) : Set (Function.End (Fin n)) :=
  {α | IsOrientationPreserving α}
lemma orientationPreservingSet_def (n : ℕ) :
    orientationPreservingSet n = {α | IsOrientationPreserving α} := rfl
@[simp, grind =] lemma mem_orientationPreservingSet_iff {n : ℕ} {α : Function.End (Fin n)} :
    α ∈ orientationPreservingSet n ↔ IsOrientationPreserving α := Iff.rfl
/-- The set $\mathcal{OR}_n \subseteq \mathrm{End}(\mathrm{Fin}\,n)$ of orientation-reversing
transformations on $\mathrm{Fin}\,n$. -/
@[expose] def orientationReversingSet (n : ℕ) : Set (Function.End (Fin n)) :=
  {α | IsOrientationReversing α}
lemma orientationReversingSet_def (n : ℕ) :
    orientationReversingSet n = {α | IsOrientationReversing α} := rfl
@[simp, grind =] lemma mem_orientationReversingSet_iff {n : ℕ} {α : Function.End (Fin n)} :
    α ∈ orientationReversingSet n ↔ IsOrientationReversing α := Iff.rfl

/-- The set $\mathcal{P}_n = \mathcal{OP}_n \cup \mathcal{OR}_n \subseteq
\mathrm{End}(\mathrm{Fin}\,n)$ of transformations that preserve or reverse orientation. -/
@[expose] def orientationSet (n : ℕ) : Set (Function.End (Fin n)) :=
  orientationPreservingSet n ∪ orientationReversingSet n
lemma orientationSet_def (n : ℕ) :
    orientationSet n = orientationPreservingSet n ∪ orientationReversingSet n := rfl
@[simp, grind =] lemma mem_orientationSet_iff {n : ℕ} {α : Function.End (Fin n)} :
    α ∈ orientationSet n ↔ IsOrientationPreserving α ∨ IsOrientationReversing α := Iff.rfl

private lemma isCyclicSeq_finRange (n : ℕ) : IsCyclicSeq (List.finRange n) :=
  (isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by
    rw [List.rotate_zero, List.isChain_iff_pairwise]
    exact (List.pairwise_lt_finRange n).imp le_of_lt⟩

@[simp] lemma isOrientationPreserving_id {n : ℕ} :
    IsOrientationPreserving (id : Fin n → Fin n) := by
  simpa [IsOrientationPreserving] using isCyclicSeq_finRange n
@[simp] lemma isOrientationPreserving_const {n : ℕ} (c : Fin n) :
    IsOrientationPreserving (fun _ : Fin n ↦ c) :=
  (isCyclicSeq_iff_exists_rotate_isChain _).mpr
    ⟨0, List.isChain_iff_getElem.mpr fun _ _ ↦ by simp⟩
@[simp] lemma isOrientationReversing_const {n : ℕ} (c : Fin n) :
    IsOrientationReversing (fun _ : Fin n ↦ c) :=
  (isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr
    ⟨0, List.isChain_iff_getElem.mpr fun _ _ ↦ by simp⟩

/-- The order-reversal permutation `Fin.rev` on $\mathrm{Fin}\,n$ is orientation-reversing. -/
theorem isOrientationReversing_rev (n : ℕ) :
    IsOrientationReversing (Fin.rev : Fin n → Fin n) := by
  rw [IsOrientationReversing, ← List.finRange_reverse, isAntiCyclicSeq_reverse_iff]
  exact isCyclicSeq_finRange n

/-- The cyclic shift `finRotate n` on $\mathrm{Fin}\,n$ is orientation-preserving. -/
theorem isOrientationPreserving_finRotate (n : ℕ) : IsOrientationPreserving (finRotate n) := by
  rcases n with _ | m
  · simp [IsOrientationPreserving]
  · rw [IsOrientationPreserving]
    have hmap : (List.finRange (m + 1)).map (finRotate (m + 1)) =
        (List.finRange (m + 1)).rotate 1 :=
      List.ext_getElem (by simp) fun j _ _ ↦ by
        rw [List.getElem_map, List.getElem_rotate]
        simp only [List.length_finRange, List.getElem_finRange]
        rw [finRotate_apply]; ext; simp [Fin.add_def]
    rw [hmap, isCyclicSeq_rotate_iff]; exact isCyclicSeq_finRange (m + 1)

private lemma isChain_le_dup {β : Type*} [Preorder β] (a : β) (q : List β) :
    ∀ p : List β, (p ++ a :: q).IsChain (· ≤ ·) → (p ++ a :: a :: q).IsChain (· ≤ ·)
  | [], h => List.isChain_cons_cons.mpr ⟨le_rfl, h⟩
  | [x], h => by
    rw [List.singleton_append, List.isChain_cons_cons] at h ⊢
    exact ⟨h.1, List.isChain_cons_cons.mpr ⟨le_rfl, h.2⟩⟩
  | x :: y :: ps, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨h.1, isChain_le_dup a q (y :: ps) h.2⟩

private lemma isCyclicSeq_cons_dup {β : Type*} [LinearOrder β] (a : β) (xs : List β)
    (h : IsCyclicSeq (a :: xs)) : IsCyclicSeq (a :: a :: xs) := by
  obtain ⟨k, hk⟩ := (isCyclicSeq_iff_exists_rotate_isChain (a :: xs)).mp h
  let m := k % (a :: xs).length
  have hm_lt : m < xs.length + 1 := Nat.mod_lt k (by simp)
  have hm_chain : ((a :: xs).rotate m).IsChain (· ≤ ·) := by rwa [List.rotate_mod]
  rw [isCyclicSeq_iff_exists_rotate_isChain]
  rcases m with _ | j
  · exact ⟨0, by simpa using isChain_le_dup a xs [] (by simpa using hm_chain)⟩
  · refine ⟨j + 2, ?_⟩
    rw [List.rotate_eq_drop_append_take (by simp; omega)] at hm_chain
    rw [List.rotate_eq_drop_append_take (by simp; omega)]
    simpa using isChain_le_dup a (xs.take j) (xs.drop j) (by simpa using hm_chain)

private lemma isCyclicSeq_append_cons_dup {β : Type*} [LinearOrder β] (u v : List β) (a : β)
    (h : IsCyclicSeq (u ++ a :: v)) : IsCyclicSeq (u ++ a :: a :: v) := by
  have hr₁ : (u ++ a :: v).rotate u.length = a :: (v ++ u) := by simp
  have hr₂ : (u ++ a :: a :: v).rotate u.length = a :: a :: (v ++ u) := by simp
  exact (isCyclicSeq_rotate_iff (u ++ a :: a :: v) u.length).mp
    (hr₂ ▸ isCyclicSeq_cons_dup a (v ++ u)
      (hr₁ ▸ (isCyclicSeq_rotate_iff (u ++ a :: v) u.length).mpr h))

private lemma isCyclicSeq_map_of_dedup {n : ℕ} (α : Fin n → Fin n) :
    ∀ (T : List (Fin n)) (u : List (Fin n)), T.IsChain (· ≤ ·) →
      IsCyclicSeq ((u ++ T.dedup).map α) → IsCyclicSeq ((u ++ T).map α)
  | [], _, _, h => by simpa using h
  | [a], _, _, h => by simpa using h
  | a :: b :: ts, u, hchain, h => by
    have hpair : (a :: b :: ts).Pairwise (· ≤ ·) := List.isChain_iff_pairwise.mp hchain
    obtain ⟨hab, hts_chain⟩ := List.isChain_cons_cons.mp hchain
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [List.dedup_cons_of_mem List.mem_cons_self] at h
      have hih := isCyclicSeq_map_of_dedup α (a :: ts) u hts_chain h
      simpa using isCyclicSeq_append_cons_dup (u.map α) (ts.map α) (α a) (by simpa using hih)
    · have hnotmem : a ∉ b :: ts := fun hmem ↦ not_lt_of_ge (by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact le_rfl
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 a hm) hlt
      have h' : IsCyclicSeq (((u ++ [a]) ++ (b :: ts).dedup).map α) := by
        simpa [List.dedup_cons_of_notMem hnotmem, List.append_assoc] using h
      simpa [List.append_assoc] using isCyclicSeq_map_of_dedup α (b :: ts) (u ++ [a]) hts_chain h'

/-- Any orientation-preserving transformation maps cyclic sequences to cyclic sequences. -/
theorem IsOrientationPreserving.map_isCyclicSeq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationPreserving α) {S : List (Fin n)} (hS : IsCyclicSeq S) :
    IsCyclicSeq (S.map α) := by
  obtain ⟨k, hk⟩ := (isCyclicSeq_iff_exists_rotate_isChain S).mp hS
  rw [← isCyclicSeq_rotate_iff (S.map α) k, ← List.map_rotate]
  set T := S.rotate k
  have hsub : T.dedup.Sublist (List.finRange n) :=
    List.sublist_of_subperm_of_pairwise
      ((List.nodup_dedup T).subperm fun x _ ↦ List.mem_finRange x)
      (dedup_pairwise_lt_of_isChain hk) (List.pairwise_lt_finRange n)
  simpa using isCyclicSeq_map_of_dedup α T [] hk (by simpa using hα.sublist (hsub.map α))

/-- Any orientation-preserving transformation maps anti-cyclic sequences to anti-cyclic
sequences. -/
theorem IsOrientationPreserving.map_isAntiCyclicSeq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationPreserving α) {S : List (Fin n)} (hS : IsAntiCyclicSeq S) :
    IsAntiCyclicSeq (S.map α) := by
  rw [← isCyclicSeq_reverse_iff, ← List.map_reverse]
  exact hα.map_isCyclicSeq ((isCyclicSeq_reverse_iff S).mpr hS)
/-- Any orientation-preserving transformation maps oriented sequences to oriented sequences. -/
theorem IsOrientationPreserving.map_isOrientedSeq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationPreserving α) {S : List (Fin n)} (hS : IsOrientedSeq S) :
    IsOrientedSeq (S.map α) := hS.imp hα.map_isCyclicSeq hα.map_isAntiCyclicSeq

private lemma isOrientationPreserving_comp_rev_of_isOrientationReversing {n : ℕ}
    {α : Fin n → Fin n} (hα : IsOrientationReversing α) :
    IsOrientationPreserving (α ∘ Fin.rev) := by
  rw [IsOrientationPreserving, ← List.map_map, ← List.finRange_reverse, List.map_reverse,
    isCyclicSeq_reverse_iff]
  exact hα
private lemma isAntiCyclicSeq_map_rev {n : ℕ} {S : List (Fin n)} (hS : IsCyclicSeq S) :
    IsAntiCyclicSeq (S.map Fin.rev) := by
  obtain ⟨k, hk⟩ := (isCyclicSeq_iff_exists_rotate_isChain S).mp hS
  exact (isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr
    ⟨k, by rw [← List.map_rotate, List.isChain_map]; exact hk.imp fun _ _ h ↦ Fin.rev_le_rev.mpr h⟩

/-- Any orientation-reversing transformation maps cyclic sequences to anti-cyclic sequences. -/
theorem IsOrientationReversing.map_isCyclicSeq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationReversing α) {S : List (Fin n)} (hS : IsCyclicSeq S) :
    IsAntiCyclicSeq (S.map α) := by
  have heq : S.map α = (S.map Fin.rev).map (α ∘ Fin.rev) := by
    rw [List.map_map]; congr 1; ext x; simp
  exact heq ▸ (isOrientationPreserving_comp_rev_of_isOrientationReversing hα).map_isAntiCyclicSeq
    (isAntiCyclicSeq_map_rev hS)
/-- Any orientation-reversing transformation maps anti-cyclic sequences to cyclic sequences. -/
theorem IsOrientationReversing.map_isAntiCyclicSeq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationReversing α) {S : List (Fin n)} (hS : IsAntiCyclicSeq S) :
    IsCyclicSeq (S.map α) := by
  rw [← isAntiCyclicSeq_reverse_iff, ← List.map_reverse]
  exact hα.map_isCyclicSeq ((isCyclicSeq_reverse_iff S).mpr hS)
/-- Any orientation-reversing transformation maps oriented sequences to oriented sequences. -/
theorem IsOrientationReversing.map_isOrientedSeq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationReversing α) {S : List (Fin n)} (hS : IsOrientedSeq S) :
    IsOrientedSeq (S.map α) :=
  hS.elim (fun hc ↦ Or.inr (hα.map_isCyclicSeq hc)) (fun ha ↦ Or.inl (hα.map_isAntiCyclicSeq ha))

private lemma not_both_of_three_le_card {n : ℕ} {S : List (Fin n)} (h : 3 ≤ S.toFinset.card)
    (hc : IsCyclicSeq S) (ha : IsAntiCyclicSeq S) : False := by
  have := card_toFinset_le_two_of_isCyclicSeq_of_isAntiCyclicSeq hc ha; omega
private lemma three_le_card_of_map {n : ℕ} {α : Fin n → Fin n} {S : List (Fin n)}
    (hcard : 3 ≤ (S.map α).toFinset.card) : 3 ≤ S.toFinset.card := by
  have himg : (S.map α).toFinset = S.toFinset.image α := by ext; simp
  rw [himg] at hcard; exact hcard.trans Finset.card_image_le

/-- Let $\alpha \in \mathcal{OP}_n$ and let $S$ be an oriented sequence in $\mathrm{Fin}\,n$ with
$|S\alpha| \ge 3$. Then $S\alpha \sim S$. -/
theorem sameOrientation_map_of_isOrientationPreserving {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationPreserving α) {S : List (Fin n)} (hS : IsOrientedSeq S)
    (hcard : 3 ≤ (S.map α).toFinset.card) :
    SameOrientation (S.map α) S := by
  have hcardS := three_le_card_of_map hcard
  rcases hS with hc | ha
  · exact Or.inl ⟨hα.map_isCyclicSeq hc, not_both_of_three_le_card hcard (hα.map_isCyclicSeq hc),
      hc, not_both_of_three_le_card hcardS hc⟩
  · exact Or.inr ⟨hα.map_isAntiCyclicSeq ha,
      fun hc' ↦ not_both_of_three_le_card hcard hc' (hα.map_isAntiCyclicSeq ha),
      ha, fun hc ↦ not_both_of_three_le_card hcardS hc ha⟩

/-- Let $\alpha \in \mathcal{OR}_n$ and let $S$ be an oriented sequence in $\mathrm{Fin}\,n$ with
$|S\alpha| \ge 3$. Then $S\alpha \sim S^R$. -/
theorem sameOrientation_map_reverse_of_isOrientationReversing {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationReversing α) {S : List (Fin n)} (hS : IsOrientedSeq S)
    (hcard : 3 ≤ (S.map α).toFinset.card) :
    SameOrientation (S.map α) S.reverse := by
  have hcardR : 3 ≤ S.reverse.toFinset.card := by
    rw [List.toFinset_reverse]; exact three_le_card_of_map hcard
  rcases hS with hc | ha
  · have haR : IsAntiCyclicSeq S.reverse := (isAntiCyclicSeq_reverse_iff S).mpr hc
    exact Or.inr ⟨hα.map_isCyclicSeq hc,
      fun hc' ↦ not_both_of_three_le_card hcard hc' (hα.map_isCyclicSeq hc),
      haR, fun hcR ↦ not_both_of_three_le_card hcardR hcR haR⟩
  · have hcR : IsCyclicSeq S.reverse := (isCyclicSeq_reverse_iff S).mpr ha
    exact Or.inl ⟨hα.map_isAntiCyclicSeq ha,
      not_both_of_three_le_card hcard (hα.map_isAntiCyclicSeq ha),
      hcR, not_both_of_three_le_card hcardR hcR⟩

/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is orientation-preserving if
and only if it maps every cyclic sequence to a cyclic sequence. -/
theorem isOrientationPreserving_iff_forall_isCyclicSeq {n : ℕ} (α : Fin n → Fin n) :
    IsOrientationPreserving α ↔ ∀ S : List (Fin n), IsCyclicSeq S → IsCyclicSeq (S.map α) :=
  ⟨fun hα _ hS ↦ hα.map_isCyclicSeq hS, fun h ↦ h (List.finRange n) (isCyclicSeq_finRange n)⟩
/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is orientation-preserving if
and only if it maps every anti-cyclic sequence to an anti-cyclic sequence. -/
theorem isOrientationPreserving_iff_forall_isAntiCyclicSeq {n : ℕ} (α : Fin n → Fin n) :
    IsOrientationPreserving α ↔
      ∀ S : List (Fin n), IsAntiCyclicSeq S → IsAntiCyclicSeq (S.map α) := by
  refine ⟨fun hα _ hS ↦ hα.map_isAntiCyclicSeq hS, fun h ↦ ?_⟩
  have hm := h (List.finRange n).reverse
    ((isAntiCyclicSeq_reverse_iff _).mpr (isCyclicSeq_finRange n))
  rwa [List.map_reverse, isAntiCyclicSeq_reverse_iff] at hm
/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is orientation-reversing if
and only if it maps every cyclic sequence to an anti-cyclic sequence. -/
theorem isOrientationReversing_iff_forall_isCyclicSeq {n : ℕ} (α : Fin n → Fin n) :
    IsOrientationReversing α ↔ ∀ S : List (Fin n), IsCyclicSeq S → IsAntiCyclicSeq (S.map α) :=
  ⟨fun hα _ hS ↦ hα.map_isCyclicSeq hS, fun h ↦ h (List.finRange n) (isCyclicSeq_finRange n)⟩
/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is orientation-reversing if
and only if it maps every anti-cyclic sequence to a cyclic sequence. -/
theorem isOrientationReversing_iff_forall_isAntiCyclicSeq {n : ℕ} (α : Fin n → Fin n) :
    IsOrientationReversing α ↔ ∀ S : List (Fin n), IsAntiCyclicSeq S → IsCyclicSeq (S.map α) := by
  refine ⟨fun hα _ hS ↦ hα.map_isAntiCyclicSeq hS, fun h ↦ ?_⟩
  have hm := h (List.finRange n).reverse
    ((isAntiCyclicSeq_reverse_iff _).mpr (isCyclicSeq_finRange n))
  rwa [List.map_reverse, isCyclicSeq_reverse_iff] at hm

private lemma end_mul_pp {n : ℕ} {α β : Function.End (Fin n)}
    (hα : IsOrientationPreserving α) (hβ : IsOrientationPreserving β) :
    IsOrientationPreserving (α * β) := by
  let f : Fin n → Fin n := α; let g : Fin n → Fin n := β
  change IsCyclicSeq ((List.finRange n).map (f ∘ g))
  rw [← List.map_map]; exact hα.map_isCyclicSeq hβ
private lemma end_mul_pr {n : ℕ} {α β : Function.End (Fin n)}
    (hα : IsOrientationPreserving α) (hβ : IsOrientationReversing β) :
    IsOrientationReversing (α * β) := by
  let f : Fin n → Fin n := α; let g : Fin n → Fin n := β
  change IsAntiCyclicSeq ((List.finRange n).map (f ∘ g))
  rw [← List.map_map]; exact hα.map_isAntiCyclicSeq hβ
private lemma end_mul_rp {n : ℕ} {α β : Function.End (Fin n)}
    (hα : IsOrientationReversing α) (hβ : IsOrientationPreserving β) :
    IsOrientationReversing (α * β) := by
  let f : Fin n → Fin n := α; let g : Fin n → Fin n := β
  change IsAntiCyclicSeq ((List.finRange n).map (f ∘ g))
  rw [← List.map_map]; exact hα.map_isCyclicSeq hβ
private lemma end_mul_rr {n : ℕ} {α β : Function.End (Fin n)}
    (hα : IsOrientationReversing α) (hβ : IsOrientationReversing β) :
    IsOrientationPreserving (α * β) := by
  let f : Fin n → Fin n := α; let g : Fin n → Fin n := β
  change IsCyclicSeq ((List.finRange n).map (f ∘ g))
  rw [← List.map_map]; exact hα.map_isAntiCyclicSeq hβ

/-- The submonoid $\mathcal{OP}_n \le \mathrm{End}(\mathrm{Fin}\,n)$ of orientation-preserving
transformations. -/
@[expose] def orientationPreservingSubmonoid (n : ℕ) : Submonoid (Function.End (Fin n)) where
  carrier := orientationPreservingSet n
  one_mem' := isOrientationPreserving_id
  mul_mem' hα hβ := by exact end_mul_pp hα hβ
lemma orientationPreservingSubmonoid_def (n : ℕ) :
    (orientationPreservingSubmonoid n).carrier = orientationPreservingSet n := rfl
@[simp] lemma coe_orientationPreservingSubmonoid (n : ℕ) :
    (orientationPreservingSubmonoid n : Set (Function.End (Fin n))) =
      orientationPreservingSet n := rfl
@[simp] lemma mem_orientationPreservingSubmonoid_iff {n : ℕ} {α : Function.End (Fin n)} :
    α ∈ orientationPreservingSubmonoid n ↔ IsOrientationPreserving α := Iff.rfl

/-- For $n \ge 3$, $\mathcal{OR}_n$ is not closed under multiplication in
$\mathrm{End}(\mathrm{Fin}\,n)$. -/
theorem not_mulClosed_orientationReversingSet {n : ℕ} (hn : 3 ≤ n) :
    ∃ α ∈ orientationReversingSet n, ∃ β ∈ orientationReversingSet n,
      α * β ∉ orientationReversingSet n := by
  let r : Function.End (Fin n) := Fin.rev
  refine ⟨r, isOrientationReversing_rev n, r, isOrientationReversing_rev n, ?_⟩
  have hprod : r * r = (1 : Function.End (Fin n)) := funext Fin.rev_rev
  rw [hprod, mem_orientationReversingSet_iff]
  intro ha; change IsOrientationReversing (id : Fin n → Fin n) at ha
  have ha' : IsAntiCyclicSeq (List.finRange n) := by simpa [isOrientationReversing_iff] using ha
  have hle2 := card_toFinset_le_two_of_isCyclicSeq_of_isAntiCyclicSeq (isCyclicSeq_finRange n) ha'
  have hcard : (List.finRange n).toFinset.card = n := by
    rw [show (List.finRange n).toFinset = Finset.univ by ext; simp]; simp
  omega

/-- For $n \le 2$, every transformation in $\mathrm{End}(\mathrm{Fin}\,n)$ is
orientation-reversing ($\mathcal{OR}_n = \mathcal{T}_n$). -/
theorem orientationReversingSet_eq_univ_of_le_two {n : ℕ} (hn : n ≤ 2) :
    orientationReversingSet n = Set.univ := by
  ext α
  let f : Fin n → Fin n := α
  simp only [mem_orientationReversingSet_iff, Set.mem_univ, iff_true]
  change IsOrientationReversing f
  rw [isOrientationReversing_iff]
  rcases n with _ | _ | _ | _
  · simp
  · simp [List.finRange_succ]
  · simp [List.finRange_succ]
  · omega

/-- For $n \le 2$, $\mathcal{OR}_n = \mathcal{T}_n$ is closed under multiplication in
$\mathrm{End}(\mathrm{Fin}\,n)$. -/
theorem mulClosed_orientationReversingSet_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ∀ α ∈ orientationReversingSet n, ∀ β ∈ orientationReversingSet n,
      α * β ∈ orientationReversingSet n := by
  intro α _ β _
  rw [orientationReversingSet_eq_univ_of_le_two hn]
  exact Set.mem_univ _

/-- $\mathcal{OR}_n$ fails to be closed under multiplication in $\mathrm{End}(\mathrm{Fin}\,n)$
if and only if $n \ge 3$. -/
theorem not_mulClosed_orientationReversingSet_iff (n : ℕ) :
    (∃ α ∈ orientationReversingSet n, ∃ β ∈ orientationReversingSet n,
      α * β ∉ orientationReversingSet n) ↔ 3 ≤ n := by
  refine ⟨fun ⟨α, hα, β, hβ, hnot⟩ ↦ ?_, not_mulClosed_orientationReversingSet⟩
  by_contra hlt
  exact hnot (mulClosed_orientationReversingSet_of_le_two (by omega) α hα β hβ)

/-- Pointwise product identity $\mathcal{OR}_n \cdot \mathcal{OR}_n = \mathcal{OP}_n$. -/
theorem orientationReversingSet_mul_self (n : ℕ) :
    orientationReversingSet n * orientationReversingSet n = orientationPreservingSet n := by
  ext γ
  refine ⟨fun ⟨_, hα, _, hβ, h⟩ ↦ h ▸ end_mul_rr hα hβ, fun hγ ↦ ?_⟩
  let r : Function.End (Fin n) := Fin.rev
  exact ⟨r, isOrientationReversing_rev n, r * γ, end_mul_rp (isOrientationReversing_rev n) hγ,
    funext fun x ↦ Fin.rev_rev (γ x)⟩
/-- Pointwise product identity $\mathcal{OR}_n \cdot \mathcal{OP}_n = \mathcal{OR}_n$. -/
theorem orientationReversingSet_mul_orientationPreservingSet (n : ℕ) :
    orientationReversingSet n * orientationPreservingSet n = orientationReversingSet n := by
  ext γ; exact ⟨fun ⟨_, hα, _, hβ, h⟩ ↦ h ▸ end_mul_rp hα hβ,
    fun hγ ↦ ⟨γ, hγ, 1, isOrientationPreserving_id, mul_one γ⟩⟩
/-- Pointwise product identity $\mathcal{OP}_n \cdot \mathcal{OR}_n = \mathcal{OR}_n$. -/
theorem orientationPreservingSet_mul_orientationReversingSet (n : ℕ) :
    orientationPreservingSet n * orientationReversingSet n = orientationReversingSet n := by
  ext γ; exact ⟨fun ⟨_, hα, _, hβ, h⟩ ↦ h ▸ end_mul_pr hα hβ,
    fun hγ ↦ ⟨1, isOrientationPreserving_id, γ, hγ, one_mul γ⟩⟩

/-- Intersection identity $\mathcal{OP}_n \cap \mathcal{OR}_n = \{\alpha \in \mathcal{P}_n \mid
|\mathrm{im}(\alpha)| \le 2\}$. -/
theorem orientationPreservingSet_inter_orientationReversingSet (n : ℕ) :
    orientationPreservingSet n ∩ orientationReversingSet n =
      {α ∈ orientationSet n | (Finset.univ.image α).card ≤ 2} := by
  ext α
  let f : Fin n → Fin n := α
  have himg : ((List.finRange n).map f).toFinset = Finset.univ.image f := by ext; simp
  simp only [Set.mem_inter_iff, mem_orientationPreservingSet_iff, mem_orientationReversingSet_iff,
    Set.mem_ofPred_eq, mem_orientationSet_iff]
  change (IsOrientationPreserving f ∧ IsOrientationReversing f) ↔
    (IsOrientationPreserving f ∨ IsOrientationReversing f) ∧ (Finset.univ.image f).card ≤ 2
  rw [← himg]
  refine ⟨fun ⟨hc, ha⟩ ↦ ⟨Or.inl hc, card_toFinset_le_two_of_isCyclicSeq_of_isAntiCyclicSeq hc ha⟩,
    fun ⟨hor, hle⟩ ↦ ?_⟩
  have hiff : IsOrientationPreserving f ↔ IsOrientationReversing f :=
    isCyclicSeq_iff_isAntiCyclicSeq_of_card_toFinset_le_two hle
  exact hor.elim (fun hc ↦ ⟨hc, hiff.mp hc⟩) (fun ha ↦ ⟨hiff.mpr ha, ha⟩)

/-- The submonoid $\mathcal{P}_n = \mathcal{OP}_n \cup \mathcal{OR}_n \le
\mathrm{End}(\mathrm{Fin}\,n)$ of transformations that preserve or reverse orientation. -/
@[expose] def orientationSubmonoid (n : ℕ) : Submonoid (Function.End (Fin n)) where
  carrier := orientationSet n
  one_mem' := Or.inl isOrientationPreserving_id
  mul_mem' {α β} hα hβ := by
    rcases hα with hα | hα <;> rcases hβ with hβ | hβ
    · exact Or.inl (end_mul_pp hα hβ)
    · exact Or.inr (end_mul_pr hα hβ)
    · exact Or.inr (end_mul_rp hα hβ)
    · exact Or.inl (end_mul_rr hα hβ)
lemma orientationSubmonoid_def (n : ℕ) :
    (orientationSubmonoid n).carrier = orientationSet n := rfl
@[simp] lemma coe_orientationSubmonoid (n : ℕ) :
    (orientationSubmonoid n : Set (Function.End (Fin n))) = orientationSet n := rfl
@[simp] lemma mem_orientationSubmonoid_iff {n : ℕ} {α : Function.End (Fin n)} :
    α ∈ orientationSubmonoid n ↔ α ∈ orientationSet n := Iff.rfl

end OrientationMappings

/-! ### Euclidean unit-circle placement and the chord intersection property -/

section CircleChords

/-- Clockwise unit-circle placement of $a \in \mathrm{Fin}\,n$ in the Euclidean plane
$\mathbb{R}^2$, given by $(\cos(2\pi a / n), -\sin(2\pi a / n))$. -/
@[expose] noncomputable def circleVertex (n : ℕ) (a : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (a : ℝ) / n), -Real.sin (2 * Real.pi * (a : ℝ) / n)]
lemma circleVertex_def (n : ℕ) (a : Fin n) :
    circleVertex n a =
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (a : ℝ) / n),
        -Real.sin (2 * Real.pi * (a : ℝ) / n)] := rfl
@[simp, grind =] lemma circleVertex_apply_zero (n : ℕ) (a : Fin n) :
    circleVertex n a 0 = Real.cos (2 * Real.pi * (a : ℝ) / n) := rfl
@[simp, grind =] lemma circleVertex_apply_one (n : ℕ) (a : Fin n) :
    circleVertex n a 1 = -Real.sin (2 * Real.pi * (a : ℝ) / n) := rfl

@[simp] lemma norm_circleVertex (n : ℕ) (a : Fin n) : ‖circleVertex n a‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]

/-- Every vertex `circleVertex n a` lies on the unit circle `Metric.sphere 0 1` in
$\mathbb{R}^2$. -/
theorem circleVertex_mem_sphere (n : ℕ) (a : Fin n) :
    circleVertex n a ∈ Metric.sphere 0 1 := by simp

/-- The closed Euclidean chord joining `circleVertex n a` and `circleVertex n c` in
$\mathbb{R}^2$ (reducing to a singleton when $a = c$). -/
@[expose] noncomputable def circleChord (n : ℕ) (a c : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (circleVertex n a) (circleVertex n c)
lemma circleChord_def (n : ℕ) (a c : Fin n) :
    circleChord n a c = segment ℝ (circleVertex n a) (circleVertex n c) := rfl
@[simp] lemma circleChord_self (n : ℕ) (a : Fin n) : circleChord n a a = {circleVertex n a} :=
  segment_same ℝ (circleVertex n a)

/-- Symmetry of chord endpoints: `circleChord n a c = circleChord n c a`. -/
theorem circleChord_comm (n : ℕ) (a c : Fin n) : circleChord n a c = circleChord n c a :=
  segment_symm ℝ (circleVertex n a) (circleVertex n c)
/-- Left endpoint membership in `circleChord`. -/
theorem left_mem_circleChord (n : ℕ) (a c : Fin n) : circleVertex n a ∈ circleChord n a c :=
  left_mem_segment ℝ (circleVertex n a) (circleVertex n c)
/-- Right endpoint membership in `circleChord`. -/
theorem right_mem_circleChord (n : ℕ) (a c : Fin n) : circleVertex n c ∈ circleChord n a c :=
  right_mem_segment ℝ (circleVertex n a) (circleVertex n c)

/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ has the *chord property* if
whenever the chords $ac$ and $bd$ intersect ($a, b, c, d \in \mathrm{Fin}\,n$), the image chords
$(a\alpha)(c\alpha)$ and $(b\alpha)(d\alpha)$ also intersect. -/
@[expose] def HasChordProperty {n : ℕ} (α : Fin n → Fin n) : Prop :=
  ∀ a b c d : Fin n,
    (circleChord n a c ∩ circleChord n b d).Nonempty →
      (circleChord n (α a) (α c) ∩ circleChord n (α b) (α d)).Nonempty
lemma hasChordProperty_def {n : ℕ} (α : Fin n → Fin n) :
    HasChordProperty α =
      (∀ a b c d : Fin n,
        (circleChord n a c ∩ circleChord n b d).Nonempty →
          (circleChord n (α a) (α c) ∩ circleChord n (α b) (α d)).Nonempty) := rfl
@[simp, grind =] lemma hasChordProperty_iff {n : ℕ} {α : Fin n → Fin n} :
    HasChordProperty α ↔
      ∀ a b c d : Fin n,
        (circleChord n a c ∩ circleChord n b d).Nonempty →
          (circleChord n (α a) (α c) ∩ circleChord n (α b) (α d)).Nonempty := Iff.rfl

/-- The identity transformation on $\mathrm{Fin}\,n$ has the chord property. -/
theorem hasChordProperty_id {n : ℕ} : HasChordProperty (id : Fin n → Fin n) := fun _ _ _ _ h ↦ h
/-- Every constant transformation on $\mathrm{Fin}\,n$ has the chord property. -/
theorem hasChordProperty_const {n : ℕ} (k : Fin n) : HasChordProperty (fun _ : Fin n ↦ k) :=
  fun _ _ _ _ _ ↦ ⟨circleVertex n k, left_mem_circleChord n k k, left_mem_circleChord n k k⟩

end CircleChords

end Papers.arxiv_2201_05879

end
