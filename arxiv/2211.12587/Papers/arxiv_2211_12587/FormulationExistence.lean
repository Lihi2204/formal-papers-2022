module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12587.Formulation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith

/-!
# Joint Facility and Demand Location Problem: Combinatorial Extraction and Global Existence

Lean 4 formalization of the converse combinatorial extraction (`openFacilities`, `locatedDemands`),
exact parameter feasibility thresholds, global optimal solution existence for the $k$-median and
$k$-center JFDLP formulations (with and without non-colocation), and Table 2 case-study instance
feasibility from Ali Kaan Kurbanzade and Julia Gaudio, *Joint Facility and Demand Location Problem*
(`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- **Combinatorial extraction**:
  `Papers.arxiv_2211_12587.openFacilities`,
  `Papers.arxiv_2211_12587.locatedDemands`,
  `Papers.arxiv_2211_12587.IsJfdlpFeasible.isCombinatorialFeasible`,
  `Papers.arxiv_2211_12587.IsJfdlpFeasible.disjoint_locatedDemands_openFacilities`.
- **Exact feasibility thresholds and global optimality**:
  `Papers.arxiv_2211_12587.exists_isJfdlpFeasible_iff`,
  `Papers.arxiv_2211_12587.exists_isJfdlpFeasible_nonColocated_iff`,
  `Papers.arxiv_2211_12587.exists_optimal_jfdlpMedian`,
  `Papers.arxiv_2211_12587.exists_optimal_jfdlpMedian_nonColocated`,
  `Papers.arxiv_2211_12587.exists_optimal_jfdlpCenter`,
  `Papers.arxiv_2211_12587.exists_optimal_jfdlpCenter_nonColocated`,
  `Papers.arxiv_2211_12587.eq_centerCost_of_isLeast_jfdlpCenterFeasible`.
- **Case-study parameter feasibility**:
  `Papers.arxiv_2211_12587.table2_city_zip_feasible`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22):
- : parameter bounds `d ≤ |I|`, `k ≤ |J|`, `d ≤ C * k` proved necessary and
  sufficient in `exists_isJfdlpFeasible_iff` (and `d + k ≤ |J|`, `d ≤ C * k` in
  `exists_isJfdlpFeasible_nonColocated_iff`).
- : `table2_city_zip_feasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

section CombinatorialFinite

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Classical set of open facilities `{j | y j = 1}`. -/
noncomputable def openFacilities (y : J → ℝ) : Finset J :=
  @Finset.filter J (fun j ↦ y j = 1) (Classical.decPred _) Finset.univ

lemma openFacilities_def (y : J → ℝ) :
    openFacilities y =
      @Finset.filter J (fun j ↦ y j = 1) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_openFacilities_iff {y : J → ℝ} {j : J} : j ∈ openFacilities y ↔ y j = 1 := by
  classical
  simp [openFacilities]

/-- Classical set of located demand nodes `{i | z i = 1}`. -/
noncomputable def locatedDemands (z : I → ℝ) : Finset I :=
  @Finset.filter I (fun i ↦ z i = 1) (Classical.decPred _) Finset.univ

lemma locatedDemands_def (z : I → ℝ) :
    locatedDemands z =
      @Finset.filter I (fun i ↦ z i = 1) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_locatedDemands_iff {z : I → ℝ} {i : I} : i ∈ locatedDemands z ↔ z i = 1 := by
  classical
  simp [locatedDemands]

private lemma binary_sum_eq_one_existsUnique {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, Optimization.IsBinary (f a)) (hsum : ∑ a : α, f a = 1) :
    ∃! a : α, f a = 1 := by
  classical
  let S : Finset α := Finset.univ.filter (fun a ↦ f a = 1)
  have hS_eq : ∑ a : α, f a = (S.card : ℝ) := by
    have hsplit : ∑ a : α, f a = ∑ a ∈ Finset.univ \ S, f a + ∑ a ∈ S, f a :=
      (Finset.sum_sdiff (Finset.subset_univ S)).symm
    have h1 : ∑ a ∈ S, f a = (S.card : ℝ) := by
      calc
        ∑ a ∈ S, f a = ∑ _a ∈ S, (1 : ℝ) :=
          Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2
        _ = (S.card : ℝ) := by simp
    have h0 : ∑ a ∈ Finset.univ \ S, f a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : f a ≠ 1 :=
        fun hfa ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfa⟩)
      exact (hf a).eq_zero_of_ne_one hne
    rw [hsplit, h0, h1, zero_add]
  have hcard1 : S.card = 1 := by
    have : (S.card : ℝ) = ((1 : ℕ) : ℝ) := by simpa [hS_eq] using hsum
    exact Nat.cast_injective this
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
  have haS : a ∈ S := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_filter.mp haS).2, fun a' ha' ↦ ?_⟩
  have hm : a' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩
  rw [ha, Finset.mem_singleton] at hm
  exact hm

/-- Every located demand `i` (`z i = 1`) in a binary JFDLP solution is assigned to a unique
facility `j : J` (`x i j = 1`). -/
theorem IsJfdlpFeasible.existsUnique_eq_one {d k C : ℕ} {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ}
    (h : IsJfdlpFeasible d k C x y z) {i : I} (hi : z i = 1) :
    ∃! j : J, x i j = 1 :=
  binary_sum_eq_one_existsUnique (h.1 i) ((h.2.2.2.1 i).trans hi)

/-- Every located demand `i ∈ locatedDemands z` in a binary JFDLP solution is assigned to a
unique open facility `j ∈ openFacilities y` (`x i j = 1`). -/
theorem IsJfdlpFeasible.existsUnique_mem_openFacilities_eq_one {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z)
    {i : I} (hi : i ∈ locatedDemands z) :
    ∃! j : J, j ∈ openFacilities y ∧ x i j = 1 := by
  obtain ⟨j₀, hj₀, huniq⟩ := h.existsUnique_eq_one (mem_locatedDemands_iff.mp hi)
  have hj₀Mem : j₀ ∈ openFacilities y := by
    rw [mem_openFacilities_iff]
    have hxj : x i j₀ ≤ ∑ i' : I, x i' j₀ :=
      Finset.single_le_sum (fun i' _ ↦ (h.1 i' j₀).nonneg) (Finset.mem_univ i)
    have hle : (1 : ℝ) ≤ (C : ℝ) * y j₀ := by
      calc
        (1 : ℝ) = x i j₀ := hj₀.symm
        _ ≤ ∑ i' : I, x i' j₀ := hxj
        _ ≤ (C : ℝ) * y j₀ := h.2.2.2.2.2.1 j₀
    have hyne : y j₀ ≠ 0 := by
      intro hy0
      rw [hy0, mul_zero] at hle
      norm_num at hle
    exact ((Optimization.isBinaryVec_iff.mp h.2.1) j₀).eq_one_of_ne_zero hyne
  exact ⟨j₀, ⟨hj₀Mem, hj₀⟩, fun _ ⟨_, hxj⟩ ↦ huniq _ hxj⟩

/-- In a binary JFDLP solution, `extractAssign x` maps every located demand into
`openFacilities y`. -/
theorem IsJfdlpFeasible.extractAssign_mem_openFacilities [Nonempty J] {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z)
    {i : I} (hi : i ∈ locatedDemands z) :
    extractAssign x i ∈ openFacilities y := by
  obtain ⟨j₀, ⟨hj₀Mem, hj₀⟩, _⟩ := h.existsUnique_mem_openFacilities_eq_one hi
  obtain ⟨j₁, hj₁, huniq⟩ := h.existsUnique_eq_one (mem_locatedDemands_iff.mp hi)
  rw [extractAssign_eq_of_unique hj₁ huniq, ← huniq j₀ hj₀]
  exact hj₀Mem

/-- Reconstructing `x` from `locatedDemands z` and `extractAssign x` recovers `x` identically. -/
theorem IsJfdlpFeasible.eq_combToBinaryX [Nonempty J] {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z) :
    x = combToBinaryX (locatedDemands z) (extractAssign x) := by
  ext i j
  rcases (Optimization.isBinaryVec_iff.mp h.2.2.1) i with hzi0 | hzi1
  · have hrow0 : ∑ j' : J, x i j' = 0 := (h.2.2.2.1 i).trans hzi0
    have hxij0 : x i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ (h.1 i j').nonneg).mp hrow0 j
        (Finset.mem_univ j)
    have hiNot : i ∉ locatedDemands z := by
      rw [mem_locatedDemands_iff, hzi0]
      norm_num
    rw [hxij0, (combToBinaryX_eq_zero_iff.mpr (Or.inl hiNot)).symm]
  · obtain ⟨j₀, hj₀, huniq⟩ := h.existsUnique_eq_one hzi1
    have hex : extractAssign x i = j₀ := extractAssign_eq_of_unique hj₀ huniq
    have hiMem : i ∈ locatedDemands z := mem_locatedDemands_iff.mpr hzi1
    by_cases hjj₀ : j₀ = j
    · subst hjj₀
      rw [hj₀, (combToBinaryX_eq_one_iff.mpr ⟨hiMem, hex⟩).symm]
    · have hne1 : x i j ≠ 1 := fun h1 ↦ hjj₀ (huniq j h1).symm
      rw [(h.1 i j).eq_zero_of_ne_one hne1,
        (combToBinaryX_eq_zero_iff.mpr (Or.inr fun hEq ↦ hjj₀ (hex.symm.trans hEq))).symm]

/-- Reconstructing `y` from `openFacilities y` recovers `y` identically. -/
theorem IsJfdlpFeasible.eq_combToBinaryY {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z) :
    y = combToBinaryY (openFacilities y) := by
  ext j
  rcases (Optimization.isBinaryVec_iff.mp h.2.1) j with hy0 | hy1
  · have hjNot : j ∉ openFacilities y := by
      rw [mem_openFacilities_iff, hy0]
      norm_num
    rw [hy0, (combToBinaryY_eq_zero_iff.mpr hjNot).symm]
  · rw [hy1, (combToBinaryY_eq_one_iff.mpr (mem_openFacilities_iff.mpr hy1)).symm]

/-- Reconstructing `z` from `locatedDemands z` recovers `z` identically. -/
theorem IsJfdlpFeasible.eq_combToBinaryZ {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z) :
    z = combToBinaryZ (locatedDemands z) := by
  ext i
  rcases (Optimization.isBinaryVec_iff.mp h.2.2.1) i with hz0 | hz1
  · have hiNot : i ∉ locatedDemands z := by
      rw [mem_locatedDemands_iff, hz0]
      norm_num
    rw [hz0, (combToBinaryZ_eq_zero_iff.mpr hiNot).symm]
  · rw [hz1, (combToBinaryZ_eq_one_iff.mpr (mem_locatedDemands_iff.mpr hz1)).symm]

/-- The extracted set of open facilities has cardinality `k`. -/
theorem IsJfdlpFeasible.card_openFacilities {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z) :
    (openFacilities y).card = k := by
  have hcast : ((openFacilities y).card : ℝ) = (k : ℝ) := by
    calc
      ((openFacilities y).card : ℝ) = ∑ j : J, combToBinaryY (openFacilities y) j :=
        (sum_combToBinaryY (openFacilities y)).symm
      _ = ∑ j : J, y j := by rw [← h.eq_combToBinaryY]
      _ = (k : ℝ) := h.2.2.2.2.1
  exact Nat.cast_injective hcast

/-- The extracted set of located demands has cardinality `d`. -/
theorem IsJfdlpFeasible.card_locatedDemands {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z) :
    (locatedDemands z).card = d := by
  have hcast : ((locatedDemands z).card : ℝ) = (d : ℝ) := by
    calc
      ((locatedDemands z).card : ℝ) = ∑ i : I, combToBinaryZ (locatedDemands z) i :=
        (sum_combToBinaryZ (locatedDemands z)).symm
      _ = ∑ i : I, z i := by rw [← h.eq_combToBinaryZ]
      _ = (d : ℝ) := h.2.2.2.2.2.2
  exact Nat.cast_injective hcast

/-- Converse equivalence: every binary JFDLP-feasible `(x, y, z)` yields a combinatorially
feasible `(openFacilities y, locatedDemands z, extractAssign x)`. -/
theorem IsJfdlpFeasible.isCombinatorialFeasible [Nonempty J] {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} (h : IsJfdlpFeasible d k C x y z) :
    IsCombinatorialFeasible d k C (openFacilities y) (locatedDemands z) (extractAssign x) := by
  refine ⟨h.card_openFacilities, h.card_locatedDemands,
    fun i hi ↦ h.extractAssign_mem_openFacilities hi, fun j hj ↦ ?_⟩
  have hle : (((@Finset.filter I (fun i ↦ extractAssign x i = j)
      (Classical.decPred _) (locatedDemands z)).card : ℕ) : ℝ) ≤ (C : ℝ) := by
    calc
      (((@Finset.filter I (fun i ↦ extractAssign x i = j)
          (Classical.decPred _) (locatedDemands z)).card : ℕ) : ℝ)
          = ∑ i : I, combToBinaryX (locatedDemands z) (extractAssign x) i j :=
        (sum_combToBinaryX_left (locatedDemands z) (extractAssign x) j).symm
      _ = ∑ i : I, x i j := by rw [← h.eq_combToBinaryX]
      _ ≤ (C : ℝ) * y j := h.2.2.2.2.2.1 j
      _ = (C : ℝ) := by rw [mem_openFacilities_iff.mp hj, mul_one]
  exact Nat.cast_le.mp hle

end CombinatorialFinite

section NonColocatedCombinatorial

/-- When `I = J`, non-colocation implies `locatedDemands z` and `openFacilities y` are
disjoint. -/
theorem IsJfdlpFeasible.disjoint_locatedDemands_openFacilities {J : Type*} [Fintype J]
    {d k C : ℕ} {x : J → J → ℝ} {y z : J → ℝ} (h : IsJfdlpFeasible d k C x y z)
    (hnc : IsNonColocated y z) : Disjoint (locatedDemands z) (openFacilities y) := by
  rw [← isNonColocated_combToBinary_iff_disjoint, ← h.eq_combToBinaryY, ← h.eq_combToBinaryZ]
  exact hnc

end NonColocatedCombinatorial

/-! ### Exact feasibility thresholds and global optimal existence -/

section ThresholdsAndExistence

variable {I J : Type*}

private lemma exists_jfdlpFeasible_of_disjoint_sets [Fintype I] [Fintype J]
    {d k C : ℕ} (F : Finset J) (D : Finset I) (hF : F.card = k) (hD : D.card = d)
    (hCap : d ≤ C * k) :
    ∃ x : I → J → ℝ, ∃ y : J → ℝ, ∃ z : I → ℝ, IsJfdlpFeasible d k C x y z ∧
      y = combToBinaryY F ∧ z = combToBinaryZ D := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hdPos
  · refine ⟨0, combToBinaryY F, 0, ?_, rfl, ?_⟩
    · refine ⟨fun _ _ ↦ Optimization.isBinary_zero, isBinaryVec_combToBinaryY F,
        Optimization.isBinaryVec_zero, fun _ ↦ by simp, ?_, fun j ↦ ?_, by simp⟩
      · rw [sum_combToBinaryY, hF]
      · simp only [Pi.zero_apply, Finset.sum_const_zero]
        exact mul_nonneg (Nat.cast_nonneg C)
          ((Optimization.isBinaryVec_iff.mp (isBinaryVec_combToBinaryY F)) j).nonneg
    · have hD0 : D = ∅ := Finset.card_eq_zero.mp hD
      subst hD0
      ext i
      exact (combToBinaryZ_eq_zero_iff.mpr (Finset.notMem_empty i)).symm
  · have hCkPos : 0 < C * k := lt_of_lt_of_le hdPos hCap
    have hCPos : 0 < C := Nat.pos_of_mul_pos_right hCkPos
    have hkPos : 0 < k := Nat.pos_of_mul_pos_left hCkPos
    have hFne : F.Nonempty := Finset.card_pos.mp (hF ▸ hkPos)
    obtain ⟨j₀, _⟩ := hFne
    let eD : D ≃ Fin d := (Fintype.equivFinOfCardEq (by simp [hD]))
    let eF : F ≃ Fin k := (Fintype.equivFinOfCardEq (by simp [hF]))
    have hlt : ∀ {i : I} (hi : i ∈ D), (eD ⟨i, hi⟩).val / C < k := fun {i} hi ↦
      (Nat.div_lt_iff_lt_mul hCPos).mpr
        (lt_of_lt_of_le (eD ⟨i, hi⟩).isLt (by rw [mul_comm]; exact hCap))
    let assign : I → J := fun i ↦
      if hi : i ∈ D then (eF.symm ⟨(eD ⟨i, hi⟩).val / C, hlt hi⟩).1 else j₀
    have hComb : IsCombinatorialFeasible d k C F D assign := by
      refine ⟨hF, hD, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · dsimp only [assign]
        simp only [hi, ↓reduceDIte]
        exact (eF.symm _).2
      · let S := @Finset.filter I (fun i ↦ assign i = j) (Classical.decPred _) D
        let φ : S → Fin C := fun x ↦
          have hxD : x.1 ∈ D := (Finset.mem_filter.mp x.2).1
          ⟨(eD ⟨x.1, hxD⟩).val % C, Nat.mod_lt _ hCPos⟩
        have hInj : Function.Injective φ := by
          intro x₁ x₂ hEq
          have hx₁D : x₁.1 ∈ D := (Finset.mem_filter.mp x₁.2).1
          have hx₂D : x₂.1 ∈ D := (Finset.mem_filter.mp x₂.2).1
          have ha₁ : assign x₁.1 = j := (Finset.mem_filter.mp x₁.2).2
          have ha₂ : assign x₂.1 = j := (Finset.mem_filter.mp x₂.2).2
          have hq₁ : (eD ⟨x₁.1, hx₁D⟩).val / C = (eF ⟨j, hj⟩).val := by
            have hsym : eF.symm ⟨(eD ⟨x₁.1, hx₁D⟩).val / C, hlt hx₁D⟩ = ⟨j, hj⟩ := by
              ext; simpa [assign, hx₁D] using ha₁
            exact congrArg Fin.val (eF.symm_apply_eq.mp hsym)
          have hq₂ : (eD ⟨x₂.1, hx₂D⟩).val / C = (eF ⟨j, hj⟩).val := by
            have hsym : eF.symm ⟨(eD ⟨x₂.1, hx₂D⟩).val / C, hlt hx₂D⟩ = ⟨j, hj⟩ := by
              ext; simpa [assign, hx₂D] using ha₂
            exact congrArg Fin.val (eF.symm_apply_eq.mp hsym)
          have hMod : (eD ⟨x₁.1, hx₁D⟩).val % C = (eD ⟨x₂.1, hx₂D⟩).val % C :=
            congrArg Fin.val hEq
          have hVal : (eD ⟨x₁.1, hx₁D⟩).val = (eD ⟨x₂.1, hx₂D⟩).val := by
            calc
              (eD ⟨x₁.1, hx₁D⟩).val
                  = C * ((eD ⟨x₁.1, hx₁D⟩).val / C) + (eD ⟨x₁.1, hx₁D⟩).val % C :=
                (Nat.div_add_mod _ C).symm
              _ = C * ((eD ⟨x₂.1, hx₂D⟩).val / C) + (eD ⟨x₂.1, hx₂D⟩).val % C := by
                rw [hq₁, hq₂, hMod]
              _ = (eD ⟨x₂.1, hx₂D⟩).val := Nat.div_add_mod _ C
          have hSub : (⟨x₁.1, hx₁D⟩ : D) = ⟨x₂.1, hx₂D⟩ := eD.injective (Fin.ext hVal)
          exact Subtype.ext (congrArg (Subtype.val : D → I) hSub)
        have hCard : Fintype.card S ≤ Fintype.card (Fin C) := Fintype.card_le_of_injective φ hInj
        rw [Fintype.card_coe, Fintype.card_fin] at hCard
        simpa [S, Finset.filter_congr_decidable] using hCard
    exact ⟨combToBinaryX D assign, combToBinaryY F, combToBinaryZ D,
      hComb.isJfdlpFeasible, rfl, rfl⟩

/-- Exact feasibility threshold for the standard JFDLP: a binary feasible solution exists if and
only if `d ≤ |I|`, `k ≤ |J|`, and `d ≤ C * k`. -/
theorem exists_isJfdlpFeasible_iff [Fintype I] [Fintype J] (d k C : ℕ) :
    (∃ x y z, IsJfdlpFeasible (I := I) (J := J) d k C x y z) ↔
      d ≤ Fintype.card I ∧ k ≤ Fintype.card J ∧ d ≤ C * k := by
  refine ⟨fun ⟨x, y, z, h⟩ ↦ h.isJfdlpLPFeasible.bounds, ?_⟩
  rintro ⟨hd, hk, hCap⟩
  have hk' : k ≤ (Finset.univ : Finset J).card := by simpa using hk
  have hd' : d ≤ (Finset.univ : Finset I).card := by simpa using hd
  obtain ⟨F, _, hF⟩ := Finset.exists_subset_card_eq hk'
  obtain ⟨D, _, hD⟩ := Finset.exists_subset_card_eq hd'
  obtain ⟨x, y, z, hFeas, _, _⟩ := exists_jfdlpFeasible_of_disjoint_sets F D hF hD hCap
  exact ⟨x, y, z, hFeas⟩

/-- Exact feasibility threshold for the non-colocated JFDLP on `I = J`: a non-colocated binary
feasible solution exists if and only if `d + k ≤ |J|` and `d ≤ C * k`. -/
theorem exists_isJfdlpFeasible_nonColocated_iff [Fintype J] (d k C : ℕ) :
    (∃ x y z, IsJfdlpFeasible (I := J) (J := J) d k C x y z ∧ IsNonColocated y z) ↔
      d + k ≤ Fintype.card J ∧ d ≤ C * k := by
  classical
  refine ⟨fun ⟨x, y, z, h, hnc⟩ ↦ h.isJfdlpLPFeasible.nonColocated_bounds hnc, ?_⟩
  rintro ⟨hdk, hCap⟩
  have hk : k ≤ (Finset.univ : Finset J).card := by
    rw [Finset.card_univ]; exact le_trans (Nat.le_add_left k d) hdk
  obtain ⟨F, _, hF⟩ := Finset.exists_subset_card_eq hk
  have hdRem : d ≤ (Finset.univ \ F).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hF]
    omega
  obtain ⟨D, hDsub, hD⟩ := Finset.exists_subset_card_eq hdRem
  have hDisj : Disjoint D F :=
    Finset.disjoint_of_subset_left hDsub Finset.sdiff_disjoint
  obtain ⟨x, y, z, hFeas, hyEq, hzEq⟩ := exists_jfdlpFeasible_of_disjoint_sets F D hF hD hCap
  refine ⟨x, y, z, hFeas, ?_⟩
  rw [hyEq, hzEq, isNonColocated_combToBinary_iff_disjoint]
  exact hDisj

private lemma isJfdlpFeasible_set_finite [Fintype I] [Fintype J] (d k C : ℕ) :
    {p : (I → J → ℝ) × (J → ℝ) × (I → ℝ) | IsJfdlpFeasible d k C p.1 p.2.1 p.2.2}.Finite := by
  classical
  let toReal : (I → J → Bool) × (J → Bool) × (I → Bool) → (I → J → ℝ) × (J → ℝ) × (I → ℝ) :=
    fun b ↦ (fun i j ↦ cond (b.1 i j) 1 0, fun j ↦ cond (b.2.1 j) 1 0,
      fun i ↦ cond (b.2.2 i) 1 0)
  have hSub : {p : (I → J → ℝ) × (J → ℝ) × (I → ℝ) | IsJfdlpFeasible d k C p.1 p.2.1 p.2.2} ⊆
      Set.range toReal := by
    rintro ⟨x, y, z⟩ h
    have h' : IsJfdlpFeasible d k C x y z := h
    refine ⟨(fun i j ↦ decide (x i j = 1), fun j ↦ decide (y j = 1),
      fun i ↦ decide (z i = 1)), ?_⟩
    dsimp only [toReal]
    ext i j
    · dsimp only
      rcases h'.1 i j with hx0 | hx1
      · simp only [hx0, zero_ne_one, decide_false, Bool.cond_false]
      · simp only [hx1, decide_true, Bool.cond_true]
    · dsimp only
      rcases (Optimization.isBinaryVec_iff.mp h'.2.1) i with hy0 | hy1
      · simp only [hy0, zero_ne_one, decide_false, Bool.cond_false]
      · simp only [hy1, decide_true, Bool.cond_true]
    · dsimp only
      rcases (Optimization.isBinaryVec_iff.mp h'.2.2.1) i with hz0 | hz1
      · simp only [hz0, zero_ne_one, decide_false, Bool.cond_false]
      · simp only [hz1, decide_true, Bool.cond_true]
  exact (Set.finite_range toReal).subset hSub

/-- Global optimal existence for the JFDLP under the median objective: whenever `d ≤ |I|`,
`k ≤ |J|`, and `d ≤ C * k`, there exists a binary feasible solution minimizing `medianObj c`. -/
theorem exists_optimal_jfdlpMedian [Fintype I] [Fintype J] (c : I → J → ℝ)
    {d k C : ℕ} (hd : d ≤ Fintype.card I) (hk : k ≤ Fintype.card J) (hCap : d ≤ C * k) :
    ∃ x y z, IsJfdlpFeasible d k C x y z ∧
      ∀ x' y' z', IsJfdlpFeasible d k C x' y' z' → medianObj c x ≤ medianObj c x' := by
  classical
  let S : Set ((I → J → ℝ) × (J → ℝ) × (I → ℝ)) :=
    {p | IsJfdlpFeasible d k C p.1 p.2.1 p.2.2}
  have hFin : S.Finite := isJfdlpFeasible_set_finite d k C
  obtain ⟨x₀, y₀, z₀, h₀⟩ :=
    (exists_isJfdlpFeasible_iff (I := I) (J := J) d k C).mpr ⟨hd, hk, hCap⟩
  have hNe : hFin.toFinset.Nonempty := ⟨(x₀, y₀, z₀), hFin.mem_toFinset.mpr h₀⟩
  obtain ⟨⟨x, y, z⟩, hpMem, hpMin⟩ := hFin.toFinset.exists_min_image (fun p ↦ medianObj c p.1) hNe
  refine ⟨x, y, z, hFin.mem_toFinset.mp hpMem, fun x' y' z' h' ↦ ?_⟩
  exact hpMin (x', y', z') (hFin.mem_toFinset.mpr h')

/-- Global optimal existence for the non-colocated JFDLP on `I = J` under the median objective:
whenever `d + k ≤ |J|` and `d ≤ C * k`, there exists a non-colocated binary feasible solution
minimizing `medianObj c`. -/
theorem exists_optimal_jfdlpMedian_nonColocated [Fintype J] (c : J → J → ℝ)
    {d k C : ℕ} (hdk : d + k ≤ Fintype.card J) (hCap : d ≤ C * k) :
    ∃ x y z, IsJfdlpFeasible d k C x y z ∧ IsNonColocated y z ∧
      ∀ x' y' z', IsJfdlpFeasible d k C x' y' z' → IsNonColocated y' z' →
        medianObj c x ≤ medianObj c x' := by
  classical
  let S : Set ((J → J → ℝ) × (J → ℝ) × (J → ℝ)) :=
    {p | IsJfdlpFeasible d k C p.1 p.2.1 p.2.2 ∧ IsNonColocated p.2.1 p.2.2}
  have hFin : S.Finite :=
    (isJfdlpFeasible_set_finite (I := J) (J := J) d k C).subset fun _ hp ↦ hp.1
  obtain ⟨x₀, y₀, z₀, h₀, hnc₀⟩ :=
    (exists_isJfdlpFeasible_nonColocated_iff (J := J) d k C).mpr ⟨hdk, hCap⟩
  have hNe : hFin.toFinset.Nonempty := ⟨(x₀, y₀, z₀), hFin.mem_toFinset.mpr ⟨h₀, hnc₀⟩⟩
  obtain ⟨⟨x, y, z⟩, hpMem, hpMin⟩ := hFin.toFinset.exists_min_image (fun p ↦ medianObj c p.1) hNe
  have hPair := hFin.mem_toFinset.mp hpMem
  refine ⟨x, y, z, hPair.1, hPair.2, fun x' y' z' h' hnc' ↦ ?_⟩
  exact hpMin (x', y', z') (hFin.mem_toFinset.mpr ⟨h', hnc'⟩)

/-- Global optimal existence for the JFDLP under the center objective on nonempty candidate sets:
whenever `d ≤ |I|`, `k ≤ |J|`, and `d ≤ C * k`, there exists a center-feasible `(x, y, z, δ)`
minimizing `δ`. -/
theorem exists_optimal_jfdlpCenter [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (c : I → J → ℝ) {d k C : ℕ}
    (hd : d ≤ Fintype.card I) (hk : k ≤ Fintype.card J) (hCap : d ≤ C * k) :
    ∃ x y z δ, IsJfdlpCenterFeasible c d k C x y z δ ∧
      ∀ x' y' z' δ', IsJfdlpCenterFeasible c d k C x' y' z' δ' → δ ≤ δ' := by
  classical
  let S : Set ((I → J → ℝ) × (J → ℝ) × (I → ℝ)) :=
    {p | IsJfdlpFeasible d k C p.1 p.2.1 p.2.2}
  have hFin : S.Finite := isJfdlpFeasible_set_finite d k C
  obtain ⟨x₀, y₀, z₀, h₀⟩ :=
    (exists_isJfdlpFeasible_iff (I := I) (J := J) d k C).mpr ⟨hd, hk, hCap⟩
  have hNe : hFin.toFinset.Nonempty := ⟨(x₀, y₀, z₀), hFin.mem_toFinset.mpr h₀⟩
  obtain ⟨⟨x, y, z⟩, hpMem, hpMin⟩ := hFin.toFinset.exists_min_image (fun p ↦ centerCost c p.1) hNe
  have hFeas : IsJfdlpFeasible d k C x y z := hFin.mem_toFinset.mp hpMem
  refine ⟨x, y, z, centerCost c x,
    (isJfdlpCenterFeasible_centerCost_iff c d k C x y z).mpr hFeas, fun x' y' z' δ' h' ↦ ?_⟩
  exact le_trans (hpMin (x', y', z') (hFin.mem_toFinset.mpr h'.1)) h'.centerCost_le

/-- Global optimal existence for the non-colocated JFDLP on `I = J` under the center objective on
nonempty `J`: whenever `d + k ≤ |J|` and `d ≤ C * k`, there exists a non-colocated center-feasible
`(x, y, z, δ)` minimizing `δ`. -/
theorem exists_optimal_jfdlpCenter_nonColocated [Fintype J] [Nonempty J] (c : J → J → ℝ)
    {d k C : ℕ} (hdk : d + k ≤ Fintype.card J) (hCap : d ≤ C * k) :
    ∃ x y z δ, IsJfdlpCenterFeasible c d k C x y z δ ∧ IsNonColocated y z ∧
      ∀ x' y' z' δ', IsJfdlpCenterFeasible c d k C x' y' z' δ' → IsNonColocated y' z' →
        δ ≤ δ' := by
  classical
  let S : Set ((J → J → ℝ) × (J → ℝ) × (J → ℝ)) :=
    {p | IsJfdlpFeasible d k C p.1 p.2.1 p.2.2 ∧ IsNonColocated p.2.1 p.2.2}
  have hFin : S.Finite :=
    (isJfdlpFeasible_set_finite (I := J) (J := J) d k C).subset fun _ hp ↦ hp.1
  obtain ⟨x₀, y₀, z₀, h₀, hnc₀⟩ :=
    (exists_isJfdlpFeasible_nonColocated_iff (J := J) d k C).mpr ⟨hdk, hCap⟩
  have hNe : hFin.toFinset.Nonempty := ⟨(x₀, y₀, z₀), hFin.mem_toFinset.mpr ⟨h₀, hnc₀⟩⟩
  obtain ⟨⟨x, y, z⟩, hpMem, hpMin⟩ := hFin.toFinset.exists_min_image (fun p ↦ centerCost c p.1) hNe
  have hPair := hFin.mem_toFinset.mp hpMem
  refine ⟨x, y, z, centerCost c x,
    (isJfdlpCenterFeasible_centerCost_iff c d k C x y z).mpr hPair.1, hPair.2,
    fun x' y' z' δ' h' hnc' ↦ ?_⟩
  exact le_trans (hpMin (x', y', z') (hFin.mem_toFinset.mpr ⟨h'.1, hnc'⟩)) h'.centerCost_le

/-- Any optimal solution `(x, y, z, δ)` for the center JFDLP satisfies `δ = centerCost c x`. -/
theorem eq_centerCost_of_isLeast_jfdlpCenterFeasible [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {c : I → J → ℝ} {d k C : ℕ}
    {x : I → J → ℝ} {y : J → ℝ} {z : I → ℝ} {δ : ℝ}
    (hFeas : IsJfdlpCenterFeasible c d k C x y z δ)
    (hMin : ∀ x' y' z' δ', IsJfdlpCenterFeasible c d k C x' y' z' δ' → δ ≤ δ') :
    δ = centerCost c x :=
  le_antisymm
    (hMin x y z (centerCost c x) ((isJfdlpCenterFeasible_centerCost_iff c d k C x y z).mpr hFeas.1))
    hFeas.centerCost_le

end ThresholdsAndExistence

/-! ### Case-study parameter feasibility -/

section CaseStudy

/-- Feasibility of the Small `(50, 3, 20)`, Medium `(100, 6, 20)`, and Large `(150, 9, 20)`
parameter triples for both the Florida city (`Fin 309`) and ZIP code (`Fin 933`) non-colocated
JFDLP instances. -/
theorem table2_city_zip_feasible :
    ∀ p ∈ ([(50, 3, 20), (100, 6, 20), (150, 9, 20)] : List (ℕ × ℕ × ℕ)),
      p.1 + p.2.1 ≤ 309 ∧ p.1 + p.2.1 ≤ 933 ∧ p.1 ≤ p.2.2 * p.2.1 ∧
        (∃ x y z, IsJfdlpFeasible (I := Fin 309) (J := Fin 309) p.1 p.2.1 p.2.2 x y z ∧
          IsNonColocated y z) ∧
        (∃ x y z, IsJfdlpFeasible (I := Fin 933) (J := Fin 933) p.1 p.2.1 p.2.2 x y z ∧
          IsNonColocated y z) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, by norm_num,
      (exists_isJfdlpFeasible_nonColocated_iff (J := Fin 309) _ _ _).mpr
        ⟨by simp, by norm_num⟩,
      (exists_isJfdlpFeasible_nonColocated_iff (J := Fin 933) _ _ _).mpr
        ⟨by simp, by norm_num⟩⟩

end CaseStudy


end Papers.arxiv_2211_12587
