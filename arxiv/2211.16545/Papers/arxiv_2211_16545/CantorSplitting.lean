module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16545.TreeCompactification

import Mathlib.Analysis.Real.Cardinality

/-!
# Cantor-Space Boundary Splitting and the Horizontal $P$-Space $\mathfrak{C}$

This module formalizes the Cantor-space boundary splitting, subset lifting into $cD$, and
continuity and cardinality properties of the horizontal $P$-space $\mathfrak{C} = 2^\omega \cup
\{\infty\}$ (`CantorLindelof`) from Section 5 ("Another plank") of
Dow--Hart--van Mill--Vermeer, *Some realcompact spaces* (`arXiv:2211.16545`).

## Main declarations

- `cantorSplitLeft`, `cantorSplitRight`, `cantorSplitFrontier`,
  `cantorSplitFrontierHomeomorph`: disjoint open subsets $U, V \subseteq 2^\omega$ with dense
  union and common frontier $F \cong 2^\omega$.
- `isClopen_cantorCoord`, `mk_cantorSpace`, `uncountable_cantorSpace`,
  `uncountable_cantorSplitFrontier`: coordinate clopens, continuum cardinality, and
  uncountability of $2^\omega$ and $F$.
- `exists_subset_closure_image_of_disjoint_isOpen`,
  `exists_disjoint_open_common_frontier_cantor`: lifting disjoint open subsets $U, V \subseteq
  2^\omega$ to $C \subseteq D$ with $\overline{U} \subseteq \overline{C}$ and
  $\overline{V} \subseteq \overline{D \setminus C}$ in $cD$.
- `cantorLindelof_eq_infty_or_some`, `exists_open_infty_const_of_continuous_cantorLindelof`,
  `countable_some_ne_infty_of_continuous_cantorLindelof`,
  `mk_continuousMap_cantorLindelof_eq_continuum`: co-countable constancy of real continuous
  functions on $\mathfrak{C}$ and $|C(\mathfrak{C}, \mathbb{R})| = \mathfrak{c}$.
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology TopologicalSpace
open scoped Cardinal

/-! ### 1. Cantor-space boundary splitting and subset lifting to $C \subseteq D$ -/

/-- Left open piece $U \subseteq 2^\omega$ whose least `true` odd coordinate has even index. -/
@[expose] def cantorSplitLeft : Set (ℕ → Bool) :=
  {x | ∃ k : ℕ, x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = 0}

/-- Right open piece $V \subseteq 2^\omega$ whose least `true` odd coordinate has odd index. -/
@[expose] def cantorSplitRight : Set (ℕ → Bool) :=
  {x | ∃ k : ℕ, x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = 1}

/-- Common boundary $F = \{x \in 2^\omega \mid \forall k,\, x(2k + 1) = \mathrm{false}\}$ of
`cantorSplitLeft` and `cantorSplitRight`. -/
@[expose] def cantorSplitFrontier : Set (ℕ → Bool) :=
  {x | ∀ k : ℕ, x (2 * k + 1) = false}

theorem cantorSplitLeft_def :
    cantorSplitLeft =
      {x : ℕ → Bool | ∃ k : ℕ,
        x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = 0} := rfl

theorem cantorSplitRight_def :
    cantorSplitRight =
      {x : ℕ → Bool | ∃ k : ℕ,
        x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = 1} := rfl

theorem cantorSplitFrontier_def :
    cantorSplitFrontier = {x : ℕ → Bool | ∀ k : ℕ, x (2 * k + 1) = false} := rfl

@[simp, grind =]
theorem mem_cantorSplitLeft_iff {x : ℕ → Bool} :
    x ∈ cantorSplitLeft ↔
      ∃ k : ℕ, x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_cantorSplitRight_iff {x : ℕ → Bool} :
    x ∈ cantorSplitRight ↔
      ∃ k : ℕ, x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = 1 := Iff.rfl

@[simp, grind =]
theorem mem_cantorSplitFrontier_iff {x : ℕ → Bool} :
    x ∈ cantorSplitFrontier ↔ ∀ k : ℕ, x (2 * k + 1) = false := Iff.rfl

private lemma isOpen_cantorSplit_mod (r : ℕ) :
    IsOpen {x : ℕ → Bool | ∃ k : ℕ,
      x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = r} := by
  have heq : {x : ℕ → Bool | ∃ k : ℕ,
        x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = r} =
      ⋃ k ∈ {k : ℕ | k % 2 = r},
        ((fun x : ℕ → Bool ↦ x (2 * k + 1)) ⁻¹' ({true} : Set Bool) ∩
          ⋂ j ∈ Finset.range k,
            (fun x : ℕ → Bool ↦ x (2 * j + 1)) ⁻¹' ({false} : Set Bool)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, h3, h1, h2⟩, fun ⟨k, h3, h1, h2⟩ ↦ ⟨k, h1, h2, h3⟩⟩
  rw [heq]
  refine isOpen_biUnion fun k _ ↦ IsOpen.inter ?_ ?_
  · exact (continuous_apply (A := fun _ : ℕ ↦ Bool) (2 * k + 1)).isOpen_preimage
      ({true} : Set Bool) (isOpen_discrete _)
  · exact isOpen_biInter_finset fun j _ ↦
      (continuous_apply (A := fun _ : ℕ ↦ Bool) (2 * j + 1)).isOpen_preimage
        ({false} : Set Bool) (isOpen_discrete _)

/-- `cantorSplitLeft` is open in $2^\omega$. -/
theorem isOpen_cantorSplitLeft : IsOpen cantorSplitLeft := by
  simpa only [cantorSplitLeft_def] using isOpen_cantorSplit_mod 0

/-- `cantorSplitRight` is open in $2^\omega$. -/
theorem isOpen_cantorSplitRight : IsOpen cantorSplitRight := by
  simpa only [cantorSplitRight_def] using isOpen_cantorSplit_mod 1

/-- `cantorSplitLeft` and `cantorSplitRight` are disjoint. -/
theorem disjoint_cantorSplitLeft_cantorSplitRight :
    Disjoint cantorSplitLeft cantorSplitRight := by
  rw [Set.disjoint_left]
  rintro x ⟨k₁, hx₁, hmin₁, hmod₁⟩ ⟨k₂, hx₂, hmin₂, hmod₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := hmin₂ k₁ hlt; rw [hx₁] at this; cases this
  · omega
  · have := hmin₁ k₂ hgt; rw [hx₂] at this; cases this

private lemma mem_cantorSplitLeft_or_cantorSplitRight_iff {x : ℕ → Bool} :
    x ∈ cantorSplitLeft ∪ cantorSplitRight ↔ ∃ k : ℕ, x (2 * k + 1) = true := by
  constructor
  · rintro (⟨k, hx, _, _⟩ | ⟨k, hx, _, _⟩) <;> exact ⟨k, hx⟩
  · intro hex
    classical
    let k := Nat.find hex
    have hk : x (2 * k + 1) = true := Nat.find_spec hex
    have hmin : ∀ j < k, x (2 * j + 1) = false := fun j hj ↦
      Bool.eq_false_iff.mpr (Nat.find_min hex hj)
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exact Or.inl ⟨k, hk, hmin, h0⟩
    · exact Or.inr ⟨k, hk, hmin, h1⟩

private lemma compl_cantorSplitLeft_union_right :
    (cantorSplitLeft ∪ cantorSplitRight)ᶜ = cantorSplitFrontier := by
  ext x
  rw [Set.mem_compl_iff, mem_cantorSplitLeft_or_cantorSplitRight_iff, cantorSplitFrontier_def]
  push Not
  refine forall_congr' fun k ↦ ?_
  cases x (2 * k + 1) <;> simp

private lemma cantorSplitFrontier_subset_closure_mod {r : ℕ} (hr : r = 0 ∨ r = 1) :
    cantorSplitFrontier ⊆ closure {x : ℕ → Bool | ∃ k : ℕ,
      x (2 * k + 1) = true ∧ (∀ j < k, x (2 * j + 1) = false) ∧ k % 2 = r} := by
  classical
  intro x hx
  rw [mem_closure_iff]
  intro W hW hxW
  rcases isOpen_pi_iff.mp hW x hxW with ⟨I, t, ht, hIW⟩
  let N := I.sup id + 1
  let k := 2 * N + r
  have hk_gt : ∀ i ∈ I, i ≠ 2 * k + 1 := fun i hi hEq ↦ by
    have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
    omega
  let y : ℕ → Bool := fun m ↦ if m = 2 * k + 1 then true else x m
  refine ⟨y, hIW fun i hi ↦ ?_, k, ?_, ?_, ?_⟩
  · simp only [y, hk_gt i hi, ↓reduceIte]; exact (ht i hi).2
  · simp [y]
  · intro j hj
    have hne : 2 * j + 1 ≠ 2 * k + 1 := by omega
    simp only [y, hne, ↓reduceIte]
    exact hx j
  · rcases hr with rfl | rfl <;> omega

/-- `cantorSplitLeft ∪ cantorSplitRight` is dense in $2^\omega$. -/
theorem dense_cantorSplitLeft_union_cantorSplitRight :
    Dense (cantorSplitLeft ∪ cantorSplitRight) := by
  intro x
  by_cases hx : x ∈ cantorSplitLeft ∪ cantorSplitRight
  · exact subset_closure hx
  · have hxF : x ∈ cantorSplitFrontier := by rwa [← compl_cantorSplitLeft_union_right]
    exact closure_mono Set.subset_union_left
      (cantorSplitFrontier_subset_closure_mod (Or.inl rfl) hxF)

/-- Closure of `cantorSplitLeft` in $2^\omega$ equals `cantorSplitLeft ∪ cantorSplitFrontier`. -/
theorem closure_cantorSplitLeft :
    closure cantorSplitLeft = cantorSplitLeft ∪ cantorSplitFrontier := by
  refine Set.Subset.antisymm ?_ ?_
  · have hcl : closure cantorSplitLeft ⊆ cantorSplitRightᶜ :=
      closure_minimal disjoint_cantorSplitLeft_cantorSplitRight.subset_compl_right
        isOpen_cantorSplitRight.isClosed_compl
    refine hcl.trans fun x hx ↦ ?_
    by_cases hxL : x ∈ cantorSplitLeft
    · exact Or.inl hxL
    · right
      have hnot : x ∉ cantorSplitLeft ∪ cantorSplitRight := fun h ↦
        h.elim hxL (fun hR ↦ hx hR)
      rwa [← compl_cantorSplitLeft_union_right]
  · exact Set.union_subset subset_closure
      (by simpa only [cantorSplitLeft_def] using
        cantorSplitFrontier_subset_closure_mod (Or.inl rfl))

/-- Closure of `cantorSplitRight` in $2^\omega$ equals `cantorSplitRight ∪ cantorSplitFrontier`. -/
theorem closure_cantorSplitRight :
    closure cantorSplitRight = cantorSplitRight ∪ cantorSplitFrontier := by
  refine Set.Subset.antisymm ?_ ?_
  · have hcl : closure cantorSplitRight ⊆ cantorSplitLeftᶜ :=
      closure_minimal disjoint_cantorSplitLeft_cantorSplitRight.symm.subset_compl_right
        isOpen_cantorSplitLeft.isClosed_compl
    refine hcl.trans fun x hx ↦ ?_
    by_cases hxR : x ∈ cantorSplitRight
    · exact Or.inl hxR
    · right
      have hnot : x ∉ cantorSplitLeft ∪ cantorSplitRight := fun h ↦
        h.elim (fun hL ↦ hx hL) hxR
      rwa [← compl_cantorSplitLeft_union_right]
  · exact Set.union_subset subset_closure
      (by simpa only [cantorSplitRight_def] using
        cantorSplitFrontier_subset_closure_mod (Or.inr rfl))

/-- The topological frontier of `cantorSplitLeft` in $2^\omega$ is `cantorSplitFrontier`. -/
theorem frontier_cantorSplitLeft : frontier cantorSplitLeft = cantorSplitFrontier := by
  rw [frontier, closure_cantorSplitLeft, isOpen_cantorSplitLeft.interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  refine ⟨fun h ↦ h.1.resolve_left h.2, fun hxF ↦ ⟨Or.inr hxF, fun hxL ↦ ?_⟩⟩
  have hnot : x ∉ cantorSplitLeft ∪ cantorSplitRight := by
    rwa [← compl_cantorSplitLeft_union_right] at hxF
  exact hnot (Or.inl hxL)

/-- The topological frontier of `cantorSplitRight` in $2^\omega$ is `cantorSplitFrontier`. -/
theorem frontier_cantorSplitRight : frontier cantorSplitRight = cantorSplitFrontier := by
  rw [frontier, closure_cantorSplitRight, isOpen_cantorSplitRight.interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  refine ⟨fun h ↦ h.1.resolve_left h.2, fun hxF ↦ ⟨Or.inr hxF, fun hxR ↦ ?_⟩⟩
  have hnot : x ∉ cantorSplitLeft ∪ cantorSplitRight := by
    rwa [← compl_cantorSplitLeft_union_right] at hxF
  exact hnot (Or.inr hxR)

/-- Explicit homeomorphism between `cantorSplitFrontier` and the Cantor space `ℕ → Bool`,
extracted by reading even coordinates. -/
@[expose] def cantorSplitFrontierHomeomorph : ↥cantorSplitFrontier ≃ₜ (ℕ → Bool) where
  toFun x n := x.1 (2 * n)
  invFun z :=
    ⟨fun m ↦ if m % 2 = 0 then z (m / 2) else false, fun k ↦ by
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      simp⟩
  left_inv x := by
    apply Subtype.ext
    funext m
    by_cases hm : m % 2 = 0
    · have h2 : 2 * (m / 2) = m := by omega
      simp [hm, h2]
    · have hm1 : m % 2 = 1 := by omega
      have h2 : m = 2 * (m / 2) + 1 := by omega
      have hfalse : x.1 m = false := by rw [h2]; exact x.2 (m / 2)
      simp [hm, hfalse]
  right_inv z := by
    funext n
    have hdiv : (2 * n) / 2 = n := by omega
    simp [hdiv]
  continuous_toFun :=
    continuous_pi fun n ↦ (continuous_apply (2 * n)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun m ↦ ?_) _
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]; exact continuous_apply (m / 2)
    · simp only [hm, ↓reduceIte]; exact continuous_const

@[simp, grind =]
theorem cantorSplitFrontierHomeomorph_apply (x : ↥cantorSplitFrontier) (n : ℕ) :
    cantorSplitFrontierHomeomorph x n = x.1 (2 * n) := rfl

@[simp, grind =]
theorem cantorSplitFrontierHomeomorph_symm_apply (z : ℕ → Bool) (m : ℕ) :
    (cantorSplitFrontierHomeomorph.symm z).1 m = if m % 2 = 0 then z (m / 2) else false := rfl

/-- Every coordinate cylinder $\{x \in 2^\omega \mid x(n) = b\}$ is clopen in $2^\omega$. -/
theorem isClopen_cantorCoord (n : ℕ) (b : Bool) :
    IsClopen {x : ℕ → Bool | x n = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage
    (continuous_apply (A := fun _ : ℕ ↦ Bool) n)

/-- The Cantor space `ℕ → Bool` has cardinality continuum $\mathfrak{c}$. -/
theorem mk_cantorSpace : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat,
    Cardinal.two_power_aleph0]

/-- The Cantor space `ℕ → Bool` is uncountable. -/
theorem uncountable_cantorSpace : Uncountable (ℕ → Bool) := by
  refine uncountable_iff_forall_not_surjective.mpr fun f hf ↦ ?_
  obtain ⟨k, hk⟩ := hf (fun n ↦ !(f n n))
  exact Bool.not_ne_self (f k k) (congrFun hk k).symm

/-- `cantorSplitFrontier` is uncountable. -/
theorem uncountable_cantorSplitFrontier : Uncountable ↥cantorSplitFrontier :=
  cantorSplitFrontierHomeomorph.toEquiv.uncountable_iff.mpr uncountable_cantorSpace

/-- Lifting any pair of disjoint open subsets $U, V \subseteq 2^\omega$ to a subset $C \subseteq D$
such that $\overline{U} \subseteq \overline{C}$ and
$\overline{V} \subseteq \overline{D \setminus C}$ inside $cD$. -/
theorem exists_subset_closure_image_of_disjoint_isOpen {U V : Set (ℕ → Bool)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) :
    ∃ C : Set BinarySeq,
      TreeCompactification.branch '' closure U ⊆
        closure (TreeCompactification.node '' C) ∧
      TreeCompactification.branch '' closure V ⊆
        closure (TreeCompactification.node '' Cᶜ) := by
  let C : Set BinarySeq :=
    {s | ∃ (x : ℕ → Bool) (n : ℕ),
      x ∈ U ∧ ({y : ℕ → Bool | ∀ k < n, y k = x k} ⊆ U) ∧ (BinarySeq.restrict x n).IsPrefix s}
  refine ⟨C, ?_, ?_⟩
  · have hU_sub : TreeCompactification.branch '' U ⊆
        closure (TreeCompactification.node '' C) := by
      rintro _ ⟨x, hxU, rfl⟩
      rcases isOpen_pi_iff.mp hU x hxU with ⟨I, t, ht, hIU⟩
      let N := I.sup id + 1
      have hcyl : {y : ℕ → Bool | ∀ k < N, y k = x k} ⊆ U := by
        intro y hy
        refine hIU fun i hi ↦ ?_
        have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
        rw [hy i hiN]
        exact (ht i hi).2
      have hmem : ∀ m ≥ N,
          TreeCompactification.node (BinarySeq.restrict x m) ∈
            TreeCompactification.node '' C := fun m hm ↦
        ⟨BinarySeq.restrict x m,
          ⟨x, N, hxU, hcyl, BinarySeq.restrict_isPrefix_restrict_iff.mpr hm⟩, rfl⟩
      exact mem_closure_of_tendsto (TreeCompactification.tendsto_node_restrict x)
        (Filter.eventually_atTop.mpr ⟨N, hmem⟩)
    rw [← TreeCompactification.closure_image_branch]
    exact closure_minimal hU_sub isClosed_closure
  · have hV_sub : TreeCompactification.branch '' V ⊆
        closure (TreeCompactification.node '' Cᶜ) := by
      rintro _ ⟨y, hyV, rfl⟩
      rcases isOpen_pi_iff.mp hV y hyV with ⟨I, t, ht, hIV⟩
      let M := I.sup id + 1
      have hmem : ∀ m ≥ M,
          TreeCompactification.node (BinarySeq.restrict y m) ∈
            TreeCompactification.node '' Cᶜ := by
        intro m _
        refine ⟨BinarySeq.restrict y m, ?_, rfl⟩
        rintro ⟨x, n, _, hcylU, hle⟩
        have hyU : y ∈ U := hcylU fun k hk ↦
          (BinarySeq.eq_of_restrict_isPrefix_restrict hle k hk).symm
        exact hUV.notMem_of_mem_left hyU hyV
      exact mem_closure_of_tendsto (TreeCompactification.tendsto_node_restrict y)
        (Filter.eventually_atTop.mpr ⟨M, hmem⟩)
    rw [← TreeCompactification.closure_image_branch]
    exact closure_minimal hV_sub isClosed_closure

/-- Existence of disjoint open subsets $U, V \subseteq 2^\omega$ with dense union, common boundary
$F \cong 2^\omega$, and a subset $C \subseteq D$ satisfying $\overline{U} \subseteq \overline{C}$
and $\overline{V} \subseteq \overline{D \setminus C}$ in $cD$. -/
theorem exists_disjoint_open_common_frontier_cantor :
    ∃ (U V : Set (ℕ → Bool)) (C : Set BinarySeq),
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ Dense (U ∪ V) ∧
      frontier U = frontier V ∧ Nonempty (↥(frontier U) ≃ₜ (ℕ → Bool)) ∧
      TreeCompactification.branch '' closure U ⊆
        closure (TreeCompactification.node '' C) ∧
      TreeCompactification.branch '' closure V ⊆
        closure (TreeCompactification.node '' Cᶜ) := by
  obtain ⟨C, hUC, hVC⟩ := exists_subset_closure_image_of_disjoint_isOpen
    isOpen_cantorSplitLeft isOpen_cantorSplitRight disjoint_cantorSplitLeft_cantorSplitRight
  refine ⟨cantorSplitLeft, cantorSplitRight, C,
    isOpen_cantorSplitLeft, isOpen_cantorSplitRight,
    disjoint_cantorSplitLeft_cantorSplitRight,
    dense_cantorSplitLeft_union_cantorSplitRight,
    frontier_cantorSplitLeft.trans frontier_cantorSplitRight.symm,
    ⟨(Homeomorph.setCongr frontier_cantorSplitLeft).trans cantorSplitFrontierHomeomorph⟩,
    hUC, hVC⟩

/-! ### 2. Continuity and cardinality on the horizontal $P$-space `CantorLindelof` -/

/-- Dichotomy for points of `CantorLindelof`: every point is either `OnePointLindelof.infty` or
`OnePointLindelof.some x` for some $x \in 2^\omega$. -/
theorem cantorLindelof_eq_infty_or_some (z : CantorLindelof) :
    z = OnePointLindelof.infty ∨ ∃ x : ℕ → Bool, z = OnePointLindelof.some x := by
  rcases z with _ | x
  · exact Or.inl rfl
  · exact Or.inr ⟨x, rfl⟩

/-- Every continuous real-valued function $f : \mathfrak{C} \to \mathbb{R}$ is constant on an open
neighborhood of $\infty$. -/
theorem exists_open_infty_const_of_continuous_cantorLindelof (f : C(CantorLindelof, ℝ)) :
    ∃ U : Set CantorLindelof,
      IsOpen U ∧ OnePointLindelof.infty ∈ U ∧
        ∀ z ∈ U, f z = f OnePointLindelof.infty := by
  let g : C(CantorLindelof, ℝ) :=
    f - ContinuousMap.const CantorLindelof (f OnePointLindelof.infty)
  have hg_open : IsOpen g.zeroSet :=
    IsPSpace.isOpen_of_mem_zeroSets (mem_zeroSets_iff.mpr ⟨g, rfl⟩)
  refine ⟨g.zeroSet, hg_open, ?_, fun z hz ↦ ?_⟩
  · rw [ContinuousMap.mem_zeroSet_iff]
    simp [g]
  · rw [ContinuousMap.mem_zeroSet_iff] at hz
    exact sub_eq_zero.mp hz

/-- For every continuous function $f : \mathfrak{C} \to \mathbb{R}$, the set of Cantor points
$x \in 2^\omega$ at which $f(x) \neq f(\infty)$ is countable. -/
theorem countable_some_ne_infty_of_continuous_cantorLindelof (f : C(CantorLindelof, ℝ)) :
    {x : ℕ → Bool | f (OnePointLindelof.some x) ≠ f OnePointLindelof.infty}.Countable := by
  obtain ⟨U, hUo, hinfU, hconst⟩ := exists_open_infty_const_of_continuous_cantorLindelof f
  have hsub : {x : ℕ → Bool | f (OnePointLindelof.some x) ≠ f OnePointLindelof.infty} ⊆
      {x : ℕ → Bool | OnePointLindelof.some x ∉ U} :=
    fun x hx hxU ↦ hx (hconst (OnePointLindelof.some x) hxU)
  exact (OnePointLindelof.isOpen_iff.mp hUo hinfU).mono hsub

private lemma continuum_pow_aleph0_eq :
    Cardinal.continuum.{0} ^ Cardinal.aleph0.{0} = Cardinal.continuum.{0} := by
  rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

private lemma continuum_mul_self_eq :
    Cardinal.continuum.{0} * Cardinal.continuum.{0} = Cardinal.continuum.{0} :=
  Cardinal.mul_eq_self Cardinal.aleph0_le_continuum

/-- The ring $C(\mathfrak{C}, \mathbb{R})$ of continuous real-valued functions on
`CantorLindelof` has cardinality continuum $\mathfrak{c}$. -/
theorem mk_continuousMap_cantorLindelof_eq_continuum :
    #(C(CantorLindelof, ℝ)) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · classical
    let suppGraph : C(CantorLindelof, ℝ) → Set (Option ((ℕ → Bool) × ℝ)) := fun f ↦
      insert none ((fun x : ℕ → Bool ↦ Option.some (x, f (OnePointLindelof.some x))) ''
        {x : ℕ → Bool | f (OnePointLindelof.some x) ≠ f OnePointLindelof.infty})
    have hcnt : ∀ f : C(CantorLindelof, ℝ),
        (suppGraph f).Countable ∧ (suppGraph f).Nonempty := fun f ↦
      ⟨((countable_some_ne_infty_of_continuous_cantorLindelof f).image _).insert none,
        ⟨none, Set.mem_insert _ _⟩⟩
    let seqOf : C(CantorLindelof, ℝ) → ℕ → Option ((ℕ → Bool) × ℝ) := fun f ↦
      Classical.choose ((hcnt f).1.exists_eq_range (hcnt f).2)
    have hseqOf : ∀ f : C(CantorLindelof, ℝ), Set.range (seqOf f) = suppGraph f := fun f ↦
      (Classical.choose_spec ((hcnt f).1.exists_eq_range (hcnt f).2)).symm
    let encode : C(CantorLindelof, ℝ) → ℝ × (ℕ → Option ((ℕ → Bool) × ℝ)) := fun f ↦
      (f OnePointLindelof.infty, seqOf f)
    have hencode_inj : Function.Injective encode := by
      intro f₁ f₂ h
      have hinf : f₁ OnePointLindelof.infty = f₂ OnePointLindelof.infty := congrArg Prod.fst h
      have hgr : suppGraph f₁ = suppGraph f₂ := by
        have hseq : seqOf f₁ = seqOf f₂ := congrArg Prod.snd h
        rw [← hseqOf f₁, ← hseqOf f₂, hseq]
      ext z
      rcases cantorLindelof_eq_infty_or_some z with rfl | ⟨x, rfl⟩
      · exact hinf
      · by_cases hx₁ : f₁ (OnePointLindelof.some x) ≠ f₁ OnePointLindelof.infty
        · have hmem₁ : Option.some (x, f₁ (OnePointLindelof.some x)) ∈ suppGraph f₁ :=
            Set.mem_insert_of_mem _ ⟨x, hx₁, rfl⟩
          rw [hgr] at hmem₁
          rcases hmem₁ with hnone | ⟨x', _, hsome⟩
          · cases hnone
          · have hpair := Option.some.inj hsome
            obtain rfl : x' = x := congrArg Prod.fst hpair
            exact (congrArg Prod.snd hpair).symm
        · push Not at hx₁
          by_cases hx₂ : f₂ (OnePointLindelof.some x) ≠ f₂ OnePointLindelof.infty
          · have hmem₂ : Option.some (x, f₂ (OnePointLindelof.some x)) ∈ suppGraph f₂ :=
              Set.mem_insert_of_mem _ ⟨x, hx₂, rfl⟩
            rw [← hgr] at hmem₂
            rcases hmem₂ with hnone | ⟨x', hx'₁, hsome⟩
            · cases hnone
            · have hpair := Option.some.inj hsome
              obtain rfl : x' = x := congrArg Prod.fst hpair
              exact False.elim (hx'₁ hx₁)
          · push Not at hx₂
            exact hx₁.trans (hinf.trans hx₂.symm)
    have hcard_opt : #(Option ((ℕ → Bool) × ℝ)) = Cardinal.continuum := by
      rw [Cardinal.mk_option, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
        mk_cantorSpace, Cardinal.mk_real, continuum_mul_self_eq,
        Cardinal.add_one_eq Cardinal.aleph0_le_continuum]
    calc
      #(C(CantorLindelof, ℝ))
          ≤ #(ℝ × (ℕ → Option ((ℕ → Bool) × ℝ))) := Cardinal.mk_le_of_injective hencode_inj
      _ = #ℝ * #(ℕ → Option ((ℕ → Bool) × ℝ)) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      _ = Cardinal.continuum * (Cardinal.continuum ^ Cardinal.aleph0) := by
          rw [Cardinal.mk_real, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
            hcard_opt, Cardinal.mk_nat]
      _ = Cardinal.continuum := by rw [continuum_pow_aleph0_eq, continuum_mul_self_eq]
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective (f := ContinuousMap.const CantorLindelof) fun a b h ↦ ?_
    exact DFunLike.congr_fun h OnePointLindelof.infty

end Papers.arxiv_2211_16545
