module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2202_00920.MultiplicityComplexityTree

/-!
# Enumeration Algorithm and Multiplicity Shift for Fixed-Multiplicity Trees

This module formalizes Example 30, Algorithm 35 (`fixedMultComplexityAlg`), and the
multiplicity-preserving shift operator (`shiftMultiplicity`, Lemma A, Proposition B, and
Corollary C) from Section 4 of J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, and
A. Vigneron-Tenorio, *The complexity of a numerical semigroup*
(`main.tex`, arXiv:2202.00920, lines 594–719).

## Main declarations

- `mem_closure_two_odd_iff`, `closure_two_three_eq_ordinarySemigroup_two`,
  `example30_two_mul_add_one`, `example30_children_eq`, `example30_treeLevel`,
  `example30_fixedMultiplicitySemigroups_two` (Example 30).
- `childrenFinset`, `mem_childrenFinset_iff`, `coe_childrenFinset_eq`,
  `fixedMultComplexityLevelAlg`, `coe_fixedMultComplexityLevelAlg_eq_treeLevel`,
  `fixedMultComplexityAlg`, `algorithm35_coe_fixedMultComplexityAlg_eq`,
  `finite_fixedMultiplicity_complexity` (Algorithm 35).
- `shiftMultiplicity`, `lemmaA_shiftMultiplicity`, `propositionB_mapsTo_shiftMultiplicity`,
  `propositionB_injOn_shiftMultiplicity`, `corollaryC_card_le`
  (Lemma A, Proposition B, and Corollary C).

## Source correspondence

Source file: `main.tex` (arXiv:2202.00920, lines 594–719).

- : `mem_closure_two_odd_iff`, `example30_two_mul_add_one`,
  `example30_children_eq`, `example30_treeLevel`, `example30_fixedMultiplicitySemigroups_two`.
- Algorithm 35 (lines 663–675): `childrenFinset`, `fixedMultComplexityLevelAlg`,
  `fixedMultComplexityAlg`, `algorithm35_coe_fixedMultComplexityAlg_eq`,
  `finite_fixedMultiplicity_complexity`.
- : `shiftMultiplicity`, `lemmaA_shiftMultiplicity`.
- : `propositionB_mapsTo_shiftMultiplicity`,
  `propositionB_injOn_shiftMultiplicity`.
- : `corollaryC_card_le`.

## Formalization Notes

- Line 706 omits $S \neq \mathbb{N}$ (`S ≠ ⊤`); for $S = \top$,
  `shiftMultiplicity ⊤ = ⊤`, where $\mathrm{F}(\top) = -1 \neq 0$ and
  $\mathrm{C}(\top) = 0 \neq 1$.
- Line 718 writes $m \in \mathbb{N} \setminus \{0\}$; at $m = 1, c = 0$,
  $|\{S \in \mathcal{L}_1 \mid \mathrm{C}(S) = 0\}| = |\{\top\}| = 1 > 0 =
  |\{S \in \mathcal{L}_1 \mid \mathrm{C}(S) = 1\}|$. Formalization states Proposition B and
  Corollary C for `2 ≤ m`.
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open AddSubmonoid Digraph

section ExampleThirty

/-- Membership characterization for `⟨2, 2 * k + 1⟩`: an element `n : ℕ` lies in
`AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)` iff `n` is even or `2 * k + 1 ≤ n`. -/
theorem mem_closure_two_odd_iff (k n : ℕ) :
    n ∈ AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ) ↔ Even n ∨ 2 * k + 1 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr le_rfl
    | zero => exact Or.inl Even.zero
    | add a b _ _ iha ihb =>
      rcases iha with ⟨r, rfl⟩ | ha <;> rcases ihb with ⟨s, rfl⟩ | hb
      · exact Or.inl ⟨r + s, by omega⟩
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  · rintro (⟨r, rfl⟩ | hge)
    · have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ) := subset_closure (by simp)
      have h2r : 2 * r ∈ AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ) := by
        have hns := (AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)).nsmul_mem h2 r
        rwa [nsmul_eq_mul, mul_comm _ 2] at hns
      exact (two_mul r) ▸ h2r
    · have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ) := subset_closure (by simp)
      have ho : 2 * k + 1 ∈ AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ) :=
    subset_closure (by simp)
      rcases Nat.even_or_odd (n - (2 * k + 1)) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hmul : 2 * r ∈ AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ) := by
          simpa [nsmul_eq_mul, mul_comm] using
            (AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)).nsmul_mem h2 r
        have heq : 2 * k + 1 + 2 * r = n := by omega
        exact heq ▸ (AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)).add_mem ho hmul
      · have hmul : 2 * (r + k + 1) ∈ AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ) := by
          simpa [nsmul_eq_mul, mul_comm] using
            (AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)).nsmul_mem h2 (r + k + 1)
        have heq : 2 * (r + k + 1) = n := by omega
        exact heq ▸ hmul

/-- At `k = 1`, `AddSubmonoid.closure ({2, 3} : Set ℕ)` equals `ordinarySemigroup 2`. -/
theorem closure_two_three_eq_ordinarySemigroup_two :
    AddSubmonoid.closure ({2, 3} : Set ℕ) = ordinarySemigroup 2 := by
  ext n
  have h3 : (3 : ℕ) = 2 * 1 + 1 := rfl
  rw [h3, mem_closure_two_odd_iff, mem_ordinarySemigroup_iff]
  constructor
  · rintro (⟨r, rfl⟩ | hge)
    · rcases eq_or_ne r 0 with rfl | hr0
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl | hge)
    · exact Or.inl Even.zero
    · rcases Nat.even_or_odd n with hev | ⟨r, rfl⟩
      · exact Or.inl hev
      · exact Or.inr (by omega)

/-- For `1 ≤ k`, `S = ⟨2, 2 * k + 1⟩` is a numerical semigroup with multiplicity `2`, Frobenius
number `2 * k - 1`, minimal generating set `{2, 2 * k + 1}`, complexity `k`, and threshold
`childrenThreshold 2 S = 2 * k`. -/
theorem example30_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    let S := AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)
    S.IsNumericalSemigroup ∧
      S ∈ fixedMultiplicitySemigroups 2 ∧
      S.numericalMultiplicity = 2 ∧
      S.numericalFrobenius = ((2 * k - 1 : ℕ) : ℤ) ∧
      S.minimalGenerators = {2, 2 * k + 1} ∧
      numericalComplexity S = k ∧
      childrenThreshold 2 S = ((2 * k : ℕ) : ℤ) := by
  intro S
  have hS_ns : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound S).mpr
      ⟨2 * k + 1, fun n hn ↦ (mem_closure_two_odd_iff k n).mpr (Or.inr hn)⟩
  have h1_not : (1 : ℕ) ∉ S := by
    rw [mem_closure_two_odd_iff]
    rintro (⟨r, hr⟩ | hge) <;> omega
  have h2_mem : (2 : ℕ) ∈ S := subset_closure (by simp)
  have hm : S.numericalMultiplicity = 2 := by
    refine le_antisymm (numericalMultiplicity_le h2_mem (by omega)) ?_
    have hmem := numericalMultiplicity_mem hS_ns
    have hpos := numericalMultiplicity_pos hS_ns
    have hne1 : S.numericalMultiplicity ≠ 1 := fun h1 ↦ h1_not (h1 ▸ hmem)
    omega
  have hF_not : (2 * k - 1 : ℕ) ∉ S := by
    rw [mem_closure_two_odd_iff]
    rintro (⟨r, hr⟩ | hge) <;> omega
  have hF_gt : ∀ n : ℕ, (((2 * k - 1 : ℕ) : ℤ) < (n : ℤ)) → n ∈ S := by
    intro n hn
    rw [mem_closure_two_odd_iff]
    rcases Nat.even_or_odd n with hev | ⟨r, rfl⟩
    · exact Or.inl hev
    · exact Or.inr (by omega)
  have hF : S.numericalFrobenius = ((2 * k - 1 : ℕ) : ℤ) :=
    (numericalFrobenius_eq_natCast_iff S _).mpr ⟨hF_not, fun t ht ↦ hF_gt t (by omega)⟩
  have hmsg : S.minimalGenerators = {2, 2 * k + 1} := by
    ext x
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxS, hx0, hmin⟩
      rw [mem_closure_two_odd_iff] at hxS
      rcases hxS with ⟨r, rfl⟩ | hge
      · have hr1 : r = 1 := by
          by_contra! hr
          have hr2 : 2 ≤ r := by omega
          exact hmin 2 h2_mem (2 * (r - 1))
            ((mem_closure_two_odd_iff k _).mpr (Or.inl ⟨r - 1, by omega⟩))
            (by omega) (by omega) (by omega)
        exact Or.inl (by omega)
      · rcases eq_or_ne x (2 * k + 1) with rfl | hne
        · exact Or.inr rfl
        · exfalso
          have hxsub_mem : x - 2 ∈ S := by
            rw [mem_closure_two_odd_iff]
            rcases Nat.even_or_odd (x - 2) with hev | ⟨r, hr⟩
            · exact Or.inl hev
            · exact Or.inr (by omega)
          exact hmin 2 h2_mem (x - 2) hxsub_mem (by omega) (by omega) (by omega)
    · rintro (rfl | rfl)
      · refine ⟨h2_mem, by omega, fun a ha b hb ha0 hb0 hab ↦ ?_⟩
        have ha1 : a = 1 := by omega
        exact h1_not (ha1 ▸ ha)
      · refine ⟨subset_closure (by simp), by omega, fun a ha b hb ha0 hb0 hab ↦ ?_⟩
        rw [mem_closure_two_odd_iff] at ha hb
        rcases ha with ⟨ra, rfl⟩ | ha <;> rcases hb with ⟨rb, rfl⟩ | hb <;> omega
  have hC : numericalComplexity S = k := by
    have hfl := corollary22_numericalComplexity_eq_floor_add_one hS_ns
    rw [hF, hm] at hfl
    have hdiv : ⌊(((2 * k - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℕ) : ℚ)⌋ = (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
      have hcast : ((2 * k - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      push_cast
      constructor <;> linarith
    rw [hdiv] at hfl
    omega
  have hL : S ∈ fixedMultiplicitySemigroups 2 := ⟨hS_ns, hm⟩
  have hth : childrenThreshold 2 S = ((2 * k : ℕ) : ℤ) := by
    rw [childrenThreshold_eq_complexity_mul hL, hC]
    push_cast
    ring
  exact ⟨hS_ns, hL, hm, hF, hmsg, hC, hth⟩

/-- Step relation in `G(2)` (Example 30): for `1 ≤ k`, `⟨2, 2 * (k + 1) + 1⟩` is obtained by
removing `2 * k + 1` from `⟨2, 2 * k + 1⟩`, is adjacent to `⟨2, 2 * k + 1⟩` in `G(2)`, and is its
unique child in `G(2)`. -/
theorem example30_children_eq {k : ℕ} (hk : 1 ≤ k) :
    let T := AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)
    let S := AddSubmonoid.closure ({2, 2 * (k + 1) + 1} : Set ℕ)
    (S : Set ℕ) = (T : Set ℕ) \ {2 * k + 1} ∧
      (∀ (hS : S ∈ fixedMultiplicitySemigroups 2) (hT : T ∈ fixedMultiplicitySemigroups 2),
        (multiplicityDigraph 2).Adj ⟨S, hS⟩ ⟨T, hT⟩) ∧
      (∀ hT : T ∈ fixedMultiplicitySemigroups 2,
        {U : AddSubmonoid ℕ | ∃ hU : U ∈ fixedMultiplicitySemigroups 2,
          (multiplicityDigraph 2).Adj ⟨U, hU⟩ ⟨T, hT⟩} = {S}) := by
  intro T S
  obtain ⟨_, hTL, _, _, hT_msg, _, hT_th⟩ := example30_two_mul_add_one hk
  obtain ⟨_, hSL, _, _, _, _, _⟩ := example30_two_mul_add_one (by omega : 1 ≤ k + 1)
  have hST_coe : (S : Set ℕ) = (T : Set ℕ) \ {2 * k + 1} := by
    ext n
    rw [SetLike.mem_coe, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe,
      mem_closure_two_odd_iff, mem_closure_two_odd_iff]
    constructor
    · rintro (hev | hge)
      · exact ⟨Or.inl hev, fun heq ↦ by rcases hev with ⟨r, rfl⟩; omega⟩
      · exact ⟨Or.inr (by omega), fun heq ↦ by omega⟩
    · rintro ⟨hev | hge, hne⟩
      · exact Or.inl hev
      · rcases Nat.even_or_odd n with hev2 | ⟨r, hr⟩
        · exact Or.inl hev2
        · exact Or.inr (by omega)
  have h2k1_mem_T_msg : 2 * k + 1 ∈ T.minimalGenerators := by
    rw [hT_msg]
    simp
  have hST_eq : S = eraseGeneratorsSubmonoid T {2 * k + 1}
      (Set.singleton_subset_iff.mpr h2k1_mem_T_msg) := by
    ext n
    change n ∈ (S : Set ℕ) ↔ n ∈ (T : Set ℕ) \ {2 * k + 1}
    rw [hST_coe]
  have hchildren : ∀ hT : T ∈ fixedMultiplicitySemigroups 2,
      {U : AddSubmonoid ℕ | ∃ hU : U ∈ fixedMultiplicitySemigroups 2,
        (multiplicityDigraph 2).Adj ⟨U, hU⟩ ⟨T, hT⟩} = {S} := by
    intro hT
    rw [proposition29_children_eq (le_rfl : 2 ≤ 2) ⟨T, hT⟩]
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, hA_ne, hA_sub, rfl⟩
      have hA_eq : A = {2 * k + 1} := by
        apply Set.Subset.antisymm
        · intro x hx
          have hx' := hA_sub hx
          rw [Set.mem_ofPred_eq, hT_msg, hT_th, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx'
          rcases hx' with ⟨rfl | rfl, hgt⟩
          · omega
          · exact Set.mem_singleton _
        · obtain ⟨a, ha⟩ := hA_ne
          have ha' := hA_sub ha
          rw [Set.mem_ofPred_eq, hT_msg, hT_th, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha'
          rcases ha' with ⟨rfl | rfl, hgt⟩
          · omega
          · exact Set.singleton_subset_iff.mpr ha
      rw [hST_eq]
      ext n
      simp [hA_eq]
    · rintro rfl
      refine ⟨{2 * k + 1}, Set.singleton_nonempty _, ?_, hST_eq⟩
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Set.mem_ofPred_eq, hT_msg, hT_th]
      refine ⟨Or.inr rfl, ?_⟩
      push_cast
      omega
  refine ⟨hST_coe, ?_, hchildren⟩
  intro hS hT
  have hmem : S ∈ {U : AddSubmonoid ℕ | ∃ hU : U ∈ fixedMultiplicitySemigroups 2,
      (multiplicityDigraph 2).Adj ⟨U, hU⟩ ⟨T, hT⟩} := by
    rw [hchildren hT]
    rfl
  obtain ⟨_, hadj⟩ := hmem
  exact hadj

/-- Every level `N(G(2), n)` of the multiplicity-2 tree consists solely of
`⟨2, 2 * (n + 1) + 1⟩`. -/
theorem example30_treeLevel (n : ℕ) :
    Subtype.val '' (treeLevel (multiplicityDigraph 2) (multiplicityRoot (le_rfl : 2 ≤ 2)) n) =
      {AddSubmonoid.closure ({2, 2 * (n + 1) + 1} : Set ℕ)} := by
  induction n with
  | zero =>
    rw [proposition34_treeLevel_zero (corollary28_isRootedInTree (le_rfl : 2 ≤ 2)),
      Set.image_singleton]
    change ({ordinarySemigroup 2} : Set (AddSubmonoid ℕ)) = {AddSubmonoid.closure ({2, 3} : Set ℕ)}
    rw [closure_two_three_eq_ordinarySemigroup_two]
  | succ n ih =>
    rw [proposition34_treeLevel_succ (corollary28_isRootedInTree (le_rfl : 2 ≤ 2)) n]
    ext U
    simp only [Set.mem_image, mem_treeLevel_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨S, hS⟩, ⟨⟨T, hT⟩, hTd, hadj⟩, rfl⟩
      have hT_mem : T ∈ Subtype.val '' (treeLevel (multiplicityDigraph 2)
          (multiplicityRoot (le_rfl : 2 ≤ 2)) n) := ⟨⟨T, hT⟩, hTd, rfl⟩
      rw [ih, Set.mem_singleton_iff] at hT_mem
      subst hT_mem
      have hU_mem : S ∈ {W : AddSubmonoid ℕ | ∃ hW : W ∈ fixedMultiplicitySemigroups 2,
          (multiplicityDigraph 2).Adj ⟨W, hW⟩ ⟨AddSubmonoid.closure ({2,
      2 * (n + 1) + 1} : Set ℕ), hT⟩} :=
        ⟨hS, hadj⟩
      rw [(example30_children_eq (by omega : 1 ≤ n + 1)).2.2 hT, Set.mem_singleton_iff] at hU_mem
      exact hU_mem
    · rintro rfl
      obtain ⟨_, hSL, _, _, _, _, _⟩ := example30_two_mul_add_one (by omega : 1 ≤ n + 2)
      have hT_in : AddSubmonoid.closure ({2, 2 * (n + 1) + 1} : Set ℕ) ∈ Subtype.val ''
          (treeLevel (multiplicityDigraph 2) (multiplicityRoot (le_rfl : 2 ≤ 2)) n) := by
        rw [ih]
        rfl
      obtain ⟨T, hTd, hTeq⟩ := hT_in
      have hT : AddSubmonoid.closure ({2,
      2 * (n + 1) + 1} : Set ℕ) ∈ fixedMultiplicitySemigroups 2 :=
        hTeq ▸ T.2
      have hTd' : treeDepth (multiplicityDigraph 2) (multiplicityRoot (le_rfl : 2 ≤ 2))
          ⟨AddSubmonoid.closure ({2, 2 * (n + 1) + 1} : Set ℕ), hT⟩ = n := by
        have hTeq' : T = ⟨AddSubmonoid.closure ({2, 2 * (n + 1) + 1} : Set ℕ), hT⟩ :=
    Subtype.ext hTeq
        exact hTeq' ▸ hTd
      exact ⟨⟨AddSubmonoid.closure ({2, 2 * (n + 2) + 1} : Set ℕ), hSL⟩,
        ⟨⟨AddSubmonoid.closure ({2, 2 * (n + 1) + 1} : Set ℕ), hT⟩, hTd',
          (example30_children_eq (by omega : 1 ≤ n + 1)).2.1 hSL hT⟩, rfl⟩

/-- Complete classification of `L_2` (Example 30): the vertices of `G(2)` are precisely the
semigroups `⟨2, 2 * k + 1⟩` (`1 ≤ k`), where `k = C(S)`. -/
theorem example30_fixedMultiplicitySemigroups_two :
    fixedMultiplicitySemigroups 2 =
      {S : AddSubmonoid ℕ | ∃ k : ℕ, 1 ≤ k ∧
      S = AddSubmonoid.closure ({2, 2 * k + 1} : Set ℕ)} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hS
    have hd := proposition32_numericalComplexity_eq_treeDepth_add_one (le_rfl : 2 ≤ 2) ⟨S, hS⟩
    have hmem : S ∈ Subtype.val '' (treeLevel (multiplicityDigraph 2)
        (multiplicityRoot (le_rfl : 2 ≤ 2)) (treeDepth (multiplicityDigraph 2)
          (multiplicityRoot (le_rfl : 2 ≤ 2)) ⟨S, hS⟩)) :=
      ⟨⟨S, hS⟩, rfl, rfl⟩
    rw [example30_treeLevel, Set.mem_singleton_iff] at hmem
    refine ⟨treeDepth (multiplicityDigraph 2) (multiplicityRoot (le_rfl : 2 ≤ 2)) ⟨S, hS⟩ + 1,
      by omega, hmem⟩
  · rintro ⟨k, hk, rfl⟩
    exact (example30_two_mul_add_one hk).2.1

end ExampleThirty

section AlgorithmThirtyFive

/-- Finite set of all children of `T` in `G(m)` computed via Proposition 29 as
`{T \ B | ∅ ≠ B ⊆ {x ∈ msg(T) | childrenThreshold m T < x}}`. -/
noncomputable def childrenFinset (m : ℕ) (T : AddSubmonoid ℕ) : Finset (AddSubmonoid ℕ) := by
  classical
  exact ((T.finite_minimalGenerators.toFinset.filter
    (fun x : ℕ ↦ childrenThreshold m T < (x : ℤ))).powerset.filter
    Finset.Nonempty).attach.image
    (fun ⟨B, hB⟩ ↦
      eraseGeneratorsSubmonoid T (B : Set ℕ) fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hB
        exact T.finite_minimalGenerators.mem_toFinset.mp (Finset.mem_filter.mp (hB.1 hx)).1)

/-- Membership characterization for `childrenFinset`. -/
theorem mem_childrenFinset_iff {m : ℕ} {T S : AddSubmonoid ℕ} :
    S ∈ childrenFinset m T ↔
      ∃ A : Set ℕ, A.Nonempty ∧
        ∃ hA : A ⊆ {x ∈ T.minimalGenerators | childrenThreshold m T < (x : ℤ)},
        S = eraseGeneratorsSubmonoid T A (fun _ hx ↦ (hA hx).1) := by
  unfold childrenFinset
  classical
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨B, ⟨hB_sub, hB_ne⟩, rfl⟩
    refine ⟨(B : Set ℕ), Finset.coe_nonempty.mpr hB_ne, fun x hx ↦ ?_, rfl⟩
    have hx' := Finset.mem_filter.mp (hB_sub hx)
    exact ⟨T.finite_minimalGenerators.mem_toFinset.mp hx'.1, hx'.2⟩
  · rintro ⟨A, hA_ne, hA_sub, rfl⟩
    have hA_fin : A.Finite := T.finite_minimalGenerators.subset fun _ hx ↦ (hA_sub hx).1
    refine ⟨hA_fin.toFinset, ⟨fun x hx ↦ Finset.mem_filter.mpr ?_, ?_⟩, ?_⟩
    · rw [hA_fin.mem_toFinset] at hx
      exact ⟨T.finite_minimalGenerators.mem_toFinset.mpr (hA_sub hx).1, (hA_sub hx).2⟩
    · rw [← Finset.coe_nonempty, hA_fin.coe_toFinset]
      exact hA_ne
    · ext n
      simp only [mem_eraseGeneratorsSubmonoid_iff, hA_fin.coe_toFinset]
      exact (mem_eraseGeneratorsSubmonoid_iff (fun _ hx ↦ (hA_sub hx).1)).symm

/-- For `2 ≤ m` and `T ∈ L_m`, `(childrenFinset m T : Set (AddSubmonoid ℕ))` equals the set of
children of `T` in `G(m)`. -/
theorem coe_childrenFinset_eq {m : ℕ} (hm : 2 ≤ m) (T : ↥(fixedMultiplicitySemigroups m)) :
    (childrenFinset m T.1 : Set (AddSubmonoid ℕ)) =
      {S : AddSubmonoid ℕ | ∃ hS : S ∈ fixedMultiplicitySemigroups m,
        (multiplicityDigraph m).Adj ⟨S, hS⟩ T} := by
  rw [proposition29_children_eq hm T]
  ext S
  simp only [Finset.mem_coe, mem_childrenFinset_iff, Set.mem_ofPred_eq]

/-- Iterative level computation `A_n` for Algorithm 35 starting at `A_0 = {{0, m, →}}` and
taking `childrenFinset m` at each step. -/
noncomputable def fixedMultComplexityLevelAlg (m : ℕ) : ℕ → Finset (AddSubmonoid ℕ)
  | 0 => {ordinarySemigroup m}
  | n + 1 => by
    classical
    exact (fixedMultComplexityLevelAlg m n).biUnion (childrenFinset m)

/-- Base case `n = 0` of `fixedMultComplexityLevelAlg`. -/
@[simp]
theorem fixedMultComplexityLevelAlg_zero (m : ℕ) :
    fixedMultComplexityLevelAlg m 0 = {ordinarySemigroup m} :=
  rfl

/-- Recursive step of `fixedMultComplexityLevelAlg`. -/
theorem fixedMultComplexityLevelAlg_succ (m n : ℕ) :
    fixedMultComplexityLevelAlg m (n + 1) = by
      classical
      exact (fixedMultComplexityLevelAlg m n).biUnion (childrenFinset m) :=
  rfl

/-- For `2 ≤ m` and `n : ℕ`, `(fixedMultComplexityLevelAlg m n : Set (AddSubmonoid ℕ))` equals the
image of level `N(G(m), n)` in `AddSubmonoid ℕ`. -/
theorem coe_fixedMultComplexityLevelAlg_eq_treeLevel {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (fixedMultComplexityLevelAlg m n : Set (AddSubmonoid ℕ)) =
      Subtype.val '' (treeLevel (multiplicityDigraph m) (multiplicityRoot hm) n) := by
  induction n with
  | zero =>
    rw [proposition34_treeLevel_zero (corollary28_isRootedInTree hm),
      Set.image_singleton, fixedMultComplexityLevelAlg_zero, Finset.coe_singleton]
    rfl
  | succ n ih =>
    rw [proposition34_treeLevel_succ (corollary28_isRootedInTree hm) n]
    ext S
    simp only [Finset.mem_coe, fixedMultComplexityLevelAlg_succ, Finset.mem_biUnion,
      Set.mem_image, mem_treeLevel_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨T, hT_alg, hS_child⟩
      have hT_mem : T ∈ (fixedMultComplexityLevelAlg m n : Set (AddSubmonoid ℕ)) := hT_alg
      rw [ih] at hT_mem
      obtain ⟨⟨T', hT'⟩, hT'd, rfl⟩ := hT_mem
      have hS_mem : S ∈ (childrenFinset m T' : Set (AddSubmonoid ℕ)) := hS_child
      rw [coe_childrenFinset_eq hm ⟨T', hT'⟩] at hS_mem
      obtain ⟨hS, hadj⟩ := hS_mem
      exact ⟨⟨S, hS⟩, ⟨⟨T', hT'⟩, hT'd, hadj⟩, rfl⟩
    · rintro ⟨⟨S', hS'⟩, ⟨⟨T', hT'⟩, hT'd, hadj⟩, rfl⟩
      have hT_mem : T' ∈ Subtype.val '' (treeLevel (multiplicityDigraph m)
          (multiplicityRoot hm) n) := ⟨⟨T', hT'⟩, hT'd, rfl⟩
      rw [← ih] at hT_mem
      refine ⟨T', hT_mem, ?_⟩
      have hS_mem : S' ∈ {U : AddSubmonoid ℕ | ∃ hU : U ∈ fixedMultiplicitySemigroups m,
          (multiplicityDigraph m).Adj ⟨U, hU⟩ ⟨T', hT'⟩} := ⟨hS', hadj⟩
      rw [← coe_childrenFinset_eq hm ⟨T', hT'⟩] at hS_mem
      exact hS_mem

/-- Algorithm 35: finite set of all numerical semigroups with multiplicity `m` and complexity `c`,
obtained by running `c - 1` child-expansion steps from `{0, m, →}` (returning `∅` when `c = 0`). -/
noncomputable def fixedMultComplexityAlg (m c : ℕ) : Finset (AddSubmonoid ℕ) :=
  if c = 0 then ∅ else fixedMultComplexityLevelAlg m (c - 1)

/-- Definitional unfolding of `fixedMultComplexityAlg`. -/
theorem fixedMultComplexityAlg_def (m c : ℕ) :
    fixedMultComplexityAlg m c =
      if c = 0 then ∅ else fixedMultComplexityLevelAlg m (c - 1) :=
  rfl

/-- Correctness of Algorithm 35: for `2 ≤ m` and `c : ℕ`, `(fixedMultComplexityAlg m c : Set _)`
equals `{S ∈ L_m | C(S) = c}`. -/
theorem algorithm35_coe_fixedMultComplexityAlg_eq {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    (fixedMultComplexityAlg m c : Set (AddSubmonoid ℕ)) =
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c} := by
  cases c with
  | zero =>
    simp only [fixedMultComplexityAlg_def, ↓reduceIte, Finset.coe_empty]
    ext S
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    intro hS hC0
    have hC1 := one_le_numericalComplexity_of_mem_fixedMultiplicitySemigroups hm hS
    omega
  | succ n =>
    simp only [fixedMultComplexityAlg_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [coe_fixedMultComplexityLevelAlg_eq_treeLevel hm n]
    ext S
    simp only [Set.mem_image, mem_treeLevel_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨S', hS'⟩, hSd, rfl⟩
      refine ⟨hS', ?_⟩
      rw [proposition32_numericalComplexity_eq_treeDepth_add_one hm ⟨S', hS'⟩, hSd]
    · rintro ⟨hS, hC⟩
      refine ⟨⟨S, hS⟩, ?_, rfl⟩
      have hd := proposition32_numericalComplexity_eq_treeDepth_add_one hm ⟨S, hS⟩
      rw [hC] at hd
      exact (Nat.succ.inj hd).symm

/-- Finiteness of `{S ∈ L_m | C(S) = c}` for `2 ≤ m` and `c : ℕ`. -/
theorem finite_fixedMultiplicity_complexity {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    {S : AddSubmonoid ℕ |
      S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c}.Finite := by
  rw [← algorithm35_coe_fixedMultComplexityAlg_eq hm c]
  exact Finset.finite_toSet _

end AlgorithmThirtyFive

section MultiplicityShift

/-- The multiplicity-shifted submonoid `({m(S)} + S) ∪ {0}` of `S : AddSubmonoid ℕ`, defined as
the additive submonoid generated by `{m(S) + s | s ∈ S}`. -/
def shiftMultiplicity (S : AddSubmonoid ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure {n : ℕ | ∃ s ∈ S, n = S.numericalMultiplicity + s}

/-- Definitional unfolding of `shiftMultiplicity`. -/
theorem shiftMultiplicity_def (S : AddSubmonoid ℕ) :
    shiftMultiplicity S = AddSubmonoid.closure {n : ℕ | ∃ s ∈ S, n = S.numericalMultiplicity + s} :=
  rfl

/-- When `S.numericalMultiplicity ∈ S`, the underlying set of `shiftMultiplicity S` is
`{0} ∪ ({m(S)} + S)`. -/
theorem coe_shiftMultiplicity_of_mem {S : AddSubmonoid ℕ} (hm : S.numericalMultiplicity ∈ S) :
    (shiftMultiplicity S : Set ℕ) =
      {n : ℕ | n = 0 ∨ ∃ s ∈ S, n = S.numericalMultiplicity + s} := by
  ext n
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hn
    rw [shiftMultiplicity_def] at hn
    induction hn using closure_induction with
    | mem x hx => exact Or.inr hx
    | zero => exact Or.inl rfl
    | add a b _ _ iha ihb =>
      rcases iha with rfl | ⟨sa, hsa, rfl⟩
      · simpa using ihb
      · rcases ihb with rfl | ⟨sb, hsb, rfl⟩
        · exact Or.inr ⟨sa, hsa, by simp⟩
        · exact Or.inr ⟨S.numericalMultiplicity + sa + sb,
            S.add_mem (S.add_mem hm hsa) hsb, by omega⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact (shiftMultiplicity S).zero_mem
    · exact subset_closure ⟨s, hs, rfl⟩

/-- Membership characterization for `shiftMultiplicity` when
`S.numericalMultiplicity ∈ S`. -/
theorem mem_shiftMultiplicity_iff_of_mem {S : AddSubmonoid ℕ} (hm : S.numericalMultiplicity ∈ S)
    {n : ℕ} :
    n ∈ shiftMultiplicity S ↔ n = 0 ∨ ∃ s ∈ S, n = S.numericalMultiplicity + s := by
  change n ∈ (shiftMultiplicity S : Set ℕ) ↔ _
  rw [coe_shiftMultiplicity_of_mem hm]
  rfl

/-- At `S = ⊤`, `shiftMultiplicity ⊤ = ⊤` (boundary witness for Lemma A). -/
@[simp]
theorem shiftMultiplicity_top : shiftMultiplicity (⊤ : AddSubmonoid ℕ) = ⊤ := by
  ext n
  rw [mem_shiftMultiplicity_iff_of_mem trivial]
  simp only [mem_top, iff_true]
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    refine Or.inr ⟨k, trivial, ?_⟩
    have hm1 : (⊤ : AddSubmonoid ℕ).numericalMultiplicity = 1 :=
      le_antisymm (numericalMultiplicity_le trivial (by omega))
        (numericalMultiplicity_pos isNumericalSemigroup_top)
    omega

/-- Lemma A: for any proper numerical semigroup `S ≠ ⊤`, `T = ({m(S)} + S) ∪ {0}` is a numerical
semigroup with `m(T) = m(S)`, `F(T) = F(S) + m(S)`, and `C(T) = C(S) + 1`. -/
theorem lemmaA_shiftMultiplicity {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) :
    let T := shiftMultiplicity S
    T.IsNumericalSemigroup ∧
      T.numericalMultiplicity = S.numericalMultiplicity ∧
      T.numericalFrobenius = S.numericalFrobenius + (S.numericalMultiplicity : ℤ) ∧
      (numericalComplexity T) = numericalComplexity S + 1 := by
  intro T
  have hm_mem : S.numericalMultiplicity ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hm_two : 2 ≤ S.numericalMultiplicity := by
    have hne1 : S.numericalMultiplicity ≠ 1 := fun h1 ↦ by
      have h1_mem : (1 : ℕ) ∈ S := h1 ▸ hm_mem
      exact hSne (eq_top_iff.mpr fun k _ ↦ by simpa using S.nsmul_mem h1_mem k)
    omega
  have hT_ns : T.IsNumericalSemigroup := by
    rw [isNumericalSemigroup_iff_exists_bound]
    refine ⟨S.numericalConductor + S.numericalMultiplicity, fun n hn ↦ ?_⟩
    rw [mem_shiftMultiplicity_iff_of_mem hm_mem]
    refine Or.inr ⟨n - S.numericalMultiplicity,
      mem_of_numericalConductor_le hS (by omega), by omega⟩
  have hT_m : T.numericalMultiplicity = S.numericalMultiplicity := by
    have hm_in_T : S.numericalMultiplicity ∈ T := by
      rw [mem_shiftMultiplicity_iff_of_mem hm_mem]
      exact Or.inr ⟨0, S.zero_mem, by simp⟩
    refine le_antisymm (numericalMultiplicity_le hm_in_T hm_pos) ?_
    have hTm_mem := numericalMultiplicity_mem hT_ns
    have hTm_pos := numericalMultiplicity_pos hT_ns
    rw [mem_shiftMultiplicity_iff_of_mem hm_mem] at hTm_mem
    rcases hTm_mem with h0 | ⟨s, _, heq⟩
    · omega
    · omega
  have hF_nonneg : 0 ≤ S.numericalFrobenius := by
    by_contra! hlt
    have h1_mem : (1 : ℕ) ∈ S := mem_of_numericalFrobenius_lt hS (by omega)
    exact hSne (eq_top_iff.mpr fun k _ ↦ by simpa using S.nsmul_mem h1_mem k)
  let f : ℕ := (S.numericalFrobenius + (S.numericalMultiplicity : ℤ)).toNat
  have hf_cast : (f : ℤ) = S.numericalFrobenius + (S.numericalMultiplicity : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hf_not : f ∉ T := by
    rw [mem_shiftMultiplicity_iff_of_mem hm_mem]
    rintro (h0 | ⟨s, hsS, heq⟩)
    · omega
    · have hsF : (s : ℤ) = S.numericalFrobenius := by omega
      exact (mem_pseudoFrobeniusSet_iff.mp (numericalFrobenius_mem_pseudoFrobeniusSet hS)).1
        s hsS hsF
  have hf_gt : ∀ n : ℕ, (f : ℤ) < (n : ℤ) → n ∈ T := by
    intro n hn
    rw [mem_shiftMultiplicity_iff_of_mem hm_mem]
    refine Or.inr ⟨n - S.numericalMultiplicity, ?_, by omega⟩
    exact mem_of_numericalFrobenius_lt hS (by omega)
  have hT_F : T.numericalFrobenius = S.numericalFrobenius + (S.numericalMultiplicity : ℤ) :=
    ((numericalFrobenius_eq_natCast_iff T f).mpr
      ⟨hf_not, fun t ht ↦ hf_gt t (by omega)⟩).trans hf_cast
  have hT_C : (numericalComplexity T) = numericalComplexity S + 1 := by
    have hCT := corollary22_numericalComplexity_eq_floor_add_one hT_ns
    have hCS := corollary22_numericalComplexity_eq_floor_add_one hS
    rw [hT_F, hT_m] at hCT
    have hm_ne : (S.numericalMultiplicity : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hdiv : ((S.numericalFrobenius + (S.numericalMultiplicity : ℤ) : ℤ) : ℚ) /
        (S.numericalMultiplicity : ℚ) =
        (S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ) + 1 := by
      push_cast
      rw [add_div, div_self hm_ne]
    rw [hdiv, Int.floor_add_one] at hCT
    omega
  exact ⟨hT_ns, hT_m, hT_F, hT_C⟩

/-- Proposition B (mapping property): for `2 ≤ m` and `c : ℕ`, `shiftMultiplicity` maps
`{S ∈ L_m | C(S) = c}` into `{S ∈ L_m | C(S) = c + 1}`. -/
theorem propositionB_mapsTo_shiftMultiplicity {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    Set.MapsTo shiftMultiplicity
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c}
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c + 1} := by
  rintro S ⟨hS, hC⟩
  have hSne : S ≠ ⊤ := ne_top_of_mem_fixedMultiplicitySemigroups hm hS
  obtain ⟨hT_ns, hT_m, _, hT_C⟩ := lemmaA_shiftMultiplicity hS.1 hSne
  exact ⟨⟨hT_ns, hT_m.trans hS.2⟩, hT_C.trans (congrArg (· + 1) hC)⟩

/-- Proposition B (injectivity): for `2 ≤ m` and `c : ℕ`, `shiftMultiplicity` is injective on
`{S ∈ L_m | C(S) = c}`. -/
theorem propositionB_injOn_shiftMultiplicity {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    Set.InjOn shiftMultiplicity
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c} := by
  rintro S₁ ⟨hS₁, _⟩ S₂ ⟨hS₂, _⟩ heq
  have hm₁ : S₁.numericalMultiplicity ∈ S₁ := numericalMultiplicity_mem hS₁.1
  have hm₂ : S₂.numericalMultiplicity ∈ S₂ := numericalMultiplicity_mem hS₂.1
  ext s
  have hiff₁ : s ∈ S₁ ↔ m + s ∈ shiftMultiplicity S₁ := by
    rw [mem_shiftMultiplicity_iff_of_mem hm₁, hS₁.2]
    constructor
    · intro hs
      exact Or.inr ⟨s, hs, rfl⟩
    · rintro (h0 | ⟨s', hs', heqs⟩)
      · omega
      · have : s = s' := by omega
        exact this ▸ hs'
  have hiff₂ : s ∈ S₂ ↔ m + s ∈ shiftMultiplicity S₂ := by
    rw [mem_shiftMultiplicity_iff_of_mem hm₂, hS₂.2]
    constructor
    · intro hs
      exact Or.inr ⟨s, hs, rfl⟩
    · rintro (h0 | ⟨s', hs', heqs⟩)
      · omega
      · have : s = s' := by omega
        exact this ▸ hs'
  rw [hiff₁, heq, ← hiff₂]

/-- Corollary C: for `2 ≤ m` and `c : ℕ`, the cardinality of `{S ∈ L_m | C(S) = c}` is at most
that of `{S ∈ L_m | C(S) = c + 1}`. -/
theorem corollaryC_card_le {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    Nat.card {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c} ≤
      Nat.card {S : AddSubmonoid ℕ |
        S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c + 1} := by
  have hfin₂ := finite_fixedMultiplicity_complexity hm (c + 1)
  have : Finite
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c + 1} :=
    hfin₂.to_subtype
  let f :
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c} →
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups m ∧ numericalComplexity S = c + 1} :=
    fun S ↦ ⟨shiftMultiplicity S.1, propositionB_mapsTo_shiftMultiplicity hm c S.2⟩
  refine Nat.card_le_card_of_injective f fun S₁ S₂ hfeq ↦ Subtype.ext ?_
  exact propositionB_injOn_shiftMultiplicity hm c S₁.2 S₂.2 (congrArg Subtype.val hfeq)

end MultiplicityShift

end Papers.arxiv_2202_00920
