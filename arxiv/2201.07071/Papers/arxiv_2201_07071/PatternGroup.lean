module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.UpperUnitriangularCommutator
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Pattern Subgroups of Upper-Unitriangular Groups and Their Abelianizations

This module formalizes pattern subgroups of `TauCeti.upperUnitriangularGroup (Fin n) F` over an
arbitrary ring `F`, their transvection generating sets, their cardinalities over finite rings,
Isaacs's commutator-subgroup and abelianization description via minimal pairs, and the explicit
abelianization indices of the pattern subgroups `P_{n, i}` (`trivialColSubgroup`) and
`Q_{n, i_1, i_2}` (`qSubgroup`).

## Main declarations

* `Papers.arxiv_2201_07071.IsClosedPattern`,
  `Papers.arxiv_2201_07071.patternSubgroup`,
  `Papers.arxiv_2201_07071.patternSubgroupEquiv`,
  `Papers.arxiv_2201_07071.card_patternSubgroup`,
  `Papers.arxiv_2201_07071.patternSubgroup_eq_closure_upperTransvection`: closed patterns,
  their pattern subgroups, coordinate bijections, cardinalities, and transvection generation.
* `Papers.arxiv_2201_07071.minimalPairs`,
  `Papers.arxiv_2201_07071.nonMinimalPairs`,
  `Papers.arxiv_2201_07071.isClosedPattern_nonMinimalPairs`,
  `Papers.arxiv_2201_07071.minimalCoordHom`,
  `Papers.arxiv_2201_07071.commutator_patternSubgroup_eq`,
  `Papers.arxiv_2201_07071.abelianizationPatternSubgroupEquiv`,
  `Papers.arxiv_2201_07071.index_commutator_patternSubgroup`,
  `Papers.arxiv_2201_07071.card_abelianization_patternSubgroup`,
  `Papers.arxiv_2201_07071.index_commutator_upperUnitriangularGroup`: minimal and
  non-minimal pairs, Isaacs's commutator subgroup theorem for pattern groups, and abelianization
  indices.
* `Papers.arxiv_2201_07071.trivialColPattern`,
  `Papers.arxiv_2201_07071.trivialColSubgroup`,
  `Papers.arxiv_2201_07071.trivialColSubgroup_eq_patternSubgroup`,
  `Papers.arxiv_2201_07071.card_minimalPairs_trivialColPattern`,
  `Papers.arxiv_2201_07071.card_minimalPairs_trivialColPattern_last`,
  `Papers.arxiv_2201_07071.index_commutator_trivialColSubgroup`,
  `Papers.arxiv_2201_07071.index_commutator_trivialColSubgroup_last`: the subgroups
  `P_{n, i}` with trivial `i`-th column and their commutator indices.
* `Papers.arxiv_2201_07071.qPattern`,
  `Papers.arxiv_2201_07071.qSubgroup`,
  `Papers.arxiv_2201_07071.qSubgroup_eq_patternSubgroup`,
  `Papers.arxiv_2201_07071.card_minimalPairs_qPattern`,
  `Papers.arxiv_2201_07071.card_minimalPairs_qPattern_last`,
  `Papers.arxiv_2201_07071.index_commutator_qSubgroup`,
  `Papers.arxiv_2201_07071.index_commutator_qSubgroup_last`,
  `Papers.arxiv_2201_07071.index_commutator_qSubgroup_four_zero_three`: the subgroups
  `Q_{n, i_1, i_2}`, their commutator indices, and the boundary witness at `Q_{4, 1, 4}`.
* `Papers.arxiv_2201_07071.trivialColSubgroup_zero_eq_top`,
  `Papers.arxiv_2201_07071.qSubgroup_zero_one_eq_top`,
  `Papers.arxiv_2201_07071.isMulCommutative_trivialColSubgroup_three_one`,
  `Papers.arxiv_2201_07071.card_trivialColSubgroup_three_one`,
  `Papers.arxiv_2201_07071.card_upperUnitriangularGroup`: structural identities and order
  formulas for small and full upper-unitriangular groups.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`:
  - Section 3 (definition of `P_{n, i}`): `trivialColPattern`, `trivialColSubgroup`,
    `trivialColSubgroup_eq_patternSubgroup`, `trivialColSubgroup_zero_eq_top`.
  - Section 3 (Eq. (3.6)): `qPattern`, `qSubgroup`, `qSubgroup_eq_patternSubgroup`,
    `qSubgroup_zero_one_eq_top`.
  - Section 4: `IsClosedPattern`, `patternSubgroup`, `card_patternSubgroup`,
    `patternSubgroup_eq_closure_upperTransvection`, `minimalPairs`, `nonMinimalPairs`,
    `commutator_patternSubgroup_eq`, `index_commutator_patternSubgroup`,
    `card_abelianization_patternSubgroup`.
  - Section 4 (Eq. (4.1)): `card_minimalPairs_trivialColPattern`,
    `index_commutator_trivialColSubgroup`.
  - Section 4 (Eq. (4.2)): `card_minimalPairs_qPattern`, `index_commutator_qSubgroup`,
    `card_minimalPairs_qPattern_last`, `index_commutator_qSubgroup_last`,
    `index_commutator_qSubgroup_four_zero_three`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2201_07071

open TauCeti TauCeti.UpperUnitriangularGroup

/-! ### 1. Closed Patterns and Pattern Subgroups -/

section ClosedPattern

/-- A finite set `P` of pairs in `Fin n × Fin n` is a *closed pattern* if every `(i, j) ∈ P`
satisfies `i < j` and `P` is closed under transitivity: `(i, j) ∈ P` and `(j, k) ∈ P` imply
`(i, k) ∈ P`. -/
def IsClosedPattern {n : ℕ} (P : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ P, p.1 < p.2) ∧ (∀ i j k, (i, j) ∈ P → (j, k) ∈ P → (i, k) ∈ P)

/-- Unfolding identity for `IsClosedPattern`. -/
theorem isClosedPattern_def {n : ℕ} (P : Finset (Fin n × Fin n)) :
    IsClosedPattern P ↔
      (∀ p ∈ P, p.1 < p.2) ∧ (∀ i j k, (i, j) ∈ P → (j, k) ∈ P → (i, k) ∈ P) :=
  Iff.rfl

/-- Every pair `(i, j)` in a closed pattern satisfies `i < j`. -/
theorem IsClosedPattern.lt_of_mem {n : ℕ} {P : Finset (Fin n × Fin n)} (hP : IsClosedPattern P)
    {i j : Fin n} (h : (i, j) ∈ P) : i < j :=
  hP.1 (i, j) h

/-- Closed patterns are transitively closed. -/
theorem IsClosedPattern.trans {n : ℕ} {P : Finset (Fin n × Fin n)} (hP : IsClosedPattern P)
    {i j k : Fin n} (hij : (i, j) ∈ P) (hjk : (j, k) ∈ P) : (i, k) ∈ P :=
  hP.2 i j k hij hjk

/-- The full closed pattern consisting of all strict upper-triangular index pairs `(i, j)` with
`i < j` in `Fin n × Fin n`. -/
def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Unfolding identity for `strictUpperPairs`. -/
theorem strictUpperPairs_def (n : ℕ) :
    strictUpperPairs n = Finset.univ.filter fun p ↦ p.1 < p.2 := by
  rfl

@[simp, grind =]
theorem mem_strictUpperPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ strictUpperPairs n ↔ p.1 < p.2 := by
  simp [strictUpperPairs]

/-- The set of all strict upper-triangular pairs in `Fin n × Fin n` is a closed pattern. -/
theorem isClosedPattern_strictUpperPairs (n : ℕ) : IsClosedPattern (strictUpperPairs n) :=
  ⟨fun _ hp ↦ mem_strictUpperPairs_iff.mp hp,
    fun _ _ _ hij hjk ↦ mem_strictUpperPairs_iff.mpr
      ((mem_strictUpperPairs_iff.mp hij).trans (mem_strictUpperPairs_iff.mp hjk))⟩

/-- There are `n * (n - 1) / 2` strict upper-triangular pairs in `Fin n × Fin n`. -/
theorem card_strictUpperPairs (n : ℕ) : (strictUpperPairs n).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [strictUpperPairs]
  | succ n ih =>
      let S₁ : Finset (Fin (n + 1) × Fin (n + 1)) :=
        (strictUpperPairs n).image (Prod.map Fin.castSucc Fin.castSucc)
      let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) :=
        Finset.univ.image fun k : Fin n ↦ (k.castSucc, Fin.last n)
      have hunion : strictUpperPairs (n + 1) = S₁ ∪ S₂ := by
        ext ⟨i, j⟩
        simp only [S₁, S₂, mem_strictUpperPairs_iff, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · intro hij
          have hij' : i.val < j.val := hij
          by_cases hj : j = Fin.last n
          · right
            have hjl : j.val = n := congrArg Fin.val hj
            exact ⟨⟨i.val, by omega⟩, Fin.ext rfl, hj.symm⟩
          · left
            have hjn : j.val < n := by
              have hne : j.val ≠ n := fun hc ↦ hj (Fin.ext hc)
              omega
            refine ⟨(⟨i.val, by omega⟩, ⟨j.val, hjn⟩), hij', ?_⟩
            exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        · rintro (⟨⟨a, b⟩, hab, hmk⟩ | ⟨k, rfl, rfl⟩)
          · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
            exact hab
          · exact Fin.castSucc_lt_last k
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k, _, hk⟩
        have hb : b.castSucc = Fin.last n := (Prod.mk.inj hk).2.symm
        exact (Fin.castSucc_lt_last b).ne hb
      have hcard1 : S₁.card = (strictUpperPairs n).card :=
        Finset.card_image_of_injective _
          ((Fin.castSucc_injective n).prodMap (Fin.castSucc_injective n))
      have hcard2 : S₂.card = n := by
        rw [Finset.card_image_of_injective _ fun a b h ↦
          Fin.castSucc_injective n (Prod.mk.inj h).1, Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2, ih]
      have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
        cases n with
        | zero => simp
        | succ m =>
            simp only [Nat.add_sub_cancel]
            ring
      rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide)]

end ClosedPattern

section PatternSubgroup

variable {n : ℕ} {F : Type*} [Ring F]

/-- The pattern subgroup of `TauCeti.upperUnitriangularGroup (Fin n) F` associated to a closed
pattern `P`: matrices in `U_n(F)` whose strictly upper-triangular entries outside `P` vanish. -/
def patternSubgroup (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    Subgroup (upperUnitriangularGroup (Fin n) F) where
  carrier :=
    {A | ∀ i j, i < j → (i, j) ∉ P → ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0}
  one_mem' i j hij _ := Matrix.one_apply_ne hij.ne
  mul_mem' {A B} hA hB i j hij hnot := by
    change (((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
      ((B : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [isUpperTriangular A hki, zero_mul]
    · rw [apply_diag A, one_mul, hB k j hij hnot]
    · rcases lt_trichotomy k j with hkj | rfl | hjk
      · by_cases hikP : (i, k) ∈ P
        · have hkjP : (k, j) ∉ P := fun hkjP ↦ hnot (hP.trans hikP hkjP)
          rw [hB k j hkj hkjP, mul_zero]
        · rw [hA i k hik hikP, zero_mul]
      · rw [hA i k hij hnot, zero_mul]
      · rw [isUpperTriangular B hjk, mul_zero]
  inv_mem' {A} hA := by
    have hstrong : ∀ d : ℕ, ∀ i j : Fin n, j.val - i.val = d → i < j → (i, j) ∉ P →
        (((A⁻¹ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) i j = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
          intro i j hd hij hnot
          have hmul : (((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
              (((A⁻¹ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) :
                Matrix (Fin n) (Fin n) F)) i j = 0 := by
            have h1 : A * A⁻¹ = 1 := mul_inv_cancel A
            have hmat : (((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
                (((A⁻¹ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) :
                  Matrix (Fin n) (Fin n) F)) = 1 :=
              congrArg (fun g : upperUnitriangularGroup (Fin n) F ↦
                ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) h1
            rw [hmat, Matrix.one_apply_ne hij.ne]
          rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
          · simpa [apply_diag A] using hmul
          · intro k _ hki
            rcases lt_or_gt_of_ne hki with hki | hik
            · rw [isUpperTriangular A hki, zero_mul]
            · rcases lt_trichotomy k j with hkj | rfl | hjk
              · by_cases hikP : (i, k) ∈ P
                · have hkjP : (k, j) ∉ P := fun hkjP ↦ hnot (hP.trans hikP hkjP)
                  have hlt : j.val - k.val < d := by omega
                  rw [ih (j.val - k.val) hlt k j rfl hkj hkjP, mul_zero]
                · rw [hA i k hik hikP, zero_mul]
              · rw [hA i k hij hnot, zero_mul]
              · rw [isUpperTriangular A⁻¹ hjk, mul_zero]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
    exact fun i j hij hnot ↦ hstrong (j.val - i.val) i j rfl hij hnot

/-- Membership characterization for `patternSubgroup`. -/
@[simp, grind =]
theorem mem_patternSubgroup_iff {P : Finset (Fin n × Fin n)} {hP : IsClosedPattern P}
    {A : upperUnitriangularGroup (Fin n) F} :
    A ∈ patternSubgroup P hP ↔
      ∀ i j, i < j → (i, j) ∉ P → ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0 :=
  Iff.rfl

/-- Every elementary transvection `u_{i, j}(a)` at a position `(i, j) ∈ P` belongs to
`patternSubgroup P hP`. -/
theorem upperTransvection_mem_patternSubgroup {P : Finset (Fin n × Fin n)} {hP : IsClosedPattern P}
    {i j : Fin n} (hij : i < j) (hmem : (i, j) ∈ P) (a : F) :
    upperTransvection hij a ∈ patternSubgroup P hP := by
  rw [mem_patternSubgroup_iff]
  intro p q hpq hnot
  simp only [upperTransvection_apply, upperTransvectionMatrix_apply, hpq.ne, ↓reduceIte, zero_add,
    ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact absurd hmem hnot

/-- The pattern subgroup associated to all strict upper-triangular pairs is the entire
upper-unitriangular group `⊤`. -/
theorem patternSubgroup_strictUpperPairs_eq_top (n : ℕ) :
    patternSubgroup (F := F) (strictUpperPairs n) (isClosedPattern_strictUpperPairs n) = ⊤ := by
  ext A
  simp only [mem_patternSubgroup_iff, mem_strictUpperPairs_iff, Subgroup.mem_top, iff_true]
  intro i j hij hnot
  exact absurd hij hnot

/-- Coordinate bijection identifying `patternSubgroup P hP` with the function space `P → F`
recording the matrix entries at positions in `P`. -/
noncomputable def patternSubgroupEquiv (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    patternSubgroup (F := F) P hP ≃ (P → F) where
  toFun A p := ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2
  invFun f := by
    let M : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun i j ↦ if i = j then 1 else if h : (i, j) ∈ P then f ⟨(i, j), h⟩ else 0
    have hM : M.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp [M]⟩
      have hne : i ≠ j := hji.ne'
      have hnot : (i, j) ∉ P := fun hmem ↦ (hP.lt_of_mem hmem).asymm hji
      simp [M, hne, hnot]
    refine ⟨⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩, ?_⟩
    intro i j hij hnot
    simp [M, hij.ne, hnot]
  left_inv A := by
    apply Subtype.ext
    apply UpperUnitriangularGroup.ext
    intro i j hij
    by_cases hmem : (i, j) ∈ P
    · simp [hij.ne, hmem]
    · simp [hij.ne, hmem, A.2 i j hij hmem]
  right_inv f := by
    funext ⟨⟨i, j⟩, hmem⟩
    have hij : i < j := hP.lt_of_mem hmem
    simp [hij.ne, hmem]

@[simp, grind =]
theorem patternSubgroupEquiv_apply (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P)
    (A : patternSubgroup (F := F) P hP) (p : P) :
    patternSubgroupEquiv P hP A p =
      ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 := by
  rfl

/-- Extracting an entry from `(patternSubgroupEquiv P hP).symm f` at `p ∈ P` recovers `f p`. -/
@[simp, grind =]
theorem patternSubgroupEquiv_symm_apply_entry (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P)
    (f : P → F) (p : P) :
    (((patternSubgroupEquiv P hP).symm f).1 : GL (Fin n) F) p.1.1 p.1.2 = f p := by
  have h := congrFun ((patternSubgroupEquiv P hP).apply_symm_apply f) p
  simpa [patternSubgroupEquiv_apply] using h

/-- Over a finite ring `F`, the cardinality of `patternSubgroup P hP` is `|F| ^ P.card`. -/
theorem card_patternSubgroup [Fintype F] (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    Nat.card (patternSubgroup (F := F) P hP) = (Fintype.card F) ^ P.card := by
  rw [Nat.card_congr (patternSubgroupEquiv P hP), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_coe]

/-- Over a finite ring `F`, the upper-unitriangular group `U_n(F)` has order
`|F| ^ (n * (n - 1) / 2)`. -/
theorem card_upperUnitriangularGroup [Fintype F] (n : ℕ) :
    Nat.card (upperUnitriangularGroup (Fin n) F) = (Fintype.card F) ^ (n * (n - 1) / 2) := by
  have htop := patternSubgroup_strictUpperPairs_eq_top (F := F) n
  have heq : Nat.card (patternSubgroup (F := F) (strictUpperPairs n)
      (isClosedPattern_strictUpperPairs n)) = Nat.card (upperUnitriangularGroup (Fin n) F) := by
    rw [htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [← heq, card_patternSubgroup, card_strictUpperPairs]

/-- Left multiplication of an upper-unitriangular matrix `A` by `u_{i₀, j₀}(a)` adds `a * A j₀ q`
to row `i₀` and leaves all other rows unchanged. -/
private lemma upperTransvection_mul_apply {i₀ j₀ : Fin n} (hij₀ : i₀ < j₀) (a : F)
    (A : upperUnitriangularGroup (Fin n) F) (p q : Fin n) :
    (((upperTransvection hij₀ a * A : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) p q =
      ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p q +
        if p = i₀ then a * ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) j₀ q else 0 := by
  change (((upperTransvection hij₀ a : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
      ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) p q = _
  rw [coe_upperTransvection, upperTransvectionMatrix_def, Matrix.add_mul, Matrix.one_mul,
    Matrix.add_apply]
  congr 1
  by_cases hp : p = i₀
  · subst hp
    simp [Matrix.single_mul_apply_same]
  · simp [Matrix.single_mul_apply_of_ne (h := hp), hp]

/-- Every pattern subgroup `patternSubgroup P hP` over an arbitrary ring `F` is generated by the
elementary transvections `u_{i, j}(a)` with `(i, j) ∈ P` and `a : F`. -/
theorem patternSubgroup_eq_closure_upperTransvection (P : Finset (Fin n × Fin n))
    (hP : IsClosedPattern P) :
    patternSubgroup (F := F) P hP =
      Subgroup.closure
        {g | ∃ (i j : Fin n) (hij : i < j), (i, j) ∈ P ∧ ∃ a : F, g = upperTransvection hij a} := by
  set H : Subgroup (upperUnitriangularGroup (Fin n) F) :=
    Subgroup.closure
      {g | ∃ (i j : Fin n) (hij : i < j), (i, j) ∈ P ∧ ∃ a : F, g = upperTransvection hij a}
  refine le_antisymm ?_ ?_
  · have hdiag : ∀ m : ℕ, ∀ A : upperUnitriangularGroup (Fin n) F,
        A ∈ patternSubgroup P hP →
        (∀ i j : Fin n, i < j → j.val - i.val < n - m →
          ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0) →
        A ∈ H := by
      intro m
      induction m with
      | zero =>
          intro A _ hzero
          have hA : A = 1 := by
            apply UpperUnitriangularGroup.ext
            intro i j hij
            rw [hzero i j hij (by omega)]
            exact (Matrix.one_apply_ne hij.ne).symm
          rw [hA]
          exact H.one_mem
      | succ m ihm =>
          by_cases hmn : m < n
          · set d : ℕ := n - (m + 1)
            have hd_succ : n - m = d + 1 := by omega
            have hrow : ∀ s : ℕ, ∀ A : upperUnitriangularGroup (Fin n) F,
                A ∈ patternSubgroup P hP →
                (∀ i j : Fin n, i < j → j.val - i.val < d →
                  ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0) →
                (∀ i j : Fin n, i < j → j.val - i.val = d → i.val < n - s →
                  ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0) →
                A ∈ H := by
              intro s
              induction s with
              | zero =>
                  intro A hA hlt heq
                  refine ihm A hA fun i j hij hgap ↦ ?_
                  rw [hd_succ] at hgap
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hgap) with h1 | h2
                  · exact hlt i j hij h1
                  · exact heq i j hij h2 (by omega)
              | succ s ihs =>
                  intro A hA hlt heq
                  by_cases hsn : s < n
                  · set k : ℕ := n - (s + 1)
                    have hk_succ : n - s = k + 1 := by omega
                    by_cases hd0 : d = 0
                    · refine ihs A hA hlt fun i j hij hgap _ ↦ ?_
                      omega
                    · by_cases hkd : k + d < n
                      · let i₀ : Fin n := ⟨k, by omega⟩
                        let j₀ : Fin n := ⟨k + d, hkd⟩
                        have hi₀j₀ : i₀ < j₀ := by
                          change k < k + d
                          omega
                        by_cases hmemP : (i₀, j₀) ∈ P
                        · let a : F :=
                            -((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i₀ j₀
                          let u : upperUnitriangularGroup (Fin n) F :=
                            upperTransvection hi₀j₀ a
                          have huH : u ∈ H :=
                            Subgroup.subset_closure ⟨i₀, j₀, hi₀j₀, hmemP, a, rfl⟩
                          have huP : u ∈ patternSubgroup P hP :=
                            upperTransvection_mem_patternSubgroup hi₀j₀ hmemP a
                          have huA_entry : ∀ p q : Fin n, p < q → q.val - p.val ≤ d →
                              (((u * A : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) :
                                Matrix (Fin n) (Fin n) F) p q =
                                if p = i₀ ∧ q = j₀ then 0
                                else ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p q := by
                            intro p q hpq hgap
                            rw [upperTransvection_mul_apply]
                            by_cases hp : p = i₀
                            · subst hp
                              rcases lt_trichotomy q j₀ with hqj | rfl | hjq
                              · rw [ite_eq_left rfl, isUpperTriangular A hqj, mul_zero, add_zero,
                                  ite_eq_right (fun h ↦ hqj.ne h.2)]
                              · rw [ite_eq_left rfl, apply_diag A, mul_one,
                                  ite_eq_left (⟨rfl, rfl⟩ : i₀ = i₀ ∧ j₀ = j₀), add_neg_cancel]
                              · exfalso
                                change k + d < q.val at hjq
                                change q.val - k ≤ d at hgap
                                omega
                            · rw [ite_eq_right hp, add_zero, ite_eq_right (fun h ↦ hp h.1)]
                          have huA_H : u * A ∈ H := by
                            refine ihs (u * A) ((patternSubgroup P hP).mul_mem huP hA) ?_ ?_
                            · intro p q hpq hgap
                              rw [huA_entry p q hpq hgap.le]
                              have hne : ¬ (p = i₀ ∧ q = j₀) := by
                                rintro ⟨rfl, rfl⟩
                                change (k + d) - k < d at hgap
                                omega
                              rw [ite_eq_right hne]
                              exact hlt p q hpq hgap
                            · intro p q hpq hgap hpk
                              rw [huA_entry p q hpq hgap.le]
                              by_cases hmatch : p = i₀ ∧ q = j₀
                              · rw [ite_eq_left hmatch]
                              · rw [ite_eq_right hmatch]
                                have hpk' : p.val < k := by
                                  rw [hk_succ] at hpk
                                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hpk) with h1 | h2
                                  · exact h1
                                  · exfalso
                                    apply hmatch
                                    refine ⟨Fin.ext h2, Fin.ext ?_⟩
                                    change q.val = k + d
                                    omega
                                exact heq p q hpq hgap hpk'
                          have hAeq : A = u⁻¹ * (u * A) := by group
                          rw [hAeq]
                          exact H.mul_mem (H.inv_mem huH) huA_H
                        · refine ihs A hA hlt fun p q hpq hgap hpk ↦ ?_
                          rw [hk_succ] at hpk
                          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hpk) with h1 | h2
                          · exact heq p q hpq hgap h1
                          · have hp : p = i₀ := Fin.ext h2
                            have hq : q = j₀ := Fin.ext (by change q.val = k + d; omega)
                            subst hp hq
                            exact hA i₀ j₀ hi₀j₀ hmemP
                      · refine ihs A hA hlt fun p q hpq hgap hpk ↦ ?_
                        rw [hk_succ] at hpk
                        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hpk) with h1 | h2
                        · exact heq p q hpq hgap h1
                        · omega
                  · refine ihs A hA hlt fun p q hpq hgap hpk ↦ ?_
                    exact heq p q hpq hgap (by omega)
            intro A hA hlt
            refine hrow n A hA hlt fun p q _ _ hlt0 ↦ ?_
            omega
          · intro A hA hlt
            refine ihm A hA fun i j hij hgap ↦ ?_
            exact hlt i j hij (by omega)
    intro A hA
    refine hdiag n A hA fun _ _ _ hlt ↦ ?_
    omega
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, j, hij, hmem, a, rfl⟩
    exact upperTransvection_mem_patternSubgroup hij hmem a

end PatternSubgroup

/-! ### 2. Minimal Pairs, Commutator Subgroup, and Abelianization -/

section MinimalPairs

/-- The minimal pairs of a pattern `P`: pairs `(i, k) ∈ P` that cannot be factored as `(i, j) ∈ P`
and `(j, k) ∈ P` for an intermediate index `j`. -/
def minimalPairs {n : ℕ} (P : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  P.filter fun p ↦ ¬ ∃ j : Fin n, (p.1, j) ∈ P ∧ (j, p.2) ∈ P

/-- Unfolding identity for `minimalPairs`. -/
theorem minimalPairs_def {n : ℕ} (P : Finset (Fin n × Fin n)) :
    minimalPairs P = P.filter fun p ↦ ¬ ∃ j : Fin n, (p.1, j) ∈ P ∧ (j, p.2) ∈ P := by
  rfl

@[simp, grind =]
theorem mem_minimalPairs_iff {n : ℕ} {P : Finset (Fin n × Fin n)} {p : Fin n × Fin n} :
    p ∈ minimalPairs P ↔ p ∈ P ∧ ¬ ∃ j : Fin n, (p.1, j) ∈ P ∧ (j, p.2) ∈ P := by
  simp [minimalPairs]

/-- The non-minimal pairs of a pattern `P`: pairs `(i, k) ∈ P` admitting an intermediate index `j`
with `(i, j) ∈ P` and `(j, k) ∈ P`. -/
def nonMinimalPairs {n : ℕ} (P : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  P.filter fun p ↦ ∃ j : Fin n, (p.1, j) ∈ P ∧ (j, p.2) ∈ P

/-- Unfolding identity for `nonMinimalPairs`. -/
theorem nonMinimalPairs_def {n : ℕ} (P : Finset (Fin n × Fin n)) :
    nonMinimalPairs P = P.filter fun p ↦ ∃ j : Fin n, (p.1, j) ∈ P ∧ (j, p.2) ∈ P := by
  rfl

@[simp, grind =]
theorem mem_nonMinimalPairs_iff {n : ℕ} {P : Finset (Fin n × Fin n)} {p : Fin n × Fin n} :
    p ∈ nonMinimalPairs P ↔ p ∈ P ∧ ∃ j : Fin n, (p.1, j) ∈ P ∧ (j, p.2) ∈ P := by
  simp [nonMinimalPairs]

/-- The non-minimal pairs of a closed pattern form a closed pattern. -/
theorem isClosedPattern_nonMinimalPairs {n : ℕ} {P : Finset (Fin n × Fin n)}
    (hP : IsClosedPattern P) : IsClosedPattern (nonMinimalPairs P) := by
  refine ⟨fun p hp ↦ hP.1 p (mem_nonMinimalPairs_iff.mp hp).1, fun i j k hij hjk ↦ ?_⟩
  have hijP : (i, j) ∈ P := (mem_nonMinimalPairs_iff.mp hij).1
  have hjkP : (j, k) ∈ P := (mem_nonMinimalPairs_iff.mp hjk).1
  exact mem_nonMinimalPairs_iff.mpr ⟨hP.trans hijP hjkP, j, hijP, hjkP⟩

end MinimalPairs

section CommutatorAndAbelianization

variable {n : ℕ} {F : Type*} [Ring F]

/-- The minimal-coordinate homomorphism from `patternSubgroup P hP` to the additive group
`Multiplicative (minimalPairs P → F)` extracting the entries at minimal pairs of `P`. -/
def minimalCoordHom (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    patternSubgroup (F := F) P hP →* Multiplicative (minimalPairs P → F) where
  toFun A := Multiplicative.ofAdd fun p ↦
    ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    funext ⟨⟨i, k⟩, hmem⟩
    have hik : i < k := hP.lt_of_mem (mem_minimalPairs_iff.mp hmem).1
    exact Matrix.one_apply_ne hik.ne
  map_mul' A B := by
    rw [← ofAdd_add]
    congr 1
    funext ⟨⟨i, k⟩, hmem⟩
    have hmin := mem_minimalPairs_iff.mp hmem
    have hik : i < k := hP.lt_of_mem hmin.1
    change (((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
      ((B.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) i k =
      ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i k +
      ((B.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i k
    rw [Matrix.mul_apply]
    have hsum : ∑ j : Fin n,
        ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j *
        ((B.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) j k =
        ∑ j ∈ ({i, k} : Finset (Fin n)),
          ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j *
          ((B.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) j k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hji : j ≠ i := fun h ↦ hj (by simp [h])
      have hjk : j ≠ k := fun h ↦ hj (by simp [h])
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [isUpperTriangular A.1 hlt, zero_mul]
      · rcases lt_or_gt_of_ne hjk with hlt' | hgt'
        · by_cases hijP : (i, j) ∈ P
          · have hjkP : (j, k) ∉ P := fun hjkP ↦ hmin.2 ⟨j, hijP, hjkP⟩
            rw [B.2 j k hlt' hjkP, mul_zero]
          · rw [A.2 i j hgt hijP, zero_mul]
        · rw [isUpperTriangular B.1 hgt', mul_zero]
    rw [hsum, Finset.sum_pair hik.ne, apply_diag A.1, apply_diag B.1, one_mul, mul_one, add_comm]

/-- Unfolding identity for `minimalCoordHom`. -/
theorem minimalCoordHom_def (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P)
    (A : patternSubgroup (F := F) P hP) :
    minimalCoordHom P hP A = Multiplicative.ofAdd fun p ↦
      ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 := by
  rfl

@[simp, grind =]
theorem minimalCoordHom_apply (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P)
    (A : patternSubgroup (F := F) P hP) (p : minimalPairs P) :
    Multiplicative.toAdd (minimalCoordHom P hP A) p =
      ((A.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2 := by
  rfl

/-- `minimalCoordHom P hP` is surjective onto `Multiplicative (minimalPairs P → F)`. -/
theorem minimalCoordHom_surjective (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    Function.Surjective (minimalCoordHom (F := F) P hP) := by
  intro y
  let f : P → F := fun p ↦
    if h : p.1 ∈ minimalPairs P then Multiplicative.toAdd y ⟨p.1, h⟩ else 0
  refine ⟨(patternSubgroupEquiv P hP).symm f, ?_⟩
  apply Multiplicative.toAdd.injective
  funext ⟨p, hp⟩
  have hpP : p ∈ P := (mem_minimalPairs_iff.mp hp).1
  rw [minimalCoordHom_apply, patternSubgroupEquiv_symm_apply_entry P hP f ⟨p, hpP⟩]
  simp only [f, dite_eq_left hp]

/-- The image of `(minimalCoordHom P hP).ker` in `upperUnitriangularGroup (Fin n) F` is
`patternSubgroup (nonMinimalPairs P) (isClosedPattern_nonMinimalPairs hP)`. -/
theorem ker_minimalCoordHom_map_subtype (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    (minimalCoordHom (F := F) P hP).ker.map (patternSubgroup P hP).subtype =
      patternSubgroup (nonMinimalPairs P) (isClosedPattern_nonMinimalPairs hP) := by
  ext A
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype, mem_patternSubgroup_iff,
    mem_nonMinimalPairs_iff]
  constructor
  · rintro ⟨⟨B, hBP⟩, hker, rfl⟩ i j hij hnot
    by_cases hijP : (i, j) ∈ P
    · have hmin : (i, j) ∈ minimalPairs P :=
        mem_minimalPairs_iff.mpr ⟨hijP, fun hex ↦ hnot ⟨hijP, hex⟩⟩
      have h0 : Multiplicative.toAdd (minimalCoordHom P hP ⟨B, hBP⟩) ⟨(i, j), hmin⟩ = 0 := by
        rw [hker]
        rfl
      simpa [minimalCoordHom_apply] using h0
    · exact hBP i j hij hijP
  · intro hA
    have hAP : A ∈ patternSubgroup P hP := fun i j hij hnot ↦
      hA i j hij fun h ↦ hnot h.1
    refine ⟨⟨A, hAP⟩, ?_, rfl⟩
    apply Multiplicative.toAdd.injective
    funext ⟨⟨i, j⟩, hmin⟩
    have hmin' := mem_minimalPairs_iff.mp hmin
    have hij : i < j := hP.lt_of_mem hmin'.1
    have hnot : ¬ ((i, j) ∈ P ∧ ∃ k : Fin n, (i, k) ∈ P ∧ (k, j) ∈ P) :=
      fun h ↦ hmin'.2 h.2
    simpa [minimalCoordHom_apply] using hA i j hij hnot

/-- **Isaacs's commutator subgroup theorem for pattern groups**: over any ring `F`, the derived
subgroup of `patternSubgroup P hP` (viewed in `upperUnitriangularGroup (Fin n) F`) is the pattern
subgroup associated to `nonMinimalPairs P`. -/
theorem commutator_patternSubgroup_eq (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    (commutator (patternSubgroup (F := F) P hP)).map (patternSubgroup P hP).subtype =
      patternSubgroup (nonMinimalPairs P) (isClosedPattern_nonMinimalPairs hP) := by
  refine le_antisymm ?_ ?_
  · rw [← ker_minimalCoordHom_map_subtype P hP]
    refine Subgroup.map_mono ?_
    exact Group.Abelianization.commutator_le_ker (minimalCoordHom (F := F) P hP)
  · rw [patternSubgroup_eq_closure_upperTransvection (nonMinimalPairs P)
      (isClosedPattern_nonMinimalPairs hP), Subgroup.closure_le]
    rintro _ ⟨i, k, hik, hnonmin, a, rfl⟩
    rcases (mem_nonMinimalPairs_iff.mp hnonmin).2 with ⟨j, hijP, hjkP⟩
    have hij : i < j := hP.lt_of_mem hijP
    have hjk : j < k := hP.lt_of_mem hjkP
    let x : patternSubgroup (F := F) P hP :=
      ⟨upperTransvection hij a, upperTransvection_mem_patternSubgroup hij hijP a⟩
    let y : patternSubgroup (F := F) P hP :=
      ⟨upperTransvection hjk 1, upperTransvection_mem_patternSubgroup hjk hjkP 1⟩
    refine ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y),
      ?_⟩
    change ⁅x.1, y.1⁆ = upperTransvection hik a
    rw [commutator_upperTransvection_eq hij hjk a 1, mul_one]

/-- The commutator subgroup of `patternSubgroup P hP` coincides with the kernel of
`minimalCoordHom P hP`. -/
theorem commutator_patternSubgroup_eq_ker (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P) :
    commutator (patternSubgroup (F := F) P hP) = (minimalCoordHom (F := F) P hP).ker := by
  apply Subgroup.map_injective (patternSubgroup P hP).subtype_injective
  rw [commutator_patternSubgroup_eq, ker_minimalCoordHom_map_subtype]

/-- The abelianization of `patternSubgroup P hP` is canonically isomorphic to the additive group
`Multiplicative (minimalPairs P → F)` of minimal-pair coordinates. -/
noncomputable def abelianizationPatternSubgroupEquiv (P : Finset (Fin n × Fin n))
    (hP : IsClosedPattern P) :
    Group.Abelianization (patternSubgroup (F := F) P hP) ≃*
      Multiplicative (minimalPairs P → F) := by
  refine MulEquiv.ofBijective (Group.Abelianization.lift (minimalCoordHom (F := F) P hP)) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    refine QuotientGroup.induction_on x (fun g hg ↦ ?_) hx
    have hg' : g ∈ (minimalCoordHom (F := F) P hP).ker := by
      change minimalCoordHom (F := F) P hP g = 1
      exact hg
    rw [← commutator_patternSubgroup_eq_ker P hP] at hg'
    exact (QuotientGroup.eq_one_iff g).mpr hg'
  · intro y
    obtain ⟨g, rfl⟩ := minimalCoordHom_surjective (F := F) P hP y
    exact ⟨Group.Abelianization.of g, Group.Abelianization.lift_apply_of _ g⟩

/-- Evaluating `abelianizationPatternSubgroupEquiv P hP` on the abelianization class of `A`
recovers `minimalCoordHom P hP A`. -/
@[simp, grind =]
theorem abelianizationPatternSubgroupEquiv_of (P : Finset (Fin n × Fin n)) (hP : IsClosedPattern P)
    (A : patternSubgroup (F := F) P hP) :
    abelianizationPatternSubgroupEquiv P hP (Group.Abelianization.of A) = minimalCoordHom P hP A :=
      by
  rfl

/-- Over a finite ring `F`, the abelianization of `patternSubgroup P hP` has cardinality
`|F| ^ (minimalPairs P).card`. -/
theorem card_abelianization_patternSubgroup [Fintype F] (P : Finset (Fin n × Fin n))
    (hP : IsClosedPattern P) :
    Nat.card (Group.Abelianization (patternSubgroup (F := F) P hP)) =
      (Fintype.card F) ^ (minimalPairs P).card := by
  rw [Nat.card_congr (abelianizationPatternSubgroupEquiv P hP).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_coe]

/-- Over a finite ring `F`, the commutator subgroup of `patternSubgroup P hP` has index
`|F| ^ (minimalPairs P).card`. -/
theorem index_commutator_patternSubgroup [Fintype F] (P : Finset (Fin n × Fin n))
    (hP : IsClosedPattern P) :
    (commutator (patternSubgroup (F := F) P hP)).index =
      (Fintype.card F) ^ (minimalPairs P).card :=
  card_abelianization_patternSubgroup P hP

/-- Isomorphic groups have the same commutator subgroup index. -/
private lemma index_commutator_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (commutator G).index = (commutator H).index :=
  Nat.card_congr e.abelianizationCongr.toEquiv

/-- The full strict upper-triangular pattern on `Fin n` has `n - 1` minimal pairs, namely the
superdiagonal pairs `(k, k + 1)`. -/
theorem card_minimalPairs_strictUpperPairs (n : ℕ) :
    (minimalPairs (strictUpperPairs n)).card = n - 1 := by
  let f : Fin (n - 1) → Fin n × Fin n := fun k ↦ (⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.val) hab)
  have heq : minimalPairs (strictUpperPairs n) = Finset.univ.image f := by
    ext ⟨i, j⟩
    simp only [mem_minimalPairs_iff, mem_strictUpperPairs_iff, Finset.mem_image, Finset.mem_univ,
      true_and, f, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨hij, hmin⟩
      have hij' : i.val < j.val := hij
      have hstep : i.val + 1 = j.val := by
        by_contra hne
        have hlt : i.val + 1 < j.val := by omega
        exact hmin ⟨⟨i.val + 1, by omega⟩, by change i.val < i.val + 1; omega, hlt⟩
      exact ⟨⟨i.val, by omega⟩, rfl, hstep⟩
    · rintro ⟨k, hk, hj⟩
      refine ⟨by change i.val < j.val; omega, ?_⟩
      rintro ⟨m, hm1, hm2⟩
      change i.val < m.val at hm1
      change m.val < j.val at hm2
      omega
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Over a finite ring `F`, the commutator subgroup of `U_n(F)` has index `|F| ^ (n - 1)`. -/
theorem index_commutator_upperUnitriangularGroup [Fintype F] (n : ℕ) :
    (commutator (upperUnitriangularGroup (Fin n) F)).index = (Fintype.card F) ^ (n - 1) := by
  let e : patternSubgroup (F := F) (strictUpperPairs n) (isClosedPattern_strictUpperPairs n) ≃*
      upperUnitriangularGroup (Fin n) F :=
    (MulEquiv.subgroupCongr (patternSubgroup_strictUpperPairs_eq_top (F := F) n)).trans
      Subgroup.topEquiv
  rw [← index_commutator_congr e, index_commutator_patternSubgroup,
    card_minimalPairs_strictUpperPairs]

end CommutatorAndAbelianization

/-! ### 3. The Subgroups `P_{n, i}` (`trivialColSubgroup`) and `Q_{n, i_1, i_2}` (`qSubgroup`) -/

section TrivialColSubgroup

/-- The closed pattern for `P_{n, i}`: all strict upper-triangular pairs outside column `i`. -/
def trivialColPattern (n : ℕ) (i : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2 ≠ i

/-- Unfolding identity for `trivialColPattern`. -/
theorem trivialColPattern_def (n : ℕ) (i : Fin n) :
    trivialColPattern n i = Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2 ≠ i := by
  rfl

@[simp, grind =]
theorem mem_trivialColPattern_iff {n : ℕ} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ trivialColPattern n i ↔ p.1 < p.2 ∧ p.2 ≠ i := by
  simp [trivialColPattern]

/-- `trivialColPattern n i` is a closed pattern for every `i : Fin n`. -/
theorem isClosedPattern_trivialColPattern (n : ℕ) (i : Fin n) :
    IsClosedPattern (trivialColPattern n i) :=
  ⟨fun _ hp ↦ (mem_trivialColPattern_iff.mp hp).1,
    fun _ _ _ hij hjk ↦ mem_trivialColPattern_iff.mpr
      ⟨(mem_trivialColPattern_iff.mp hij).1.trans (mem_trivialColPattern_iff.mp hjk).1,
        (mem_trivialColPattern_iff.mp hjk).2⟩⟩

/-- The subgroup `P_{n, i}` of `U_n(F)` consisting of upper-unitriangular matrices whose `i`-th
column is trivial (`a_{y, i} = 0` for all `y < i`). -/
def trivialColSubgroup (n : ℕ) (i : Fin n) (F : Type*) [Ring F] :
    Subgroup (upperUnitriangularGroup (Fin n) F) :=
  (patternSubgroup (trivialColPattern n i) (isClosedPattern_trivialColPattern n i)).copy
    {A | ∀ y : Fin n, y < i → ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) y i = 0} <| by
      ext A
      simp only [SetLike.mem_coe, mem_patternSubgroup_iff, mem_trivialColPattern_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro h a b hab hnot
        have hb : b = i := by
          by_contra hne
          exact hnot ⟨hab, hne⟩
        subst hb
        exact h a hab
      · intro h y hy
        exact h y i hy fun hc ↦ hc.2 rfl

/-- Membership characterization for `trivialColSubgroup`: `A ∈ P_{n, i}` iff `A y i = 0` for all
`y < i`. -/
@[simp, grind =]
theorem mem_trivialColSubgroup_iff {n : ℕ} {i : Fin n} {F : Type*} [Ring F]
    {A : upperUnitriangularGroup (Fin n) F} :
    A ∈ trivialColSubgroup n i F ↔
      ∀ y : Fin n, y < i → ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) y i = 0 :=
  Iff.rfl

/-- `trivialColSubgroup n i F` equals `patternSubgroup (trivialColPattern n i) _`. -/
theorem trivialColSubgroup_eq_patternSubgroup (n : ℕ) (i : Fin n) (F : Type*) [Ring F] :
    trivialColSubgroup n i F =
      patternSubgroup (trivialColPattern n i) (isClosedPattern_trivialColPattern n i) :=
  Subgroup.copy_eq _ _ _

/-- For `n > 0`, `P_{n, 0}` is the full upper-unitriangular group `⊤`. -/
theorem trivialColSubgroup_zero_eq_top {n : ℕ} (hn : 0 < n) (F : Type*) [Ring F] :
    trivialColSubgroup n ⟨0, hn⟩ F = ⊤ := by
  ext A
  simp only [mem_trivialColSubgroup_iff, Subgroup.mem_top, iff_true]
  intro y hy
  exact absurd hy (Nat.not_lt_zero y.val)

private lemma mem_minimalPairs_trivialColPattern_iff {n : ℕ} {i a b : Fin n} :
    (a, b) ∈ minimalPairs (trivialColPattern n i) ↔
      b ≠ i ∧ (a.val + 1 = b.val ∨ (a.val + 1 = i.val ∧ b.val = i.val + 1)) := by
  simp only [mem_minimalPairs_iff, mem_trivialColPattern_iff]
  constructor
  · rintro ⟨⟨hlt, hne⟩, hmin⟩
    have hlt' : a.val < b.val := hlt
    refine ⟨hne, ?_⟩
    by_cases h1 : a.val + 1 = b.val
    · exact Or.inl h1
    · right
      let j₁ : Fin n := ⟨a.val + 1, by omega⟩
      have hj₁ : j₁ = i := by
        by_contra hne₁
        exact hmin ⟨j₁, ⟨by change a.val < a.val + 1; omega, hne₁⟩,
          ⟨by change a.val + 1 < b.val; omega, hne⟩⟩
      have hi1 : a.val + 1 = i.val := congrArg Fin.val hj₁
      refine ⟨hi1, ?_⟩
      by_contra h2
      let j₂ : Fin n := ⟨a.val + 2, by omega⟩
      exact hmin ⟨j₂, ⟨by change a.val < a.val + 2; omega,
        fun hc ↦ by have hval : a.val + 2 = i.val := congrArg Fin.val hc; omega⟩,
        ⟨by change a.val + 2 < b.val; omega, hne⟩⟩
  · rintro ⟨hne, hstep | ⟨hi1, hi2⟩⟩
    · refine ⟨⟨by change a.val < b.val; omega, hne⟩, ?_⟩
      rintro ⟨j, ⟨h1, _⟩, ⟨h2, _⟩⟩
      change a.val < j.val at h1
      change j.val < b.val at h2
      omega
    · refine ⟨⟨by change a.val < b.val; omega, hne⟩, ?_⟩
      rintro ⟨j, ⟨h1, hjne⟩, ⟨h2, _⟩⟩
      change a.val < j.val at h1
      change j.val < b.val at h2
      exact hjne (Fin.ext (by omega))

/-- For `i.val + 1 < n` (1-indexed `1 ≤ i ≤ n - 1`), `trivialColPattern n i` has `n - 1` minimal
pairs. -/
theorem card_minimalPairs_trivialColPattern {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (minimalPairs (trivialColPattern n i)).card = n - 1 := by
  let T : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val + 1 < n
  have hbij : (minimalPairs (trivialColPattern n i)).card = T.card := by
    refine Finset.card_nbij Prod.fst ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      have hlt : a.val < b.val := (mem_trivialColPattern_iff.mp (mem_minimalPairs_iff.mp hp).1).1
      rw [Finset.mem_coe]
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
      dsimp only at hpq
      subst hpq
      rcases mem_minimalPairs_trivialColPattern_iff.mp hp with ⟨hpne, hp1 | ⟨hp2a, hp2b⟩⟩ <;>
        rcases mem_minimalPairs_trivialColPattern_iff.mp hq with ⟨hqne, hq1 | ⟨hq2a, hq2b⟩⟩
      · exact congrArg (Prod.mk a) (Fin.ext (by omega))
      · exfalso
        exact hpne (Fin.ext (by omega))
      · exfalso
        exact hqne (Fin.ext (by omega))
      · exact congrArg (Prod.mk a) (Fin.ext (by omega))
    · intro a ha
      rw [Finset.mem_coe] at ha
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_cases hai : a.val + 1 = i.val
      · refine ⟨(a, ⟨i.val + 1, hi⟩), ?_, rfl⟩
        rw [Finset.mem_coe, mem_minimalPairs_trivialColPattern_iff]
        exact ⟨fun h ↦ by have hval : i.val + 1 = i.val := congrArg Fin.val h; omega,
          Or.inr ⟨hai, rfl⟩⟩
      · refine ⟨(a, ⟨a.val + 1, ha⟩), ?_, rfl⟩
        rw [Finset.mem_coe, mem_minimalPairs_trivialColPattern_iff]
        exact ⟨fun h ↦ hai (congrArg Fin.val h), Or.inl rfl⟩
  have hT : T = Finset.univ.erase ⟨n - 1, by omega⟩ := by
    ext a
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
    omega
  rw [hbij, hT, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- In the boundary case `i.val + 1 = n` with `2 ≤ n` (1-indexed `i = n`), `trivialColPattern n i`
has `n - 2` minimal pairs. -/
theorem card_minimalPairs_trivialColPattern_last {n : ℕ} {i : Fin n} (hn : 2 ≤ n)
    (hi : i.val + 1 = n) :
    (minimalPairs (trivialColPattern n i)).card = n - 2 := by
  let T : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val + 2 < n
  have hbij : (minimalPairs (trivialColPattern n i)).card = T.card := by
    refine Finset.card_nbij Prod.fst ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rcases mem_minimalPairs_trivialColPattern_iff.mp hp with ⟨hpne, hp1 | ⟨_, hp2b⟩⟩
      · rw [Finset.mem_coe]
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : b.val ≠ i.val := fun h ↦ hpne (Fin.ext h)
        omega
      · omega
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
      dsimp only at hpq
      subst hpq
      rcases mem_minimalPairs_trivialColPattern_iff.mp hp with ⟨_, hp1 | ⟨_, hp2b⟩⟩ <;>
        rcases mem_minimalPairs_trivialColPattern_iff.mp hq with ⟨_, hq1 | ⟨_, hq2b⟩⟩
      · exact congrArg (Prod.mk a) (Fin.ext (by omega))
      · omega
      · omega
      · omega
    · intro a ha
      rw [Finset.mem_coe] at ha
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨(a, ⟨a.val + 1, by omega⟩), ?_, rfl⟩
      rw [Finset.mem_coe, mem_minimalPairs_trivialColPattern_iff]
      exact ⟨fun h ↦ by have hval : a.val + 1 = i.val := congrArg Fin.val h; omega, Or.inl rfl⟩
  let f : Fin (n - 2) → Fin n := fun k ↦ ⟨k.val, by omega⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg Fin.val h : _)
  have hT : T = Finset.univ.image f := by
    ext a
    simp only [T, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    exact ⟨fun ha ↦ ⟨⟨a.val, by omega⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  rw [hbij, hT, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- For `i.val + 1 < n` and any finite ring `F`, the commutator subgroup of `P_{n, i}` has index
`|F| ^ (n - 1)`. -/
theorem index_commutator_trivialColSubgroup {n : ℕ} {i : Fin n} (hi : i.val + 1 < n)
    {F : Type*} [Ring F] [Fintype F] :
    (commutator (trivialColSubgroup n i F)).index = (Fintype.card F) ^ (n - 1) := by
  rw [index_commutator_congr (MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup n i F)),
    index_commutator_patternSubgroup, card_minimalPairs_trivialColPattern hi]

/-- In the boundary case `i.val + 1 = n` with `2 ≤ n` and any finite ring `F`, the commutator
subgroup of `P_{n, i}` has index `|F| ^ (n - 2)`. -/
theorem index_commutator_trivialColSubgroup_last {n : ℕ} {i : Fin n} (hn : 2 ≤ n)
    (hi : i.val + 1 = n) {F : Type*} [Ring F] [Fintype F] :
    (commutator (trivialColSubgroup n i F)).index = (Fintype.card F) ^ (n - 2) := by
  rw [index_commutator_congr (MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup n i F)),
    index_commutator_patternSubgroup, card_minimalPairs_trivialColPattern_last hn hi]

/-- Over any ring `F`, the subgroup `P_{3, 1}` (1-indexed `P_{3, 2}`) is abelian. -/
theorem isMulCommutative_trivialColSubgroup_three_one (F : Type*) [Ring F] :
    IsMulCommutative (trivialColSubgroup 3 ⟨1, by decide⟩ F) := by
  let P := trivialColPattern 3 ⟨1, by decide⟩
  let hP := isClosedPattern_trivialColPattern 3 ⟨1, by decide⟩
  have hcomm_pat : commutator (patternSubgroup (F := F) P hP) = ⊥ := by
    apply Subgroup.map_injective (patternSubgroup (F := F) P hP).subtype_injective
    rw [Subgroup.map_bot, commutator_patternSubgroup_eq]
    have hempty : nonMinimalPairs P = ∅ := by decide
    ext A
    simp only [mem_patternSubgroup_iff, hempty, Finset.notMem_empty, not_false_eq_true,
      forall_const, Subgroup.mem_bot]
    constructor
    · intro hA
      apply UpperUnitriangularGroup.ext
      intro i j hij
      rw [hA i j hij]
      exact (Matrix.one_apply_ne hij.ne).symm
    · rintro rfl i j hij
      exact Matrix.one_apply_ne hij.ne
  have _ : IsMulCommutative (patternSubgroup (F := F) P hP) :=
    (commutator_eq_bot_iff _).mp hcomm_pat
  let e : trivialColSubgroup 3 ⟨1, by decide⟩ F ≃* patternSubgroup (F := F) P hP :=
    MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup 3 ⟨1, by decide⟩ F)
  exact ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

/-- Over a finite ring `F`, the subgroup `P_{3, 1}` (1-indexed `P_{3, 2}`) has cardinality
`|F| ^ 2`. -/
theorem card_trivialColSubgroup_three_one (F : Type*) [Ring F] [Fintype F] :
    Nat.card (trivialColSubgroup 3 ⟨1, by decide⟩ F) = (Fintype.card F) ^ 2 := by
  have heq := trivialColSubgroup_eq_patternSubgroup 3 ⟨1, by decide⟩ F
  have hcard : Nat.card (trivialColSubgroup 3 ⟨1, by decide⟩ F) =
      Nat.card (patternSubgroup (F := F) (trivialColPattern 3 ⟨1, by decide⟩)
        (isClosedPattern_trivialColPattern 3 ⟨1, by decide⟩)) :=
    Nat.card_congr (MulEquiv.subgroupCongr heq).toEquiv
  have hpat : (trivialColPattern 3 ⟨1, by decide⟩).card = 2 := by decide
  rw [hcard, card_patternSubgroup, hpat]

end TrivialColSubgroup

section QSubgroup

/-- The closed pattern for `Q_{n, i₁, i₂}`: all strict upper-triangular pairs outside column `i₁`
whose entries in column `i₂` lie solely in row `i₁`. -/
def qPattern (n : ℕ) (i₁ i₂ : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁)

/-- Unfolding identity for `qPattern`. -/
theorem qPattern_def (n : ℕ) (i₁ i₂ : Fin n) :
    qPattern n i₁ i₂ =
      Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁) := by
  rfl

@[simp, grind =]
theorem mem_qPattern_iff {n : ℕ} {i₁ i₂ : Fin n} {p : Fin n × Fin n} :
    p ∈ qPattern n i₁ i₂ ↔ p.1 < p.2 ∧ p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁) := by
  simp [qPattern]

/-- `qPattern n i₁ i₂` is a closed pattern for all `i₁, i₂ : Fin n`. -/
theorem isClosedPattern_qPattern (n : ℕ) (i₁ i₂ : Fin n) :
    IsClosedPattern (qPattern n i₁ i₂) := by
  refine ⟨fun _ hp ↦ (mem_qPattern_iff.mp hp).1, fun a b c hab hbc ↦ ?_⟩
  rcases mem_qPattern_iff.mp hab with ⟨hab_lt, hb_ne, _⟩
  rcases mem_qPattern_iff.mp hbc with ⟨hbc_lt, hc_ne, hc_eq⟩
  refine mem_qPattern_iff.mpr ⟨hab_lt.trans hbc_lt, hc_ne, fun hc ↦ ?_⟩
  exact absurd (hc_eq hc) hb_ne

/-- The subgroup `Q_{n, i₁, i₂}` of `U_n(F)` for `i₁ < i₂`, consisting of matrices `A ∈ U_n(F)`
with `a_{y, i₁} = 0` for all `y < i₁` and `a_{x, i₂} = 0` for all `x < i₂` with `x ≠ i₁`. -/
def qSubgroup (n : ℕ) (i₁ i₂ : Fin n) (_h : i₁ < i₂) (F : Type*) [Ring F] :
    Subgroup (upperUnitriangularGroup (Fin n) F) :=
  (patternSubgroup (qPattern n i₁ i₂) (isClosedPattern_qPattern n i₁ i₂)).copy
    {A | (∀ y : Fin n, y < i₁ → ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) y i₁ = 0) ∧
         (∀ x : Fin n, x < i₂ → x ≠ i₁ →
           ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) x i₂ = 0)} <| by
      ext A
      simp only [SetLike.mem_coe, mem_patternSubgroup_iff, mem_qPattern_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ a b hab hnot
        by_cases hb1 : b = i₁
        · subst hb1
          exact h1 a hab
        · have hb2 : b = i₂ ∧ a ≠ i₁ := by
            by_contra hne
            apply hnot
            refine ⟨hab, hb1, fun hb2 ↦ ?_⟩
            by_contra ha1
            exact hne ⟨hb2, ha1⟩
          rcases hb2 with ⟨rfl, ha1⟩
          exact h2 a hab ha1
      · intro hA
        exact ⟨fun y hy ↦ hA y i₁ hy fun hc ↦ hc.2.1 rfl,
          fun x hx hne ↦ hA x i₂ hx fun hc ↦ hne (hc.2.2 rfl)⟩

/-- Membership characterization for `qSubgroup`. -/
@[simp, grind =]
theorem mem_qSubgroup_iff {n : ℕ} {i₁ i₂ : Fin n} {h : i₁ < i₂} {F : Type*} [Ring F]
    {A : upperUnitriangularGroup (Fin n) F} :
    A ∈ qSubgroup n i₁ i₂ h F ↔
      (∀ y : Fin n, y < i₁ → ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) y i₁ = 0) ∧
      (∀ x : Fin n, x < i₂ → x ≠ i₁ →
        ((A : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) x i₂ = 0) :=
  Iff.rfl

/-- `qSubgroup n i₁ i₂ h F` equals `patternSubgroup (qPattern n i₁ i₂) _`. -/
theorem qSubgroup_eq_patternSubgroup (n : ℕ) (i₁ i₂ : Fin n) (h : i₁ < i₂) (F : Type*) [Ring F] :
    qSubgroup n i₁ i₂ h F =
      patternSubgroup (qPattern n i₁ i₂) (isClosedPattern_qPattern n i₁ i₂) :=
  Subgroup.copy_eq _ _ _

/-- For `1 < n`, `Q_{n, 0, 1}` (1-indexed `Q_{n, 1, 2}`) is the full upper-unitriangular group
`⊤`. -/
theorem qSubgroup_zero_one_eq_top {n : ℕ} (hn : 1 < n) (F : Type*) [Ring F] :
    qSubgroup n ⟨0, by omega⟩ ⟨1, hn⟩ (by change (0 : ℕ) < 1; decide) F = ⊤ := by
  ext A
  simp only [mem_qSubgroup_iff, Subgroup.mem_top, iff_true]
  refine ⟨fun y hy ↦ absurd hy (Nat.not_lt_zero y.val), fun x hx hne ↦ ?_⟩
  exfalso
  apply hne
  apply Fin.ext
  change x.val < 1 at hx
  change x.val = 0
  omega

private lemma mem_minimalPairs_qPattern_iff {n : ℕ} {i₁ i₂ a b : Fin n} (h : i₁ < i₂) :
    (a, b) ∈ minimalPairs (qPattern n i₁ i₂) ↔
      (a, b) = (i₁, i₂) ∨
      (b ≠ i₁ ∧ b ≠ i₂ ∧
        (a.val + 1 = b.val ∨
         (a.val + 1 = i₁.val ∧ b.val = i₁.val + 1) ∨
         (a ≠ i₁ ∧ a.val + 1 = i₂.val ∧ b.val = i₂.val + 1) ∨
         (a.val + 1 = i₁.val ∧ i₁.val + 1 = i₂.val ∧ b.val = i₂.val + 1))) := by
  have h12 : i₁.val < i₂.val := h
  simp only [mem_minimalPairs_iff, mem_qPattern_iff]
  constructor
  · rintro ⟨⟨hlt, hne1, heq2⟩, hmin⟩
    have hlt' : a.val < b.val := hlt
    by_cases hp2 : b = i₂
    · left
      exact Prod.ext (heq2 hp2) hp2
    · right
      refine ⟨hne1, hp2, ?_⟩
      by_cases hstep : a.val + 1 = b.val
      · exact Or.inl hstep
      · right
        let j₁ : Fin n := ⟨a.val + 1, by omega⟩
        have hj₁_bad : j₁ = i₁ ∨ (j₁ = i₂ ∧ a ≠ i₁) := by
          by_contra hok
          push Not at hok
          exact hmin ⟨j₁, ⟨by change a.val < a.val + 1; omega, hok.1, fun hj ↦ hok.2 hj⟩,
            ⟨by change a.val + 1 < b.val; omega, hne1, fun hc ↦ absurd hc hp2⟩⟩
        rcases hj₁_bad with hj₁ | ⟨hj₁, hp1⟩
        · have hi1 : a.val + 1 = i₁.val := congrArg Fin.val hj₁
          by_cases h2 : b.val = i₁.val + 1
          · exact Or.inl ⟨hi1, h2⟩
          · right; right
            let j₂ : Fin n := ⟨i₁.val + 1, by omega⟩
            have hj₂ : j₂ = i₂ := by
              by_contra hne2
              exact hmin ⟨j₂, ⟨by change a.val < i₁.val + 1; omega,
                fun hc ↦ by have hval : i₁.val + 1 = i₁.val := congrArg Fin.val hc; omega,
                fun hc ↦ absurd hc hne2⟩,
                ⟨by change i₁.val + 1 < b.val; omega, hne1, fun hc ↦ absurd hc hp2⟩⟩
            have hi12 : i₁.val + 1 = i₂.val := congrArg Fin.val hj₂
            refine ⟨hi1, hi12, ?_⟩
            by_contra h3
            let j₃ : Fin n := ⟨i₂.val + 1, by omega⟩
            exact hmin ⟨j₃, ⟨by change a.val < i₂.val + 1; omega,
              fun hc ↦ by have hval : i₂.val + 1 = i₁.val := congrArg Fin.val hc; omega,
              fun hc ↦ by have hval : i₂.val + 1 = i₂.val := congrArg Fin.val hc; omega⟩,
              ⟨by change i₂.val + 1 < b.val; omega, hne1, fun hc ↦ absurd hc hp2⟩⟩
        · right; left
          have hi2 : a.val + 1 = i₂.val := congrArg Fin.val hj₁
          refine ⟨hp1, hi2, ?_⟩
          by_contra h3
          let j₂ : Fin n := ⟨i₂.val + 1, by omega⟩
          exact hmin ⟨j₂, ⟨by change a.val < i₂.val + 1; omega,
            fun hc ↦ by have hval : i₂.val + 1 = i₁.val := congrArg Fin.val hc; omega,
            fun hc ↦ by have hval : i₂.val + 1 = i₂.val := congrArg Fin.val hc; omega⟩,
            ⟨by change i₂.val + 1 < b.val; omega, hne1, fun hc ↦ absurd hc hp2⟩⟩
  · rintro (hmk | ⟨hne1, hne2, hcases⟩)
    · rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      refine ⟨⟨h, h.ne', fun _ ↦ rfl⟩, ?_⟩
      rintro ⟨j, ⟨hj1, _, _⟩, ⟨_, _, hj2⟩⟩
      exact hj1.ne (hj2 rfl).symm
    · rcases hcases with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b, h3c⟩ | ⟨h4a, h4b, h4c⟩
      · refine ⟨⟨by change a.val < b.val; omega, hne1, fun hc ↦ absurd hc hne2⟩, ?_⟩
        rintro ⟨j, ⟨hj1, _, _⟩, ⟨hj2, _, _⟩⟩
        change a.val < j.val at hj1
        change j.val < b.val at hj2
        omega
      · refine ⟨⟨by change a.val < b.val; omega, hne1, fun hc ↦ absurd hc hne2⟩, ?_⟩
        rintro ⟨j, ⟨hj1, hjne, _⟩, ⟨hj2, _, _⟩⟩
        change a.val < j.val at hj1
        change j.val < b.val at hj2
        exact hjne (Fin.ext (by omega))
      · refine ⟨⟨by change a.val < b.val; omega, hne1, fun hc ↦ absurd hc hne2⟩, ?_⟩
        rintro ⟨j, ⟨hj1, _, hjeq⟩, ⟨hj2, _, _⟩⟩
        change a.val < j.val at hj1
        change j.val < b.val at hj2
        exact h3a (hjeq (Fin.ext (by omega)))
      · refine ⟨⟨by change a.val < b.val; omega, hne1, fun hc ↦ absurd hc hne2⟩, ?_⟩
        rintro ⟨j, ⟨hj1, hjne, hjeq⟩, ⟨hj2, _, _⟩⟩
        change a.val < j.val at hj1
        change j.val < b.val at hj2
        by_cases hj : j.val = i₁.val
        · exact hjne (Fin.ext hj)
        · have hp1 : a = i₁ := hjeq (Fin.ext (by omega))
          have hval : a.val = i₁.val := congrArg Fin.val hp1
          omega

/-- Helper: `Prod.fst` is injective on `(minimalPairs (qPattern n i₁ i₂)).erase (i₁, i₂)`. -/
private lemma injOn_fst_erase_minimalPairs_qPattern {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    Set.InjOn Prod.fst
      ((minimalPairs (qPattern n i₁ i₂)).erase (i₁, i₂) : Set (Fin n × Fin n)) := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
  dsimp only at hpq
  subst hpq
  rcases Finset.mem_erase.mp hp with ⟨hpne, hpmin⟩
  rcases Finset.mem_erase.mp hq with ⟨hqne, hqmin⟩
  have hp' := ((mem_minimalPairs_qPattern_iff h).mp hpmin).resolve_left hpne
  have hq' := ((mem_minimalPairs_qPattern_iff h).mp hqmin).resolve_left hqne
  have hlt : i₁.val < i₂.val := h
  rcases hp' with
    ⟨hpne1, hpne2, hp1 | ⟨hp2a, hp2b⟩ | ⟨hp3a, hp3b, hp3c⟩ | ⟨hp4a, hp4b, hp4c⟩⟩ <;>
    rcases hq' with
      ⟨hqne1, hqne2, hq1 | ⟨hq2a, hq2b⟩ | ⟨hq3a, hq3b, hq3c⟩ | ⟨hq4a, hq4b, hq4c⟩⟩
  · exact congrArg (Prod.mk a) (Fin.ext (by omega))
  · exact absurd (Fin.ext (by omega)) hpne1
  · exact absurd (Fin.ext (by omega)) hpne2
  · exact absurd (Fin.ext (by omega)) hpne1
  · exact absurd (Fin.ext (by omega)) hqne1
  · exact congrArg (Prod.mk a) (Fin.ext (by omega))
  · omega
  · exact absurd (Fin.ext (by omega)) hpne2
  · exact absurd (Fin.ext (by omega)) hqne2
  · omega
  · exact congrArg (Prod.mk a) (Fin.ext (by omega))
  · omega
  · exact absurd (Fin.ext (by omega)) hqne1
  · exact absurd (Fin.ext (by omega)) hqne2
  · omega
  · exact congrArg (Prod.mk a) (Fin.ext (by omega))

/-- For `i₁ < i₂` with `i₂.val + 1 < n`, `qPattern n i₁ i₂` has `n - 1` minimal pairs if
`i₁.val + 1 = i₂.val` and `n` minimal pairs otherwise. -/
theorem card_minimalPairs_qPattern {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) (hi₂ : i₂.val + 1 < n) :
    (minimalPairs (qPattern n i₁ i₂)).card = if i₁.val + 1 = i₂.val then n - 1 else n := by
  have hlt : i₁.val < i₂.val := h
  have hmem_pair : (i₁, i₂) ∈ minimalPairs (qPattern n i₁ i₂) :=
    (mem_minimalPairs_qPattern_iff h).mpr (Or.inl rfl)
  set S := (minimalPairs (qPattern n i₁ i₂)).erase (i₁, i₂)
  have hcard_S : (minimalPairs (qPattern n i₁ i₂)).card = S.card + 1 :=
    (Finset.card_erase_add_one hmem_pair).symm
  rw [hcard_S]
  by_cases hadj : i₁.val + 1 = i₂.val
  · simp only [hadj, ↓reduceIte]
    let T : Finset (Fin n) := (Finset.univ.erase ⟨n - 1, by omega⟩).erase i₁
    have hbij : S.card = T.card := by
      refine Finset.card_nbij Prod.fst ?_ (injOn_fst_erase_minimalPairs_qPattern h) ?_
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_erase.mp hp with ⟨hpne, hpmin⟩
        rcases ((mem_minimalPairs_qPattern_iff h).mp hpmin).resolve_left hpne with
          ⟨hpne1, hpne2, hp1 | ⟨hp2a, hp2b⟩ | ⟨hp3a, hp3b, hp3c⟩ | ⟨hp4a, hp4b, hp4c⟩⟩
        · rw [Finset.mem_coe]
          simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
          exact ⟨fun h1 ↦ hpne2 (Fin.ext (by omega)), by omega⟩
        · exfalso
          exact hpne2 (Fin.ext (by omega))
        · exfalso
          exact hp3a (Fin.ext (by omega))
        · rw [Finset.mem_coe]
          simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩
      · intro a ha
        rw [Finset.mem_coe] at ha
        simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at ha
        by_cases ha1 : a.val + 1 = i₁.val
        · refine ⟨(a, ⟨i₂.val + 1, hi₂⟩), ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
          exact ⟨fun hc ↦ by have hval : a.val = i₁.val := congrArg (·.1.val) hc; omega,
            Or.inr ⟨fun hc ↦ by have hval : i₂.val + 1 = i₁.val := congrArg Fin.val hc; omega,
              fun hc ↦ by have hval : i₂.val + 1 = i₂.val := congrArg Fin.val hc; omega,
              Or.inr (Or.inr (Or.inr ⟨ha1, hadj, rfl⟩))⟩⟩
        · refine ⟨(a, ⟨a.val + 1, by omega⟩), ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
          exact ⟨fun hc ↦ ha.1 (congrArg (·.1.val) hc),
            Or.inr ⟨fun hc ↦ ha1 (congrArg Fin.val hc),
              fun hc ↦ ha.1 (by have hval : a.val + 1 = i₂.val := congrArg Fin.val hc; omega),
              Or.inl rfl⟩⟩
    have hi₁_mem : i₁ ∈ (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
      omega
    rw [hbij, Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  · simp only [hadj, ↓reduceIte]
    let T : Finset (Fin n) := Finset.univ.erase ⟨n - 1, by omega⟩
    have hbij : S.card = T.card := by
      refine Finset.card_nbij Prod.fst ?_ (injOn_fst_erase_minimalPairs_qPattern h) ?_
      · rintro ⟨a, b⟩ hp
        have hp_lt : a.val < b.val :=
          (mem_qPattern_iff.mp (mem_minimalPairs_iff.mp (Finset.mem_erase.mp hp).2).1).1
        rw [Finset.mem_coe]
        simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
        omega
      · intro a ha
        rw [Finset.mem_coe] at ha
        simp only [T, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at ha
        by_cases ha1 : a.val + 1 = i₁.val
        · refine ⟨(a, ⟨i₁.val + 1, by omega⟩), ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
          exact ⟨fun hc ↦ by have hval : a.val = i₁.val := congrArg (·.1.val) hc; omega,
            Or.inr ⟨fun hc ↦ by have hval : i₁.val + 1 = i₁.val := congrArg Fin.val hc; omega,
              fun hc ↦ hadj (congrArg Fin.val hc), Or.inr (Or.inl ⟨ha1, rfl⟩)⟩⟩
        · by_cases ha2 : a.val + 1 = i₂.val
          · refine ⟨(a, ⟨i₂.val + 1, hi₂⟩), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
            exact ⟨fun hc ↦ by have hval : i₂.val + 1 = i₂.val := congrArg (·.2.val) hc; omega,
              Or.inr ⟨fun hc ↦ by have hval : i₂.val + 1 = i₁.val := congrArg Fin.val hc; omega,
                fun hc ↦ by have hval : i₂.val + 1 = i₂.val := congrArg Fin.val hc; omega,
                Or.inr (Or.inr (Or.inl ⟨fun hc ↦ hadj (by rw [← congrArg Fin.val hc, ha2]),
                  ha2, rfl⟩))⟩⟩
          · refine ⟨(a, ⟨a.val + 1, by omega⟩), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
            exact ⟨fun hc ↦ ha2 (congrArg (·.2.val) hc),
              Or.inr ⟨fun hc ↦ ha1 (congrArg Fin.val hc),
                fun hc ↦ ha2 (congrArg Fin.val hc), Or.inl rfl⟩⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

/-- In the boundary case `i₂.val + 1 = n` with `3 ≤ n` (1-indexed `j = n`), `qPattern n i₁ i₂` has
`n - 2` minimal pairs if `i₁.val + 1 = i₂.val` and `n - 1` minimal pairs otherwise. -/
theorem card_minimalPairs_qPattern_last {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) (hn : 3 ≤ n)
    (hi₂ : i₂.val + 1 = n) :
    (minimalPairs (qPattern n i₁ i₂)).card = if i₁.val + 1 = i₂.val then n - 2 else n - 1 := by
  have hlt : i₁.val < i₂.val := h
  have hmem_pair : (i₁, i₂) ∈ minimalPairs (qPattern n i₁ i₂) :=
    (mem_minimalPairs_qPattern_iff h).mpr (Or.inl rfl)
  set S := (minimalPairs (qPattern n i₁ i₂)).erase (i₁, i₂)
  have hcard_S : (minimalPairs (qPattern n i₁ i₂)).card = S.card + 1 :=
    (Finset.card_erase_add_one hmem_pair).symm
  rw [hcard_S]
  by_cases hadj : i₁.val + 1 = i₂.val
  · simp only [hadj, ↓reduceIte]
    let T : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val + 3 < n
    have hbij : S.card = T.card := by
      refine Finset.card_nbij Prod.fst ?_ (injOn_fst_erase_minimalPairs_qPattern h) ?_
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_erase.mp hp with ⟨hpne, hpmin⟩
        rcases ((mem_minimalPairs_qPattern_iff h).mp hpmin).resolve_left hpne with
          ⟨hpne1, hpne2, hp1 | ⟨hp2a, hp2b⟩ | ⟨hp3a, hp3b, hp3c⟩ | ⟨hp4a, hp4b, hp4c⟩⟩
        · rw [Finset.mem_coe]
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : b.val ≠ i₁.val := fun hc ↦ hpne1 (Fin.ext hc)
          have h2 : b.val ≠ i₂.val := fun hc ↦ hpne2 (Fin.ext hc)
          omega
        · exfalso
          exact hpne2 (Fin.ext (by omega))
        · omega
        · omega
      · intro a ha
        rw [Finset.mem_coe] at ha
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨(a, ⟨a.val + 1, by omega⟩), ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
        exact ⟨fun hc ↦ by have hval : a.val = i₁.val := congrArg (·.1.val) hc; omega,
          Or.inr ⟨fun hc ↦ by have hval : a.val + 1 = i₁.val := congrArg Fin.val hc; omega,
            fun hc ↦ by have hval : a.val + 1 = i₂.val := congrArg Fin.val hc; omega, Or.inl rfl⟩⟩
    let f : Fin (n - 3) → Fin n := fun k ↦ ⟨k.val, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ hc ↦ Fin.ext (congrArg Fin.val hc : _)
    have hT : T = Finset.univ.image f := by
      ext a
      simp only [T, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun ha ↦ ⟨⟨a.val, by omega⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by omega⟩
    rw [hbij, hT, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  · simp only [hadj, ↓reduceIte]
    let T : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val + 2 < n
    have hbij : S.card = T.card := by
      refine Finset.card_nbij Prod.fst ?_ (injOn_fst_erase_minimalPairs_qPattern h) ?_
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_erase.mp hp with ⟨hpne, hpmin⟩
        rcases ((mem_minimalPairs_qPattern_iff h).mp hpmin).resolve_left hpne with
          ⟨hpne1, hpne2, hp1 | ⟨hp2a, hp2b⟩ | ⟨hp3a, hp3b, hp3c⟩ | ⟨hp4a, hp4b, hp4c⟩⟩
        · rw [Finset.mem_coe]
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have h2 : b.val ≠ i₂.val := fun hc ↦ hpne2 (Fin.ext hc)
          omega
        · rw [Finset.mem_coe]
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · omega
        · omega
      · intro a ha
        rw [Finset.mem_coe] at ha
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        by_cases ha1 : a.val + 1 = i₁.val
        · refine ⟨(a, ⟨i₁.val + 1, by omega⟩), ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
          exact ⟨fun hc ↦ by have hval : a.val = i₁.val := congrArg (·.1.val) hc; omega,
            Or.inr ⟨fun hc ↦ by have hval : i₁.val + 1 = i₁.val := congrArg Fin.val hc; omega,
              fun hc ↦ hadj (congrArg Fin.val hc), Or.inr (Or.inl ⟨ha1, rfl⟩)⟩⟩
        · refine ⟨(a, ⟨a.val + 1, by omega⟩), ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_erase, mem_minimalPairs_qPattern_iff h]
          exact ⟨fun hc ↦ by have hval : a.val + 1 = i₂.val := congrArg (·.2.val) hc; omega,
            Or.inr ⟨fun hc ↦ ha1 (congrArg Fin.val hc),
              fun hc ↦ by have hval : a.val + 1 = i₂.val := congrArg Fin.val hc; omega, Or.inl rfl⟩⟩
    let f : Fin (n - 2) → Fin n := fun k ↦ ⟨k.val, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ hc ↦ Fin.ext (congrArg Fin.val hc : _)
    have hT : T = Finset.univ.image f := by
      ext a
      simp only [T, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun ha ↦ ⟨⟨a.val, by omega⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by omega⟩
    rw [hbij, hT, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega

/-- For `i₁ < i₂` with `i₂.val + 1 < n` and any finite ring `F`, the commutator subgroup of
`Q_{n, i₁, i₂}` has index `|F| ^ (n - 1)` when `i₁.val + 1 = i₂.val` and `|F| ^ n` otherwise. -/
theorem index_commutator_qSubgroup {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) (hi₂ : i₂.val + 1 < n)
    {F : Type*} [Ring F] [Fintype F] :
    (commutator (qSubgroup n i₁ i₂ h F)).index =
      if i₁.val + 1 = i₂.val then (Fintype.card F) ^ (n - 1) else (Fintype.card F) ^ n := by
  rw [index_commutator_congr (MulEquiv.subgroupCongr (qSubgroup_eq_patternSubgroup n i₁ i₂ h F)),
    index_commutator_patternSubgroup, card_minimalPairs_qPattern h hi₂]
  split_ifs <;> rfl

/-- In the boundary case `i₂.val + 1 = n` with `3 ≤ n` and any finite ring `F`, the commutator
subgroup of `Q_{n, i₁, i₂}` has index `|F| ^ (n - 2)` when `i₁.val + 1 = i₂.val` and
`|F| ^ (n - 1)` otherwise. -/
theorem index_commutator_qSubgroup_last {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) (hn : 3 ≤ n)
    (hi₂ : i₂.val + 1 = n) {F : Type*} [Ring F] [Fintype F] :
    (commutator (qSubgroup n i₁ i₂ h F)).index =
      if i₁.val + 1 = i₂.val then (Fintype.card F) ^ (n - 2) else (Fintype.card F) ^ (n - 1) := by
  rw [index_commutator_congr (MulEquiv.subgroupCongr (qSubgroup_eq_patternSubgroup n i₁ i₂ h F)),
    index_commutator_patternSubgroup, card_minimalPairs_qPattern_last h hn hi₂]
  split_ifs <;> rfl

/-- Boundary witness on `Q_{4, 1, 4}` (0-indexed `Q_{4, 0, 3}`): over any nontrivial finite ring
`F`, the commutator index is `|F| ^ 3`, strictly smaller than `|F| ^ 4`. -/
theorem index_commutator_qSubgroup_four_zero_three {F : Type*} [Ring F] [Fintype F] [Nontrivial F] :
    (commutator (qSubgroup 4 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) F)).index =
      (Fintype.card F) ^ 3 ∧
    (commutator (qSubgroup 4 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) F)).index ≠
      (Fintype.card F) ^ 4 := by
  have hval :
      (commutator (qSubgroup 4 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) F)).index =
        (Fintype.card F) ^ 3 := by
    simpa using index_commutator_qSubgroup_last (n := 4) (i₁ := ⟨0, by decide⟩)
      (i₂ := ⟨3, by decide⟩) (by decide) (by decide) rfl (F := F)
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card (by decide : 3 < 4)).ne

end QSubgroup

end Papers.arxiv_2201_07071
