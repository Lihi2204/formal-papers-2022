module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_07071.DualAction
public import Papers.arxiv_2201_07071.PatternGroup

/-!
# Guarded Character Counts, Small-Dimension Groups, and Case 1 Reduction

This module introduces the guarded division character count `numIrredCharDiv`, establishes basic
identities for `U_1(F)` and `U_2(F)` alongside pattern cardinality lemmas for `P_{s, i}` and
`Q_{s, i₁, i₂}`, and derives the Case 1 (`t = 1`) recursive character-degree reduction formulas
for `TauCeti.upperUnitriangularGroup (Fin n) F` over a finite field `F` of order
`q = Fintype.card F`, culminating in the linear character count `N_1(U_n(F)) = q ^ (n - 1)`.

## Main declarations

* `Papers.arxiv_2201_07071.numIrredCharDiv`: guarded character count `N_{k / d}(G)`
  (returning `0` when `¬ d ∣ k`).
* `Papers.arxiv_2201_07071.numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum_div`:
  Clifford–Gallagher quasimonomial reduction written in terms of `numIrredCharDiv`.
* `Papers.arxiv_2201_07071.twoUpperUnitriangularEquiv`: group isomorphism
  `upperUnitriangularGroup (Fin 2) F ≃* Multiplicative F`.
* `Papers.arxiv_2201_07071.card_trivialColPattern_add`,
  `Papers.arxiv_2201_07071.card_trivialColPattern_inter_add`,
  `Papers.arxiv_2201_07071.card_qPattern_add`,
  `Papers.arxiv_2201_07071.trivialColSubgroup_inf_eq_patternSubgroup`: pattern cardinality
  identities and intersection pattern characterization.
* `Papers.arxiv_2201_07071.numIrredChar_case1`,
  `Papers.arxiv_2201_07071.numIrredChar_case1_split`,
  `Papers.arxiv_2201_07071.numIrredCharDiv_case1`,
  `Papers.arxiv_2201_07071.numIrredCharDiv_case1_split`,
  `Papers.arxiv_2201_07071.numIrredChar_one_succ`,
  `Papers.arxiv_2201_07071.numIrredChar_one_upperUnitriangularGroup`: the `t = 1`
  character-degree reduction formulas and linear character count `N_1(U_n(F)) = q ^ (n - 1)`.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`, Section 3 (lines 330–354):
  - Case 1 (`t = 1`, lines 330–354): Eq. (3.4) (`numIrredChar_case1`), Eq. (3.5)
    (`numIrredChar_case1_split`), and `N_1(U_n) = q N_1(U_{n - 1}) = q ^ (n - 1)`
    (`numIrredChar_one_succ`, `numIrredChar_one_upperUnitriangularGroup`).
-/

public section

namespace Papers.arxiv_2201_07071

open Matrix TauCeti TauCeti.UpperUnitriangularGroup
open scoped Papers.arxiv_2201_07071

open Matrix

/-! ### 1. Guarded Character-Degree Counts -/

section NumIrredCharDiv

/-- The number of complex irreducible characters of `G` whose degree times `d` equals `k`
(equivalently, `N_{k / d}(G)` when `d ∣ k`, and `0` otherwise). -/
noncomputable def numIrredCharDiv (G : Type*) [Group G] [Finite G] (k d : ℕ) : ℕ :=
  if d ∣ k then numIrredCharOfDegree G (k / d) else 0

/-- Unfolding identity for `numIrredCharDiv`. -/
theorem numIrredCharDiv_def (G : Type*) [Group G] [Finite G] (k d : ℕ) :
    numIrredCharDiv G k d = if d ∣ k then numIrredCharOfDegree G (k / d) else 0 := by
  rfl

@[simp, grind =]
theorem numIrredCharDiv_zero_left (G : Type*) [Group G] [Finite G] (d : ℕ) :
    numIrredCharDiv G 0 d = 0 := by
  simp [numIrredCharDiv_def]

@[simp, grind =]
theorem numIrredCharDiv_zero_right (G : Type*) [Group G] [Finite G] (k : ℕ) :
    numIrredCharDiv G k 0 = 0 := by
  simp [numIrredCharDiv_def]

@[simp, grind =]
theorem numIrredCharDiv_one (G : Type*) [Group G] [Finite G] (k : ℕ) :
    numIrredCharDiv G k 1 = numIrredCharOfDegree G k := by
  simp [numIrredCharDiv_def]

/-- Isomorphic finite groups have the same guarded character count `numIrredCharDiv`. -/
theorem numIrredCharDiv_congr {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) (k d : ℕ) : numIrredCharDiv G k d = numIrredCharDiv H k d := by
  simp only [numIrredCharDiv_def]
  split_ifs
  · exact numIrredCharOfDegree_congr e _
  · rfl

/-- Evaluation of `numIrredCharDiv G k d` when `d ∣ k`. -/
theorem numIrredCharDiv_of_dvd (G : Type*) [Group G] [Finite G] {k d : ℕ} (h : d ∣ k) :
    numIrredCharDiv G k d = numIrredCharOfDegree G (k / d) := by
  simp [numIrredCharDiv_def, h]

/-- Evaluation of `numIrredCharDiv G k d` when `¬ d ∣ k`. -/
theorem numIrredCharDiv_of_not_dvd (G : Type*) [Group G] [Finite G] {k d : ℕ} (h : ¬ d ∣ k) :
    numIrredCharDiv G k d = 0 := by
  simp [numIrredCharDiv_def, h]

/-- Cancellation of a positive common left factor `c` in `numIrredCharDiv`. -/
theorem numIrredCharDiv_mul_left (G : Type*) [Group G] [Finite G] {c : ℕ} (hc : 0 < c)
    (k d : ℕ) : numIrredCharDiv G (c * k) (c * d) = numIrredCharDiv G k d := by
  simp only [numIrredCharDiv_def, Nat.mul_dvd_mul_iff_left hc, Nat.mul_div_mul_left _ _ hc]

/-- Splitting a product divisor `d₁ * d₂` in `numIrredCharDiv` into iterated guarded division. -/
theorem numIrredCharDiv_mul_right (G : Type*) [Group G] [Finite G] (k d₁ d₂ : ℕ) :
    numIrredCharDiv G k (d₁ * d₂) = if d₁ ∣ k then numIrredCharDiv G (k / d₁) d₂ else 0 := by
  by_cases hd₁ : d₁ = 0
  · subst hd₁; simp [numIrredCharDiv_def]
  · by_cases h1 : d₁ ∣ k
    · simp only [h1, ↓reduceIte, numIrredCharDiv_def, (Nat.dvd_div_iff_mul_dvd h1).symm,
        Nat.div_div_eq_div_mul]
    · simp [h1, numIrredCharDiv_of_not_dvd G fun h ↦ h1 (dvd_trans (dvd_mul_right d₁ d₂) h)]

/-- Guarded character count of degree `q ^ a` divided by `q ^ b` when `2 ≤ q`. -/
theorem numIrredCharDiv_pow_pow (G : Type*) [Group G] [Finite G] {q : ℕ} (hq : 2 ≤ q)
    (a b : ℕ) :
    numIrredCharDiv G (q ^ a) (q ^ b) =
      if b ≤ a then numIrredCharOfDegree G (q ^ (a - b)) else 0 := by
  by_cases hba : b ≤ a
  · have hpos : 0 < q ^ b := pow_pos (by omega) b
    simp only [hba, ↓reduceIte]
    rw [show q ^ a = q ^ b * q ^ (a - b) by rw [← pow_add, Nat.add_sub_of_le hba],
      ← mul_one (q ^ b), mul_assoc, one_mul, numIrredCharDiv_mul_left G hpos, numIrredCharDiv_one]
  · simp [hba, numIrredCharDiv_of_not_dvd G (Nat.not_dvd_of_pos_of_lt (pow_pos (by omega) a)
      (Nat.pow_lt_pow_right hq (Nat.lt_of_not_le hba)))]

/-- Taking a direct product with a finite abelian group `A` multiplies `numIrredCharDiv` by
`Nat.card A`. -/
theorem numIrredCharDiv_prod_of_isMulCommutative (G A : Type*) [Group G] [Finite G]
    [Group A] [Finite A] [IsMulCommutative A] (k d : ℕ) :
    numIrredCharDiv (G × A) k d = Nat.card A * numIrredCharDiv G k d := by
  simp only [numIrredCharDiv_def]
  split_ifs
  · exact numIrredCharOfDegree_prod_of_isMulCommutative G A (k / d)
  · simp

/-- Quasimonomial sum reduction formula for `U_{t + s}(F)` written using `numIrredCharDiv`. -/
theorem numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum_div
    {F : Type*} [Field F] [Fintype F] (t s k : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin (t + s)) F) k =
      ∑ T ∈ quasimonomialFinset s t F,
        numIrredCharDiv (unitriangularStabilizer T) k (unitriangularStabilizer T).index := by
  rw [numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum t s k]; rfl

end NumIrredCharDiv

/-! ### 2. Small-Dimension Unitriangular Groups and Pattern Cardinalities -/

section SmallUnitriangular

variable {F : Type*} [Ring F]

/-- The `1 × 1` upper-unitriangular group `U_1(F)` is trivial (`Subsingleton`). -/
scoped instance instSubsingleton_upperUnitriangularGroup_one :
    Subsingleton (upperUnitriangularGroup (Fin 1) F) where
  allEq _ _ := UpperUnitriangularGroup.ext fun _ _ _ ↦ by omega

/-- Group isomorphism `U_2(F) ≃* Multiplicative F` extracting the `(0, 1)` entry. -/
noncomputable def twoUpperUnitriangularEquiv :
    upperUnitriangularGroup (Fin 2) F ≃* Multiplicative F where
  toFun B := Multiplicative.ofAdd (((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1)
  invFun a := upperTransvection (by decide : (0 : Fin 2) < 1) (Multiplicative.toAdd a)
  left_inv B := UpperUnitriangularGroup.ext fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  right_inv a := Multiplicative.toAdd.injective (by simp)
  map_mul' B₁ B₂ := by
    rw [← ofAdd_add]
    congr 1
    change (((B₁ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      ((B₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, apply_diag B₁, apply_diag B₂, one_mul, mul_one,
      add_comm]

@[simp, grind =]
theorem twoUpperUnitriangularEquiv_apply (B : upperUnitriangularGroup (Fin 2) F) :
    Multiplicative.toAdd (twoUpperUnitriangularEquiv B) =
      ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 := by
  rfl

@[simp, grind =]
theorem twoUpperUnitriangularEquiv_symm_apply (a : Multiplicative F) :
    ((twoUpperUnitriangularEquiv.symm a : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
      Multiplicative.toAdd a := by
  change ((upperTransvection (by decide : (0 : Fin 2) < 1) (Multiplicative.toAdd a) :
    GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = _
  rw [upperTransvection_apply_same (by decide : (0 : Fin 2) < 1)]

/-- `U_2(F)` is abelian for every ring `F`. -/
scoped instance instIsMulCommutative_upperUnitriangularGroup_two :
    IsMulCommutative (upperUnitriangularGroup (Fin 2) F) :=
  ⟨⟨fun B₁ B₂ ↦ twoUpperUnitriangularEquiv.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Over a finite ring `F`, `|U_2(F)| = |F|`. -/
theorem card_upperUnitriangularGroup_two [Fintype F] :
    Nat.card (upperUnitriangularGroup (Fin 2) F) = Fintype.card F := by
  rw [card_upperUnitriangularGroup 2]; simp

private lemma card_nonzero_subtype [Fintype F] :
    Nat.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
  classical
  let e : {x : F // x ≠ 0} ≃ ↥(Finset.univ.erase (0 : F)) :=
    { toFun x := ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun x := ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private def colPairs (s : ℕ) (i : Fin s) : Finset (Fin s × Fin s) :=
  Finset.univ.filter fun p ↦ p.1 < i ∧ p.2 = i

private lemma card_colPairs {s : ℕ} (i : Fin s) : (colPairs s i).card = i.val := by
  let f : Fin i.val → Fin s × Fin s := fun y ↦ (⟨y.val, by omega⟩, i)
  have himg : colPairs s i = Finset.univ.image f := by
    ext ⟨a, b⟩
    simp only [colPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f,
      Prod.mk.injEq]
    exact ⟨fun ⟨ha, hb⟩ ↦ by subst hb; exact ⟨⟨a.val, ha⟩, Fin.ext rfl, rfl⟩,
      fun ⟨y, ha, hb⟩ ↦ ⟨ha ▸ y.isLt, hb.symm⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦
    Fin.ext (congrArg (fun p : Fin s × Fin s ↦ p.1.val) h)), Finset.card_univ, Fintype.card_fin]

private lemma disjoint_colPairs {s : ℕ} {i₁ i₂ : Fin s} (h : i₁ ≠ i₂) :
    Disjoint (colPairs s i₁) (colPairs s i₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    h ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)

/-- Cardinality of `trivialColPattern s i` plus `i` equals `s * (s - 1) / 2`. -/
theorem card_trivialColPattern_add {s : ℕ} (i : Fin s) :
    (trivialColPattern s i).card + i.val = s * (s - 1) / 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := strictUpperPairs s)
    (p := fun p : Fin s × Fin s ↦ p.2 ≠ i)
  have h1 : (strictUpperPairs s).filter (fun p ↦ p.2 ≠ i) = trivialColPattern s i := by
    ext p; simp [mem_strictUpperPairs_iff, mem_trivialColPattern_iff]
  have h2 : (strictUpperPairs s).filter (fun p ↦ ¬ p.2 ≠ i) = colPairs s i := by
    ext ⟨a, b⟩
    simp only [colPairs, Finset.mem_filter, mem_strictUpperPairs_iff, not_not, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨hab, hb⟩ ↦ ⟨hb ▸ hab, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨hb ▸ ha, hb⟩⟩
  rwa [h1, h2, card_colPairs i, card_strictUpperPairs] at hsplit

/-- For `i₂ < i₁`, the intersection of `trivialColPattern s i₁` and `trivialColPattern s i₂` has
cardinality plus `i₁ + i₂` equal to `s * (s - 1) / 2`. -/
theorem card_trivialColPattern_inter_add {s : ℕ} {i₁ i₂ : Fin s} (h : i₂ < i₁) :
    (trivialColPattern s i₁ ∩ trivialColPattern s i₂).card + (i₁.val + i₂.val) =
      s * (s - 1) / 2 := by
  have hpart : (strictUpperPairs s).filter (fun p ↦ p.2 ≠ i₁ ∧ p.2 ≠ i₂) =
      trivialColPattern s i₁ ∩ trivialColPattern s i₂ := by
    ext p; simp only [Finset.mem_filter, mem_strictUpperPairs_iff, Finset.mem_inter,
      mem_trivialColPattern_iff]; tauto
  have hcomp : (strictUpperPairs s).filter (fun p ↦ ¬ (p.2 ≠ i₁ ∧ p.2 ≠ i₂)) =
      colPairs s i₁ ∪ colPairs s i₂ := by
    ext ⟨a, b⟩
    simp only [colPairs, Finset.mem_filter, mem_strictUpperPairs_iff, not_and, not_not,
      Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hab, himp⟩
      by_cases hb1 : b = i₁
      · subst hb1; exact Or.inl ⟨hab, rfl⟩
      · have hb2 := himp hb1; subst hb2; exact Or.inr ⟨hab, rfl⟩
    · rintro (⟨ha, rfl⟩ | ⟨ha, rfl⟩)
      · exact ⟨ha, fun h11 ↦ absurd rfl h11⟩
      · exact ⟨ha, fun _ ↦ rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := strictUpperPairs s)
    (p := fun p : Fin s × Fin s ↦ p.2 ≠ i₁ ∧ p.2 ≠ i₂)
  rwa [hpart, hcomp, Finset.card_union_of_disjoint (disjoint_colPairs h.ne'), card_colPairs i₁,
    card_colPairs i₂, card_strictUpperPairs] at hsplit

/-- For `i₁ < i₂`, `(qPattern s i₁ i₂).card + (i₁ + i₂) = s * (s - 1) / 2 + 1`. -/
theorem card_qPattern_add {s : ℕ} {i₁ i₂ : Fin s} (h : i₁ < i₂) :
    (qPattern s i₁ i₂).card + (i₁.val + i₂.val) = s * (s - 1) / 2 + 1 := by
  have hpart : (strictUpperPairs s).filter
      (fun p ↦ p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁)) = qPattern s i₁ i₂ := by
    ext p; simp [mem_strictUpperPairs_iff, mem_qPattern_iff]
  have hcomp :
      insert (i₁, i₂)
        ((strictUpperPairs s).filter (fun p ↦ ¬ (p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁)))) =
      colPairs s i₁ ∪ colPairs s i₂ := by
    ext ⟨a, b⟩
    simp only [colPairs, Finset.mem_insert, Finset.mem_filter, mem_strictUpperPairs_iff, not_and,
      not_forall, Finset.mem_union, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hab, himp⟩)
      · exact Or.inr ⟨h, rfl⟩
      · by_cases hb1 : b = i₁
        · subst hb1; exact Or.inl ⟨hab, rfl⟩
        · obtain ⟨rfl, _⟩ := himp hb1; exact Or.inr ⟨hab, rfl⟩
    · rintro (⟨ha, rfl⟩ | ⟨ha, rfl⟩)
      · exact Or.inr ⟨ha, fun h11 ↦ absurd rfl h11⟩
      · by_cases ha1 : a = i₁
        · exact Or.inl ⟨ha1, rfl⟩
        · exact Or.inr ⟨ha, fun _ ↦ ⟨rfl, ha1⟩⟩
  have hnotin : (i₁, i₂) ∉
      (strictUpperPairs s).filter (fun p ↦ ¬ (p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁))) :=
    fun hmem ↦ (Finset.mem_filter.mp hmem).2 ⟨h.ne', fun _ ↦ rfl⟩
  have hcomp_card :
      ((strictUpperPairs s).filter (fun p ↦ ¬ (p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁)))).card + 1 =
        i₁.val + i₂.val := by
    rw [← Finset.card_insert_of_notMem hnotin, hcomp,
      Finset.card_union_of_disjoint (disjoint_colPairs h.ne), card_colPairs i₁, card_colPairs i₂]
  have hsplit := Finset.card_filter_add_card_filter_not (s := strictUpperPairs s)
    (p := fun p : Fin s × Fin s ↦ p.2 ≠ i₁ ∧ (p.2 = i₂ → p.1 = i₁))
  rw [hpart, card_strictUpperPairs] at hsplit
  omega

private lemma index_eq_of_card_eq {G H : Type*} [Group G] [Group H] [Finite H]
    (K : Subgroup G) (e : K ≃* H) {d : ℕ} (hd : Nat.card H * d = Nat.card G) :
    K.index = d := by
  have hcard : Nat.card K = Nat.card H := Nat.card_congr e.toEquiv
  exact Nat.mul_right_cancel Nat.card_pos
    (by rw [← hcard, Subgroup.index_mul_card, hcard, ← hd, mul_comm])

/-- The intersection `P_{s, i₁} ⊓ P_{s, i₂}` is the pattern subgroup associated to
`trivialColPattern s i₁ ∩ trivialColPattern s i₂`. -/
theorem trivialColSubgroup_inf_eq_patternSubgroup {s : ℕ} {i₁ i₂ : Fin s} :
    (trivialColSubgroup s i₁ F ⊓ trivialColSubgroup s i₂ F : Subgroup _) =
      patternSubgroup (trivialColPattern s i₁ ∩ trivialColPattern s i₂)
        ((isClosedPattern_def _).mpr
          ⟨fun _ hp ↦ (isClosedPattern_trivialColPattern s i₁).lt_of_mem
              (Finset.mem_inter.mp hp).1,
            fun _ _ _ hij hjk ↦ Finset.mem_inter.mpr
              ⟨(isClosedPattern_trivialColPattern s i₁).trans
                  (Finset.mem_inter.mp hij).1 (Finset.mem_inter.mp hjk).1,
                (isClosedPattern_trivialColPattern s i₂).trans
                  (Finset.mem_inter.mp hij).2 (Finset.mem_inter.mp hjk).2⟩⟩) := by
  ext A
  simp only [Subgroup.mem_inf, mem_trivialColSubgroup_iff, mem_patternSubgroup_iff,
    Finset.mem_inter, mem_trivialColPattern_iff]
  constructor
  · rintro ⟨h1, h2⟩ a b hab hnot
    by_cases hb1 : b = i₁
    · subst hb1; exact h1 a hab
    · by_cases hb2 : b = i₂
      · subst hb2; exact h2 a hab
      · exact absurd ⟨⟨hab, hb1⟩, ⟨hab, hb2⟩⟩ hnot
  · intro hA
    exact ⟨fun y hy ↦ hA y i₁ hy fun h ↦ h.1.2 rfl,
      fun y hy ↦ hA y i₂ hy fun h ↦ h.2.2 rfl⟩

end SmallUnitriangular

/-! ### 3. Case 1: Block Index `t = 1` -/

section CaseOne

/-- The stabilizer of the zero matrix `0 ∈ F^{s × t}` is all of `U_s(F) × U_t(F)`. -/
theorem unitriangularStabilizer_zero_eq_top {s t : ℕ} {F : Type*} [Ring F] :
    unitriangularStabilizer (0 : Matrix (Fin s) (Fin t) F) = ⊤ := by
  ext g; simp [mem_unitriangularStabilizer_iff]

/-- For any `s, t : ℕ`, the stabilizer of `0 ∈ F^{s × t}` has index `1`. -/
theorem index_unitriangularStabilizer_zero {s t : ℕ} {F : Type*} [Ring F] :
    (unitriangularStabilizer (0 : Matrix (Fin s) (Fin t) F)).index = 1 := by
  rw [unitriangularStabilizer_zero_eq_top, Subgroup.index_top]

/-- For `t = 1`, the stabilizer of `0 ∈ F^{s × 1}` is isomorphic to `U_s(F)`. -/
def unitriangularStabilizerZeroOneEquiv (s : ℕ) (F : Type*) [Ring F] :
    unitriangularStabilizer (0 : Matrix (Fin s) (Fin 1) F) ≃* upperUnitriangularGroup (Fin s) F :=
  { toFun g := g.1.1
    invFun A := ⟨(A, 1), by simp [mem_unitriangularStabilizer_iff]⟩
    left_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
    right_inv _ := rfl
    map_mul' _ _ := rfl }

/-- Membership characterization for the stabilizer of `Matrix.single i 0 f` (`f ≠ 0`) in
`U_s(F) × U_1(F)`. -/
theorem mem_unitriangularStabilizer_single_one_iff {s : ℕ} {F : Type*} [Field F]
    {i : Fin s} {f : F} (hf : f ≠ 0)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin 1) F) :
    g ∈ unitriangularStabilizer (Matrix.single i 0 f) ↔ g.1 ∈ trivialColSubgroup s i F := by
  rcases g with ⟨A, B⟩
  rw [Subsingleton.elim B 1, mem_unitriangularStabilizer_iff, unitriangularAct_eq_iff,
    OneMemClass.coe_one, Units.val_one, Matrix.mul_one, mem_trivialColSubgroup_iff]
  constructor
  · intro h y hy
    have he := congrFun (congrFun h y) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at he
    · simp only [Matrix.single_apply_same] at he
      rw [Matrix.single_apply_of_row_ne hy.ne'] at he
      exact (mul_eq_zero.mp he.symm).resolve_right hf
    · intro k _ hki; simp [Matrix.single_apply_of_row_ne hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro h
    ext r c
    rw [Fin.eq_zero c, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [Matrix.single_apply_same]
      rcases lt_trichotomy r i with hri | rfl | hir
      · rw [h r hri, zero_mul, Matrix.single_apply_of_row_ne hri.ne']
      · rw [apply_diag A, one_mul, Matrix.single_apply_same]
      · rw [isUpperTriangular A hir, zero_mul, Matrix.single_apply_of_row_ne hir.ne]
    · intro k _ hki; simp [Matrix.single_apply_of_row_ne hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- For `f ≠ 0`, the stabilizer of `Matrix.single i 0 f` in `U_s(F) × U_1(F)` is isomorphic to
`P_{s, i}` (`trivialColSubgroup s i F`). -/
def unitriangularStabilizerSingleOneEquiv {s : ℕ} {F : Type*} [Field F]
    {i : Fin s} {f : F} (hf : f ≠ 0) :
    unitriangularStabilizer (Matrix.single i (0 : Fin 1) f) ≃* trivialColSubgroup s i F where
  toFun g := ⟨g.1.1, (mem_unitriangularStabilizer_single_one_iff hf g.1).mp g.2⟩
  invFun A := ⟨(A.1, 1), (mem_unitriangularStabilizer_single_one_iff hf (A.1, 1)).mpr A.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Over a finite field `F`, the stabilizer of `Matrix.single i 0 f` (`f ≠ 0`) in
`U_s(F) × U_1(F)` has index `|F| ^ i.val`. -/
theorem index_unitriangularStabilizer_single_one {s : ℕ} {F : Type*} [Field F] [Fintype F]
    {i : Fin s} {f : F} (hf : f ≠ 0) :
    (unitriangularStabilizer (Matrix.single i (0 : Fin 1) f)).index = (Fintype.card F) ^ i.val := by
  refine index_eq_of_card_eq _ (unitriangularStabilizerSingleOneEquiv hf) ?_
  have h1 : Nat.card (upperUnitriangularGroup (Fin 1) F) = 1 := by
    rw [card_upperUnitriangularGroup 1]; simp
  rw [Nat.card_prod, h1, mul_one, card_upperUnitriangularGroup s,
    Nat.card_congr (MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup s i F)).toEquiv,
    card_patternSubgroup, ← pow_add, card_trivialColPattern_add]

private lemma sum_quasimonomialFinset_one {M : Type*} [AddCommMonoid M] (s : ℕ) (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] (g : Matrix (Fin s) (Fin 1) F → M) :
    ∑ T ∈ quasimonomialFinset s 1 F, g T =
      g 0 + ∑ i : Fin s, ∑ c : {x : F // x ≠ 0}, g (Matrix.single i (0 : Fin 1) c.1) := by
  let φ : Fin s × {x : F // x ≠ 0} → Matrix (Fin s) (Fin 1) F :=
    fun p ↦ Matrix.single p.1 (0 : Fin 1) p.2.1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
    have hi : i₁ = i₂ := by
      by_contra hne
      have h0 := congrFun (congrFun h i₁) 0
      simp only [φ, Matrix.single_apply_same] at h0
      rw [Matrix.single_apply_of_row_ne (Ne.symm hne)] at h0
      exact c₁.2 h0
    subst hi
    exact Prod.ext rfl (Subtype.ext (by simpa [φ] using congrFun (congrFun h i₁) 0))
  have h0_notin : (0 : Matrix (Fin s) (Fin 1) F) ∉ Finset.univ.image φ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro p hp
    have h0 := congrFun (congrFun hp p.1) 0
    simp only [φ, Matrix.single_apply_same, Matrix.zero_apply] at h0
    exact p.2.2 h0
  have heq : quasimonomialFinset s 1 F = insert 0 (Finset.univ.image φ) := by
    ext T
    simp only [mem_quasimonomialFinset_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hT
      by_cases hz : T = 0
      · exact Or.inl hz
      · right
        have hex : ∃ i : Fin s, T i 0 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hz (Matrix.ext fun r c ↦ by rw [Fin.eq_zero c, hall r, Matrix.zero_apply])
        obtain ⟨i, hi⟩ := hex
        refine ⟨(i, ⟨T i 0, hi⟩), Matrix.ext fun r c ↦ ?_⟩
        rw [Fin.eq_zero c]
        by_cases hr : r = i
        · subst hr; simp [φ]
        · simp [φ, hT.eq_zero_of_ne_row hi hr, Ne.symm hr]
    · rintro (rfl | ⟨p, rfl⟩)
      · exact isQuasimonomial_zero
      · exact isQuasimonomial_single p.1 (0 : Fin 1) p.2.1
  rw [heq, Finset.sum_insert h0_notin, Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h),
    Fintype.sum_prod_type]

private lemma sum_nonzero_const {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : ℕ) : (∑ _ : {x : F // x ≠ 0}, a) = (Fintype.card F - 1) * a := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := {x : F // x ≠ 0}),
    card_nonzero_subtype, smul_eq_mul]

/-- **Case 1 character-degree reduction** (Eq. (3.4)): for every finite field `F` and
`s k : ℕ`,
`N_k(U_{s + 1}(F)) = (|F| - 1) * ∑ i : Fin s, N_{k / |F| ^ i}(P_{s, i}) + N_k(U_s(F))`. -/
theorem numIrredChar_case1 {F : Type*} [Field F] [Fintype F] (s k : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin (s + 1)) F) k =
      (Fintype.card F - 1) *
          ∑ i : Fin s, numIrredCharDiv (trivialColSubgroup s i F) k (Fintype.card F ^ i.val) +
        numIrredCharOfDegree (upperUnitriangularGroup (Fin s) F) k := by
  classical
  let e := (Fin.castOrderIso (Nat.add_comm s 1)).reindexUpperUnitriangularGroup F
  rw [numIrredCharOfDegree_congr e k,
    numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum_div 1 s k, sum_quasimonomialFinset_one]
  have h0 : numIrredCharDiv (unitriangularStabilizer (0 : Matrix (Fin s) (Fin 1) F)) k
      (unitriangularStabilizer (0 : Matrix (Fin s) (Fin 1) F)).index =
      numIrredCharOfDegree (upperUnitriangularGroup (Fin s) F) k := by
    rw [index_unitriangularStabilizer_zero, numIrredCharDiv_one]
    exact numIrredCharOfDegree_congr (unitriangularStabilizerZeroOneEquiv s F) k
  have hsingle :
      (∑ i : Fin s, ∑ c : {x : F // x ≠ 0},
        numIrredCharDiv (unitriangularStabilizer (Matrix.single i (0 : Fin 1) c.1)) k
          (unitriangularStabilizer (Matrix.single i (0 : Fin 1) c.1)).index) =
      (Fintype.card F - 1) *
        ∑ i : Fin s, numIrredCharDiv (trivialColSubgroup s i F) k (Fintype.card F ^ i.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        (∑ c : {x : F // x ≠ 0},
          numIrredCharDiv (unitriangularStabilizer (Matrix.single i (0 : Fin 1) c.1)) k
            (unitriangularStabilizer (Matrix.single i (0 : Fin 1) c.1)).index) =
        ∑ _ : {x : F // x ≠ 0},
          numIrredCharDiv (trivialColSubgroup s i F) k (Fintype.card F ^ i.val) :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [index_unitriangularStabilizer_single_one c.2]
        exact numIrredCharDiv_congr (unitriangularStabilizerSingleOneEquiv c.2) k _
    rw [hinner, sum_nonzero_const]
  rw [add_comm]
  exact congrArg₂ (· + ·) hsingle h0

/-- **Case 1 split character-degree reduction** (Eq. (3.5)): for every finite field `F`,
`n ≥ 2`, and `k : ℕ`,
`N_k(U_n(F)) = |F| * N_k(U_{n - 1}(F)) + (|F| - 1) * ∑_{0 < i} N_{k / |F| ^ i}(P_{n - 1, i})`. -/
theorem numIrredChar_case1_split {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) k =
      Fintype.card F * numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F) k +
        (Fintype.card F - 1) *
          ∑ i ∈ (Finset.univ : Finset (Fin (n - 1))).filter (0 < ·.val),
            numIrredCharDiv (trivialColSubgroup (n - 1) i F) k (Fintype.card F ^ i.val) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcase := numIrredChar_case1 (F := F) (m + 1) k
  rw [show m + 2 - 1 = m + 1 by omega]
  let i₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  have herase :
      (Finset.univ : Finset (Fin (m + 1))).erase i₀ =
        (Finset.univ : Finset (Fin (m + 1))).filter (0 < ·.val) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, ne_eq,
      Fin.ext_iff, i₀]
    omega
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun i : Fin (m + 1) ↦ numIrredCharDiv (trivialColSubgroup (m + 1) i F) k
      (Fintype.card F ^ i.val))
    (Finset.mem_univ i₀)).symm
  rw [herase] at hsplit
  have hi₀ :
      numIrredCharDiv (trivialColSubgroup (m + 1) i₀ F) k (Fintype.card F ^ i₀.val) =
        numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 1)) F) k := by
    rw [show Fintype.card F ^ i₀.val = 1 by simp [i₀], numIrredCharDiv_one]
    exact numIrredCharOfDegree_congr
      ((MulEquiv.subgroupCongr (trivialColSubgroup_zero_eq_top (Nat.succ_pos m) F)).trans
        Subgroup.topEquiv) k
  have hcard : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
  rw [hcase, hsplit, hi₀, mul_add]
  have harith :
      (Fintype.card F - 1) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 1)) F) k +
        numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 1)) F) k =
      Fintype.card F *
        numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 1)) F) k := by
    rw [← Nat.add_one_mul (Fintype.card F - 1), Nat.sub_add_cancel hcard]
  linarith

/-- For `n ≥ 2`, `N_1(U_n(F)) = |F| * N_1(U_{n - 1}(F))`. -/
theorem numIrredChar_one_succ {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) 1 =
      Fintype.card F *
        numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F) 1 := by
  rw [numIrredChar_case1_split hn 1]
  have hzero :
      (∑ i ∈ (Finset.univ : Finset (Fin (n - 1))).filter (0 < ·.val),
        numIrredCharDiv (trivialColSubgroup (n - 1) i F) 1 (Fintype.card F ^ i.val)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ numIrredCharDiv_of_not_dvd _
      (Nat.not_dvd_of_pos_of_lt Nat.one_pos
        (one_lt_pow₀ Fintype.one_lt_card (Finset.mem_filter.mp hi).2.ne'))
  rw [hzero, mul_zero, add_zero]

/-- For `n ≥ 1`, `N_1(U_n(F)) = |F| ^ (n - 1)`. -/
theorem numIrredChar_one_upperUnitriangularGroup {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) 1 =
      Fintype.card F ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
      let _ : IsMulCommutative (upperUnitriangularGroup (Fin 1) F) :=
        ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
      rw [numIrredCharOfDegree_one_of_isMulCommutative, card_upperUnitriangularGroup 1]
  | succ m _ ih =>
      rw [numIrredChar_one_succ (by omega), Nat.add_sub_cancel, ih, ← pow_succ']
      congr 1; omega

/-- Guarded-division form of `numIrredChar_case1` for an arbitrary denominator `d`. -/
theorem numIrredCharDiv_case1 {F : Type*} [Field F] [Fintype F] (s k d : ℕ) :
    numIrredCharDiv (upperUnitriangularGroup (Fin (s + 1)) F) k d =
      (Fintype.card F - 1) *
          ∑ i : Fin s, numIrredCharDiv (trivialColSubgroup s i F) k (d * Fintype.card F ^ i.val) +
        numIrredCharDiv (upperUnitriangularGroup (Fin s) F) k d := by
  by_cases hd : d ∣ k
  · simp only [numIrredCharDiv_mul_right, hd, ↓reduceIte, numIrredCharDiv_of_dvd _ hd]
    exact numIrredChar_case1 s (k / d)
  · simp [numIrredCharDiv_mul_right, hd, numIrredCharDiv_of_not_dvd _ hd]

/-- Guarded-division form of `numIrredChar_case1_split` for `n ≥ 2` and an arbitrary denominator
`d`. -/
theorem numIrredCharDiv_case1_split {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    (k d : ℕ) :
    numIrredCharDiv (upperUnitriangularGroup (Fin n) F) k d =
      Fintype.card F * numIrredCharDiv (upperUnitriangularGroup (Fin (n - 1)) F) k d +
        (Fintype.card F - 1) *
          ∑ i ∈ (Finset.univ : Finset (Fin (n - 1))).filter (0 < ·.val),
            numIrredCharDiv (trivialColSubgroup (n - 1) i F) k (d * Fintype.card F ^ i.val) := by
  by_cases hd : d ∣ k
  · simp only [numIrredCharDiv_mul_right, hd, ↓reduceIte, numIrredCharDiv_of_dvd _ hd]
    exact numIrredChar_case1_split hn (k / d)
  · simp [numIrredCharDiv_mul_right, hd, numIrredCharDiv_of_not_dvd _ hd]

end CaseOne

end Papers.arxiv_2201_07071
