module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongzhong Xiao, "Monochromatic quotients,
   products and polynomial sums in the rationals", arXiv:2212.09244,
   https://arxiv.org/abs/2212.09244, DOI: https://doi.org/10.1016/j.disc.2023.113795. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.Set.PiecewiseSyndeticSet
public import PaperLib.Combinatorics.Ramsey.Folkman
public import PaperLib.Combinatorics.Ramsey.LeadingTermColoring
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Ramsey Families on $\mathbb{N}_{>0}$ and $\mathbb{Q}$, and Large Subsets of Groups

Foundational definitions, positive/negative benchmarks, open-question bridge, and group-theoretic
large-subset preliminaries from Section 1 and Section 2.1 of Rongzhong Xiao, *Monochromatic
quotients, products and polynomial sums in the rationals* (`arXiv:2212.09244`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_09244.IsNatRamseyFamily`, `Papers.arxiv_2212_09244.IsRatRamseyFamily`,
  `Papers.arxiv_2212_09244.isNatRamseyFamily_iff_pnat`,
  `Papers.arxiv_2212_09244.not_isNatRamseyFamily_shiftThreeFamily`,
  `Papers.arxiv_2212_09244.not_isRatRamseyFamily_shiftOne`,
  `Papers.arxiv_2212_09244.hindmanPairFamily`,
  `Papers.arxiv_2212_09244.isNatRamseyFamily_hindmanPairFamily_iff`.
- `Papers.arxiv_2212_09244.isThickSet_iff_forall_nonempty_finset_mul_singleton`,
  `Papers.arxiv_2212_09244.isSyndeticSet_iff_exists_nonempty_finset_mul_eq_univ`,
  `Papers.arxiv_2212_09244.isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet`,
  `Papers.arxiv_2212_09244.isMulIPrSet_iff_exists_finProd_subset`,
  `Papers.arxiv_2212_09244.isMulIPrStar_iff_forall_inter_nonempty`,
  `Papers.arxiv_2212_09244.isPiecewiseSyndeticSet_or_of_union`,
  `Papers.arxiv_2212_09244.isThickSet_sdiff_finset`,
  `Papers.arxiv_2212_09244.IsMultiplicativelyThickRat`,
  `Papers.arxiv_2212_09244.exists_multiplicative_thick_localization_rat`.

## Source correspondence

- `pattern.tex` (`arXiv:2212.09244`), Section 1 (lines 98–105):
  `IsNatRamseyFamily`, `isNatRamseyFamily_def`, `isNatRamseyFamily_iff`,
  `IsNatRamseyFamily.exists_mono`, `isNatRamseyFamily_iff_pnat`, `isNatRamseyFamily_singleton_id`,
  `shiftThreeFamily`, `shiftThreeFamily_def`, `mem_shiftThreeFamily_iff`,
  `not_isNatRamseyFamily_shiftThreeFamily`, `IsRatRamseyFamily`, `isRatRamseyFamily_def`,
  `isRatRamseyFamily_iff`, `IsRatRamseyFamily.exists_mono`, `isRatRamseyFamily_singleton_id`,
  `shiftOneRatFamily`, `shiftOneRatFamily_def`, `mem_shiftOneRatFamily_iff`,
  `not_isRatRamseyFamily_shiftOne`; Question 1.1: `hindmanPairMap`,
  `hindmanPairMap_injective`, `hindmanPairFamily`, `hindmanPairFamily_def`,
  `mem_hindmanPairFamily_iff`, `isNatRamseyFamily_hindmanPairFamily_iff`.
- Section 2.1 (lines 120–149): Definition 2.1 `(a)–(e)`:
  `isThickSet_iff_forall_nonempty_finset_mul_singleton`,
  `isSyndeticSet_iff_exists_nonempty_finset_mul_eq_univ`,
  `isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet`,
  `isMulIPrSet_iff_exists_finProd_subset`, `isMulIPrStar_iff_forall_inter_nonempty` (built on
  canonical `Set.IsMulIPrSet`, `Set.IsIPrSet`, `Set.IsMulIPrStar`, `Set.IsIPrStar`); Theorem
  2.2: `isPiecewiseSyndeticSet_or_of_union`,
  `exists_isPiecewiseSyndeticSet_inter_fiber`; Proposition 2.3:
  `isThickSet_sdiff_finset`, `isAddPiecewiseSyndeticSet_ne_zero_rat`; line 140 & Lemma 2.4:
  `IsMultiplicativelyThickRat`, `isMultiplicativelyThickRat_def`,
  `isMultiplicativelyThickRat_iff`, `IsMultiplicativelyThickRat.exists_isIPrSet`,
  `exists_multiplicative_thick_localization_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09244

open scoped Pointwise

/-! ### 1. Ramsey Families on $\mathbb{N}_{>0}$ and $\mathbb{Q}$, Benchmarks, and Hindman Pair -/

/-- A finite family `A` of maps `(Fin i → ℕ) → ℤ` is a Ramsey family on positive integers if for
every finite coloring `c` of `ℕ`, there exists a positive integer tuple `x` at which every `f ∈ A`
takes a positive integer value in a single color class. -/
def IsNatRamseyFamily {i : ℕ} (A : Finset ((Fin i → ℕ) → ℤ)) : Prop :=
  ∀ (κ : Type) [Finite κ] (c : ℕ → κ), ∃ (x : Fin i → ℕ) (col : κ),
    (∀ j : Fin i, 0 < x j) ∧ (∀ f ∈ A, 0 < f x) ∧ ∀ f ∈ A, c (f x).toNat = col

/-- Definitional unfolding of `IsNatRamseyFamily`. -/
theorem isNatRamseyFamily_def {i : ℕ} (A : Finset ((Fin i → ℕ) → ℤ)) :
    IsNatRamseyFamily A = (∀ (κ : Type) [Finite κ] (c : ℕ → κ), ∃ (x : Fin i → ℕ) (col : κ),
      (∀ j : Fin i, 0 < x j) ∧ (∀ f ∈ A, 0 < f x) ∧ ∀ f ∈ A, c (f x).toNat = col) := by rfl

/-- Characterization of `IsNatRamseyFamily` via monochromatic positive integer evaluations. -/
@[simp, grind =]
theorem isNatRamseyFamily_iff {i : ℕ} {A : Finset ((Fin i → ℕ) → ℤ)} :
    IsNatRamseyFamily A ↔ ∀ (κ : Type) [Finite κ] (c : ℕ → κ), ∃ (x : Fin i → ℕ) (col : κ),
      (∀ j : Fin i, 0 < x j) ∧ (∀ f ∈ A, 0 < f x) ∧ ∀ f ∈ A, c (f x).toNat = col := by rfl

/-- Universe-polymorphic elimination for `IsNatRamseyFamily` against arbitrary finite palettes. -/
theorem IsNatRamseyFamily.exists_mono {i : ℕ} {A : Finset ((Fin i → ℕ) → ℤ)}
    (hA : IsNatRamseyFamily A) {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ (x : Fin i → ℕ) (col : κ),
      (∀ j : Fin i, 0 < x j) ∧ (∀ f ∈ A, 0 < f x) ∧ ∀ f ∈ A, c (f x).toNat = col := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨x, col₀, hx, hfpos, hmono⟩ := isNatRamseyFamily_iff.mp hA (Fin n) (e ∘ c)
  exact ⟨x, e.symm col₀, hx, hfpos, fun f hf ↦ by simpa using congrArg e.symm (hmono f hf)⟩

/-- Equivalence of `IsNatRamseyFamily` with finite colorings `c : ℕ+ → κ` and `x : Fin i → ℕ+`. -/
theorem isNatRamseyFamily_iff_pnat {i : ℕ} {A : Finset ((Fin i → ℕ) → ℤ)} :
    IsNatRamseyFamily A ↔ ∀ (κ : Type) [Finite κ] (c : ℕ+ → κ),
      ∃ (x : Fin i → ℕ+) (col : κ), ∀ f ∈ A, ∃ hf : 0 < f (fun j ↦ (x j : ℕ)),
        c ⟨(f (fun j ↦ (x j : ℕ))).toNat, Int.lt_toNat.mpr hf⟩ = col := by
  rw [isNatRamseyFamily_iff]
  refine ⟨fun hA κ _ c ↦ ?_, fun h κ _ c ↦ ?_⟩
  · let c' : ℕ → κ := fun n ↦ if hn : 0 < n then c ⟨n, hn⟩ else c 1
    obtain ⟨x, col, hx, hfpos, hmono⟩ := hA κ c'
    refine ⟨fun j ↦ ⟨x j, hx j⟩, col, fun f hfA ↦ ⟨hfpos f hfA, ?_⟩⟩
    have hm := hmono f hfA; dsimp only [c'] at hm; split_ifs at hm with hn
    · exact hm
    · exact absurd (Int.lt_toNat.mpr (hfpos f hfA)) hn
  · obtain ⟨x, col, hmono⟩ := h κ (fun n : ℕ+ ↦ c (n : ℕ))
    exact ⟨fun j ↦ (x j : ℕ), col, fun j ↦ (x j).2,
      fun f hfA ↦ (hmono f hfA).1, fun f hfA ↦ (hmono f hfA).2⟩

/-- The singleton projection `{x ↦ x 0}` is a Ramsey family on positive integers. -/
theorem isNatRamseyFamily_singleton_id :
    IsNatRamseyFamily ({fun x : Fin 1 → ℕ ↦ (x 0 : ℤ)} : Finset ((Fin 1 → ℕ) → ℤ)) := by
  rw [isNatRamseyFamily_iff]; intro κ _ c
  refine ⟨fun _ ↦ 1, c 1, fun _ ↦ Nat.one_pos, ?_, ?_⟩ <;>
    (intro f hf; rw [Finset.mem_singleton.mp hf]; simp)

/-- The 2-element translation family `{x ↦ x, x ↦ x + 3}` on positive integers. -/
def shiftThreeFamily : Finset ((Fin 1 → ℕ) → ℤ) :=
  Finset.cons (fun x ↦ (x 0 : ℤ)) {fun x ↦ (x 0 : ℤ) + 3}
    (fun h ↦ absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide))

/-- Definitional unfolding of `shiftThreeFamily`. -/
theorem shiftThreeFamily_def : shiftThreeFamily =
    Finset.cons (fun x ↦ (x 0 : ℤ)) {fun x ↦ (x 0 : ℤ) + 3}
      (fun h ↦ absurd (congrFun (Finset.mem_singleton.mp h) 0) (by decide)) := by rfl

/-- Membership characterization for `shiftThreeFamily`. -/
@[simp, grind =]
theorem mem_shiftThreeFamily_iff {f : (Fin 1 → ℕ) → ℤ} :
    f ∈ shiftThreeFamily ↔ f = (fun x ↦ (x 0 : ℤ)) ∨ f = (fun x ↦ (x 0 : ℤ) + 3) := by
  simp [shiftThreeFamily_def]

/-- The family `{x ↦ x, x ↦ x + 3}` is not a Ramsey family on positive integers. -/
theorem not_isNatRamseyFamily_shiftThreeFamily : ¬ IsNatRamseyFamily shiftThreeFamily := by
  intro h
  let c : ℕ → Fin 2 := fun n ↦ ⟨((n - 1) / 3) % 2, by omega⟩
  obtain ⟨x, col, hx, _, hmono⟩ := isNatRamseyFamily_iff.mp h (Fin 2) c
  have hx0 : 0 < x 0 := hx 0
  have hc0 : c ((x 0 : ℤ)).toNat = col := hmono (fun y ↦ (y 0 : ℤ)) (by simp)
  have hc3 : c ((x 0 : ℤ) + 3).toNat = col := hmono (fun y ↦ (y 0 : ℤ) + 3) (by simp)
  have heq : (c ((x 0 : ℤ)).toNat : ℕ) = (c ((x 0 : ℤ) + 3).toNat : ℕ) := by rw [hc0, hc3]
  have hcast : ((x 0 : ℤ) + 3).toNat = x 0 + 3 := by omega
  simp only [c, Int.toNat_natCast, hcast] at heq; omega

/-- A finite family `A` of maps `(Fin i → ℚ) → ℚ` is a Ramsey family on the rationals if for
every finite coloring `c` of `ℚ`, there exists a tuple `x` of nonzero rationals at which `A` is
monochromatic. -/
def IsRatRamseyFamily {i : ℕ} (A : Finset ((Fin i → ℚ) → ℚ)) : Prop :=
  ∀ (κ : Type) [Finite κ] (c : ℚ → κ),
    ∃ (x : Fin i → ℚ) (col : κ), (∀ j : Fin i, x j ≠ 0) ∧ ∀ f ∈ A, c (f x) = col

/-- Definitional unfolding of `IsRatRamseyFamily`. -/
theorem isRatRamseyFamily_def {i : ℕ} (A : Finset ((Fin i → ℚ) → ℚ)) :
    IsRatRamseyFamily A = (∀ (κ : Type) [Finite κ] (c : ℚ → κ),
      ∃ (x : Fin i → ℚ) (col : κ), (∀ j : Fin i, x j ≠ 0) ∧ ∀ f ∈ A, c (f x) = col) := by rfl

/-- Characterization of `IsRatRamseyFamily` via nonzero rational witnesses. -/
@[simp, grind =]
theorem isRatRamseyFamily_iff {i : ℕ} {A : Finset ((Fin i → ℚ) → ℚ)} :
    IsRatRamseyFamily A ↔ ∀ (κ : Type) [Finite κ] (c : ℚ → κ),
      ∃ (x : Fin i → ℚ) (col : κ), (∀ j : Fin i, x j ≠ 0) ∧ ∀ f ∈ A, c (f x) = col := by rfl

/-- Universe-polymorphic elimination for `IsRatRamseyFamily` against arbitrary finite palettes. -/
theorem IsRatRamseyFamily.exists_mono {i : ℕ} {A : Finset ((Fin i → ℚ) → ℚ)}
    (hA : IsRatRamseyFamily A) {κ : Type*} [Finite κ] (c : ℚ → κ) :
    ∃ (x : Fin i → ℚ) (col : κ), (∀ j : Fin i, x j ≠ 0) ∧ ∀ f ∈ A, c (f x) = col := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨x, col₀, hx, hmono⟩ := isRatRamseyFamily_iff.mp hA (Fin n) (e ∘ c)
  exact ⟨x, e.symm col₀, hx, fun f hf ↦ by simpa using congrArg e.symm (hmono f hf)⟩

/-- The singleton projection `{x ↦ x 0}` is a Ramsey family on `ℚ`. -/
theorem isRatRamseyFamily_singleton_id :
    IsRatRamseyFamily ({fun x : Fin 1 → ℚ ↦ x 0} : Finset ((Fin 1 → ℚ) → ℚ)) := by
  rw [isRatRamseyFamily_iff]; intro κ _ c
  exact ⟨fun _ ↦ 1, c 1, fun _ ↦ one_ne_zero, fun f hf ↦ by rw [Finset.mem_singleton.mp hf]⟩

/-- The 2-element unit-shift family `{x ↦ x, x ↦ x + 1}` on `ℚ`. -/
def shiftOneRatFamily : Finset ((Fin 1 → ℚ) → ℚ) :=
  Finset.cons (fun x ↦ x 0) {fun x ↦ x 0 + 1} (fun h ↦
    zero_ne_one ((congrFun (Finset.mem_singleton.mp h) (fun _ ↦ 0)).trans (zero_add 1)))

/-- Definitional unfolding of `shiftOneRatFamily`. -/
theorem shiftOneRatFamily_def : shiftOneRatFamily =
    Finset.cons (fun x ↦ x 0) {fun x ↦ x 0 + 1} (fun h ↦
      zero_ne_one ((congrFun (Finset.mem_singleton.mp h) (fun _ ↦ 0)).trans (zero_add 1))) := by
  rfl

/-- Membership characterization for `shiftOneRatFamily`. -/
@[simp, grind =]
theorem mem_shiftOneRatFamily_iff {f : (Fin 1 → ℚ) → ℚ} :
    f ∈ shiftOneRatFamily ↔ f = (fun x ↦ x 0) ∨ f = (fun x ↦ x 0 + 1) := by
  simp [shiftOneRatFamily_def]

/-- The unit-shift family `{x ↦ x, x ↦ x + 1}` is not a Ramsey family on `ℚ`, witnessed by
`Combinatorics.floorParityColoring`. -/
theorem not_isRatRamseyFamily_shiftOne : ¬ IsRatRamseyFamily shiftOneRatFamily := by
  intro h
  obtain ⟨x, col, _, hmono⟩ :=
    isRatRamseyFamily_iff.mp h (Fin 2) Combinatorics.floorParityColoring
  have hc0 := hmono (fun y ↦ y 0) (by simp)
  have hc1 := hmono (fun y ↦ y 0 + 1) (by simp)
  have heq : (Combinatorics.floorParityColoring (x 0) : ℕ) =
      (Combinatorics.floorParityColoring (x 0 + 1) : ℕ) := by rw [hc0, hc1]
  rw [Combinatorics.floorParityColoring_apply, Combinatorics.floorParityColoring_apply,
    Int.floor_add_one] at heq; omega

/-- Enumeration of the four maps `(x, y) ↦ x`, `y`, `x * y`, `x + y` in Hindman's pair family. -/
def hindmanPairMap : Fin 4 → (Fin 2 → ℕ) → ℤ
  | ⟨0, _⟩ => fun x ↦ (x 0 : ℤ)
  | ⟨1, _⟩ => fun x ↦ (x 1 : ℤ)
  | ⟨2, _⟩ => fun x ↦ (x 0 : ℤ) * (x 1 : ℤ)
  | ⟨3, _⟩ => fun x ↦ (x 0 : ℤ) + (x 1 : ℤ)

/-- Injectivity of `hindmanPairMap`. -/
theorem hindmanPairMap_injective : Function.Injective hindmanPairMap := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  have h1 := congrFun h (fun k ↦ if k = 0 then 1 else 2)
  have h2 := congrFun h (fun _ ↦ 2)
  interval_cases i <;> interval_cases j <;> simp_all [hindmanPairMap]

/-- The 4-element Hindman pair sum-product family on positive integers. -/
def hindmanPairFamily : Finset ((Fin 2 → ℕ) → ℤ) :=
  Finset.univ.map ⟨hindmanPairMap, hindmanPairMap_injective⟩

/-- Definitional unfolding of `hindmanPairFamily`. -/
theorem hindmanPairFamily_def :
    hindmanPairFamily = Finset.univ.map ⟨hindmanPairMap, hindmanPairMap_injective⟩ := by rfl

/-- Membership characterization for `hindmanPairFamily`. -/
@[simp, grind =]
theorem mem_hindmanPairFamily_iff {f : (Fin 2 → ℕ) → ℤ} :
    f ∈ hindmanPairFamily ↔
      f = (fun x ↦ (x 0 : ℤ)) ∨ f = (fun x ↦ (x 1 : ℤ)) ∨
        f = (fun x ↦ (x 0 : ℤ) * (x 1 : ℤ)) ∨ f = (fun x ↦ (x 0 : ℤ) + (x 1 : ℤ)) := by
  simp only [hindmanPairFamily_def, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and, Fin.exists_fin_succ, Fin.isValue]
  simp [hindmanPairMap, eq_comm]

/-- `hindmanPairFamily` is a Ramsey family on positive integers if and only if
`Combinatorics.HindmanPairSumProdConjecture` holds. -/
theorem isNatRamseyFamily_hindmanPairFamily_iff :
    IsNatRamseyFamily hindmanPairFamily ↔ Combinatorics.HindmanPairSumProdConjecture := by
  rw [isNatRamseyFamily_iff, Combinatorics.hindmanPairSumProdConjecture_def]
  refine ⟨fun h κ _ c ↦ ?_, fun h κ _ c ↦ ?_⟩
  · obtain ⟨z, col, hz, _, hmono⟩ := h κ c
    refine ⟨col, z 0, z 1, hz 0, hz 1,
      by simpa using hmono (fun x ↦ (x 0 : ℤ)) (by simp),
      by simpa using hmono (fun x ↦ (x 1 : ℤ)) (by simp), ?_, ?_⟩
    · have hadd := hmono (fun x ↦ (x 0 : ℤ) + (x 1 : ℤ)) (by simp)
      rwa [← Int.natCast_add, Int.toNat_natCast] at hadd
    · have hmul := hmono (fun x ↦ (x 0 : ℤ) * (x 1 : ℤ)) (by simp)
      rwa [← Int.natCast_mul, Int.toNat_natCast] at hmul
  · obtain ⟨col, a, b, ha, hb, hca, hcb, hcab, hcmul⟩ := h κ c
    let z : Fin 2 → ℕ := fun j ↦ if j = 0 then a else b
    have hz0 : z 0 = a := rfl
    have hz1 : z 1 = b := rfl
    refine ⟨z, col, fun j ↦ by dsimp only [z]; split_ifs <;> assumption, ?_, ?_⟩
    · intro f hf
      rcases mem_hindmanPairFamily_iff.mp hf with rfl | rfl | rfl | rfl <;>
        [exact Int.natCast_pos.mpr ha; exact Int.natCast_pos.mpr hb;
         exact mul_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb);
         exact add_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb)]
    · intro f hf
      rcases mem_hindmanPairFamily_iff.mp hf with rfl | rfl | rfl | rfl
      · simpa [hz0] using hca
      · simpa [hz1] using hcb
      · dsimp only; rwa [hz0, hz1, ← Int.natCast_mul, Int.toNat_natCast]
      · dsimp only; rwa [hz0, hz1, ← Int.natCast_add, Int.toNat_natCast]

/-! ### 2. Large Subsets of Groups, Cofinite Stability, and Localization on $\mathbb{Q}^\times$ -/

/-- A subset `A` of a group `G` is thick iff every nonempty finite `F ⊆ G` has `F * {x} ⊆ A`. -/
@[to_additive isAddThickSet_iff_forall_nonempty_finset_add_singleton
  /-- A subset `A ⊆ G` is additively thick iff every finite `F ≠ ∅` has `F + {x} ⊆ A`. -/]
theorem isThickSet_iff_forall_nonempty_finset_mul_singleton {G : Type*} [Group G] {A : Set G} :
    Set.IsThickSet A ↔ ∀ F : Finset G, F.Nonempty → ∃ x : G, (F : Set G) * {x} ⊆ A :=
  Set.isThickSet_iff_forall_nonempty_finset_mul_singleton_subset

/-- A subset `A` of a group `G` is syndetic iff `F * A = Set.univ` for a nonempty finite `F`. -/
@[to_additive isAddSyndeticSet_iff_exists_nonempty_finset_add_eq_univ
  /-- A subset `A ⊆ G` is additively syndetic iff `F + A = Set.univ` for some `F ≠ ∅`. -/]
theorem isSyndeticSet_iff_exists_nonempty_finset_mul_eq_univ {G : Type*} [Group G] {A : Set G} :
    Set.IsSyndeticSet A ↔ ∃ F : Finset G, F.Nonempty ∧ (F : Set G) * A = Set.univ :=
  Set.isSyndeticSet_iff_exists_nonempty_finset_mul_eq_univ

/-- A subset `A ⊆ G` is piecewise syndetic iff `F * A` is thick for a nonempty finite `F ⊆ G`. -/
@[to_additive isAddPiecewiseSyndeticSet_iff_exists_nonempty_finset_add_isAddThickSet
  /-- A subset `A ⊆ G` is additively piecewise syndetic iff `F + A` is thick for some `F ≠ ∅`. -/]
theorem isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet {G : Type*} [Group G]
    {A : Set G} : Set.IsPiecewiseSyndeticSet A ↔
      ∃ F : Finset G, F.Nonempty ∧ Set.IsThickSet ((F : Set G) * A) :=
  Set.isPiecewiseSyndeticSet_iff_exists_nonempty_finset_mul_isThickSet

/-- A subset `A ⊆ G` is $\mathrm{IP}_r$ iff it contains all nonempty subproducts of `s`. -/
@[to_additive isIPrSet_iff_exists_finSum_subset
  /-- A subset `A ⊆ G` is additive $\mathrm{IP}_r$ iff it contains all nonempty subsums of `s`. -/]
theorem isMulIPrSet_iff_exists_finProd_subset {G : Type*} [CommMonoid G] {r : ℕ} {A : Set G} :
    Set.IsMulIPrSet r A ↔
      ∃ s : Fin r → G, {g : G | ∃ α : Finset (Fin r), α.Nonempty ∧ (∏ i ∈ α, s i) = g} ⊆ A := by
  rw [Set.isMulIPrSet_iff_exists_finsetProd]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, fun _ ⟨α, hα, h⟩ ↦ h ▸ hs α hα⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, fun α hα ↦ hs ⟨α, hα, rfl⟩⟩⟩

/-- A subset `A ⊆ G` is $\mathrm{IP}_r^*$ iff it meets every $\mathrm{IP}_r$ subset of `G`. -/
@[to_additive isIPrStar_iff_forall_inter_nonempty
  /-- A subset `A ⊆ G` is additive $\mathrm{IP}_r^*$ iff it meets all additive $\mathrm{IP}_r$. -/]
theorem isMulIPrStar_iff_forall_inter_nonempty {G : Type*} [Semigroup G] {r : ℕ} {A : Set G} :
    Set.IsMulIPrStar r A ↔ ∀ B : Set G, Set.IsMulIPrSet r B → (A ∩ B).Nonempty :=
  Set.isMulIPrStar_iff

/-- Partition regularity of piecewise syndetic subsets under binary union in a group. -/
@[to_additive isAddPiecewiseSyndeticSet_or_of_union
  /-- Partition regularity of additively piecewise syndetic subsets under binary union. -/]
theorem isPiecewiseSyndeticSet_or_of_union {G : Type*} [Group G] {A B : Set G}
    (h : Set.IsPiecewiseSyndeticSet (A ∪ B)) :
    Set.IsPiecewiseSyndeticSet A ∨ Set.IsPiecewiseSyndeticSet B := h.of_union

/-- Every finite coloring of a piecewise syndetic `S ⊆ G` admits a piecewise syndetic fiber. -/
@[to_additive exists_isAddPiecewiseSyndeticSet_inter_fiber
  /-- Every finite coloring of an additively piecewise syndetic `S ⊆ G` has a large fiber. -/]
theorem exists_isPiecewiseSyndeticSet_inter_fiber {G κ : Type*} [Group G]
    {S : Set G} (hS : Set.IsPiecewiseSyndeticSet S) [Finite κ] (c : G → κ) :
    ∃ col : κ, Set.IsPiecewiseSyndeticSet {x ∈ S | c x = col} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hcover : (⋃ i ∈ (Finset.univ : Finset (Fin n)), {x ∈ S | e (c x) = i}) = S :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ _ hx ↦ hx.1)
      (fun x hxS ↦ Set.mem_iUnion₂.mpr ⟨e (c x), Finset.mem_univ _, hxS, rfl⟩)
  obtain ⟨i, _, hi⟩ := (hcover.symm ▸ hS).biUnion_finset
  exact ⟨e.symm i, hi.mono fun x hx ↦ ⟨hx.1, by simpa using congrArg e.symm hx.2⟩⟩

@[to_additive]
private lemma finite_setOf_mul_singleton_inter_nonempty {G : Type*} [Group G] (H F : Finset G) :
    {x : G | (((H : Set G) * {x}) ∩ (F : Set G)).Nonempty}.Finite := by
  classical
  refine ((H ×ˢ F).image fun p ↦ p.1⁻¹ * p.2).finite_toSet.subset fun x hx ↦ ?_
  rcases hx with ⟨_, ⟨h, hhH, z, hz, rfl⟩, hmemF⟩
  rw [Set.mem_singleton_iff.mp hz] at hmemF
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(h, h * x), Finset.mem_product.mpr ⟨hhH, Finset.mem_coe.mp hmemF⟩, inv_mul_cancel_left h x⟩)

@[to_additive isAddThickSet_setOf_add_singleton_subset]
private lemma isThickSet_setOf_mul_singleton_subset {G : Type*} [Group G] {A : Set G}
    (hA : Set.IsThickSet A) (H : Finset G) :
    Set.IsThickSet {x : G | (H : Set G) * {x} ⊆ A} := by
  classical
  rw [Set.isThickSet_iff]; intro K
  obtain ⟨y, hy⟩ := Set.isThickSet_iff.mp hA ((H ×ˢ K).image fun p ↦ p.1 * p.2)
  refine ⟨y, fun k hkK u hu ↦ ?_⟩
  rcases Set.mem_mul.mp hu with ⟨h, hhH, z, hz, rfl⟩
  rw [Set.mem_singleton_iff.mp hz, ← mul_assoc]
  exact hy (h * k) (Finset.mem_image.mpr ⟨(h, k), Finset.mem_product.mpr ⟨hhH, hkK⟩, rfl⟩)

/-- Removing a finite subset `F` from a thick subset `A` of an infinite group stays thick. -/
@[to_additive isAddThickSet_sdiff_finset
  /-- Removing a finite `F` from an additively thick `A` in an infinite group stays thick. -/]
theorem isThickSet_sdiff_finset {G : Type*} [Group G] [Infinite G] {A : Set G}
    (hA : Set.IsThickSet A) (F : Finset G) : Set.IsThickSet (A \ (F : Set G)) := by
  rw [isThickSet_iff_forall_nonempty_finset_mul_singleton]; intro H _
  obtain ⟨x, hxA, hxF⟩ := ((isThickSet_setOf_mul_singleton_subset hA H).infinite.sdiff
    (finite_setOf_mul_singleton_inter_nonempty H F)).nonempty
  exact ⟨x, fun y hy ↦ ⟨hxA hy, fun hyF ↦ hxF ⟨y, hy, hyF⟩⟩⟩

/-- The set `{q : ℚ | q ≠ 0}` of nonzero rationals is additively piecewise syndetic in `ℚ`. -/
theorem isAddPiecewiseSyndeticSet_ne_zero_rat :
    Set.IsAddPiecewiseSyndeticSet {q : ℚ | q ≠ 0} := by
  have heq : {q : ℚ | q ≠ 0} = (Set.univ : Set ℚ) \ (({0} : Finset ℚ) : Set ℚ) := by
    ext q; simp
  exact heq ▸ Set.isAddPiecewiseSyndeticSet_univ.sdiff_finset {0}

/-- A subset `U ⊆ ℚ` is multiplicatively thick if its preimage in `ℚˣ` is thick. -/
def IsMultiplicativelyThickRat (U : Set ℚ) : Prop := Set.IsThickSet (((↑) : ℚˣ → ℚ) ⁻¹' U)

/-- Definitional unfolding of `IsMultiplicativelyThickRat`. -/
theorem isMultiplicativelyThickRat_def (U : Set ℚ) :
    IsMultiplicativelyThickRat U = Set.IsThickSet (((↑) : ℚˣ → ℚ) ⁻¹' U) := by rfl

/-- Characterization of `IsMultiplicativelyThickRat` via the unit preimage in `ℚˣ`. -/
@[simp, grind =]
theorem isMultiplicativelyThickRat_iff {U : Set ℚ} :
    IsMultiplicativelyThickRat U ↔ Set.IsThickSet (((↑) : ℚˣ → ℚ) ⁻¹' U) := by rfl

/-- Every multiplicatively thick subset `U ⊆ ℚ` contains an additive $\mathrm{IP}_r$ subset of
nonzero rationals `S ⊆ U \ {0}` for every `r : ℕ`. -/
theorem IsMultiplicativelyThickRat.exists_isIPrSet {U : Set ℚ}
    (hU : IsMultiplicativelyThickRat U) (r : ℕ) :
    ∃ S : Set ℚ, Set.IsIPrSet r S ∧ S ⊆ U \ {0} :=
  ⟨((↑) : ℚˣ → ℚ) '' (((↑) : ℚˣ → ℚ) ⁻¹' U),
    (isMultiplicativelyThickRat_iff.mp hU).isIPrSet_units_coe r,
    by rintro _ ⟨u, huU, rfl⟩; exact ⟨huU, u.ne_zero⟩⟩

/-- Finite-cover multiplicatively thick localization on `ℚ \ {0}`: for any finite cover
`⋃ i : Fin n, C i = {q : ℚ | q ≠ 0}`, there exist `k ≥ 1`, `Y : Fin k → Finset (Fin n)`, and a
nonempty finite `F ⊆ ℚ \ {0}` such that each `⋃ m ∈ Y l, C m` is multiplicatively thick and every
nonzero `x : ℚ` belongs to `F * C m` for all `m ∈ Y l` for some `l : Fin k`. -/
theorem exists_multiplicative_thick_localization_rat {n : ℕ} (C : Fin n → Set ℚ)
    (hcover : (⋃ i : Fin n, C i) = {q : ℚ | q ≠ 0}) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (Y : Fin k → Finset (Fin n)) (F : Finset ℚ),
      F.Nonempty ∧ (∀ f ∈ F, f ≠ 0) ∧
      (∀ l : Fin k, IsMultiplicativelyThickRat (⋃ m ∈ Y l, C m)) ∧
      (∀ x : ℚ, x ≠ 0 → ∃ l : Fin k, ∀ m ∈ Y l, x ∈ (F : Set ℚ) * C m) := by
  classical
  let Cᵤ : Fin n → Set ℚˣ := fun i ↦ ((↑) : ℚˣ → ℚ) ⁻¹' C i
  have hcoverᵤ : (⋃ i : Fin n, Cᵤ i) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, Cᵤ]
    exact Set.mem_iUnion.mp (hcover.symm ▸ u.ne_zero)
  obtain ⟨k, hk, Y, Fᵤ, hFᵤ_ne, hthick, hloc⟩ :=
    Set.exists_thick_syndetic_localization Cᵤ hcoverᵤ
  let F : Finset ℚ := Fᵤ.image ((↑) : ℚˣ → ℚ)
  have hF0 : ∀ f ∈ F, f ≠ 0 := by
    rintro _ hf; rcases Finset.mem_image.mp hf with ⟨u, _, rfl⟩; exact u.ne_zero
  refine ⟨k, hk, Y, F, hFᵤ_ne.image ((↑) : ℚˣ → ℚ), hF0, fun l ↦ ?_, fun x hx0 ↦ ?_⟩
  · rw [isMultiplicativelyThickRat_iff, Set.preimage_iUnion₂]; exact hthick l
  · obtain ⟨l, hl⟩ := hloc (Units.mk0 x hx0)
    refine ⟨l, fun m hm ↦ ?_⟩
    rcases Set.mem_mul.mp (hl m hm) with ⟨u, huFᵤ, c, hcCᵤ, hprod⟩
    exact ⟨(u : ℚ), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, Finset.mem_coe.mp huFᵤ, rfl⟩),
      (c : ℚ), hcCᵤ, by simpa using congrArg ((↑) : ℚˣ → ℚ) hprod⟩

end Papers.arxiv_2212_09244
