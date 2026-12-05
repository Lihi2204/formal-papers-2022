module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sławomir Solecki, "Finite Ramsey Theory
   through Category Theory", arXiv:2205.10446, https://arxiv.org/abs/2205.10446. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

/-!
# Categorical Framework for Finite Ramsey Theory

This module formalizes the foundational categorical framework for finite Ramsey theory from
Sławomir Solecki, *Finite Ramsey theory through category theory* (`arXiv:2205.10446v1`), proved
under standard Lean axioms over universe-polymorphic `CategoryTheory.Category` and
`CategoryTheory.Functor` (where `f ≫ g` corresponds to `g · f` and `γ ⋙ δ` to `δ ∘ γ`):

1. **Integer and natural-number intervals** (`[m, n]` and `[n] = [1, n]`), as `Set ℤ` and
   `Finset ℤ` carriers (`intInterval`, `natInterval`, `finsetIntInterval`, `finsetNatInterval`).
2. **Ramsey property and Ramsey degrees**: `HasRamseyProperty`, `IsRamseyCategory`,
   `HasRamseyDegreeBound` (and equivalence to arbitrary finite-range colorings), `ramseyDegreePair`
   (`rd(a, b)`), `ramseyDegree` (`rd(a)`), `HasFiniteRamseyDegrees`, `rd(a) = 1` characterization,
   and `rd(a, b) ≤ |hom(a, b)|`.
3. **Condition (P) and frank functors**: `functorHomImage`, `FulfillsPAtPair`, `FulfillsPAt`,
   `FulfillsP`, family and set-of-functors bounds on Ramsey degrees, `IsFrank`, identity and
   composition closure, hom-set surjectivity lifting, and `fulfillsP_id`.
4. **Composition and endofunctor semigroups**: lifting of condition (P) along frank functors
   (`FulfillsPAtPair.exists_lift_of_isFrank`), preservation of (P) under `γ ⋙ δ`, targeted
   composition variant `FulfillsPAtPair.comp_of_frank_at_target`, `endofunctorSemigroup` (`⟨Δ⟩`),
   and semigroup bounds on Ramsey degrees.
5. **Cross-relatedness, modeling, and R-modeling**: `IsCrossRelatedBy`, `IsCrossRelated`,
   `isCrossRelatedBy_of_eq_imp`, `IsModeledBy`, transfer of (P) along modeling, `IsRModeledBy`, and
   monotonicity of `ramseyDegreePair` under R-modeling.

## Main declarations

- `Papers.«arxiv-2205.10446».intInterval`, `Papers.«arxiv-2205.10446».natInterval`,
  `Papers.«arxiv-2205.10446».finsetIntInterval`, `Papers.«arxiv-2205.10446».finsetNatInterval`
- `Papers.«arxiv-2205.10446».HasRamseyProperty`, `Papers.«arxiv-2205.10446».IsRamseyCategory`,
  `Papers.«arxiv-2205.10446».HasRamseyDegreeBound`, `Papers.«arxiv-2205.10446».ramseyDegreePair`,
  `Papers.«arxiv-2205.10446».ramseyDegree`, `Papers.«arxiv-2205.10446».HasFiniteRamseyDegrees`,
  `Papers.«arxiv-2205.10446».hasRamseyProperty_iff_ramseyDegree_eq_one`
- `Papers.«arxiv-2205.10446».functorHomImage`, `Papers.«arxiv-2205.10446».FulfillsPAtPair`,
  `Papers.«arxiv-2205.10446».FulfillsPAt`, `Papers.«arxiv-2205.10446».FulfillsP`,
  `Papers.«arxiv-2205.10446».IsFrank`, `Papers.«arxiv-2205.10446».fulfillsP_id`
- `Papers.«arxiv-2205.10446».FulfillsPAtPair.exists_lift_of_isFrank`,
  `Papers.«arxiv-2205.10446».FulfillsPAtPair.comp_of_isFrank`,
  `Papers.«arxiv-2205.10446».FulfillsPAtPair.comp_of_frank_at_target`,
  `Papers.«arxiv-2205.10446».endofunctorSemigroup`,
  `Papers.«arxiv-2205.10446».ramseyDegreePair_le_sInf_semigroup`,
  `Papers.«arxiv-2205.10446».ramseyDegree_le_iSup_sInf_semigroup`
- `Papers.«arxiv-2205.10446».IsCrossRelatedBy`, `Papers.«arxiv-2205.10446».IsCrossRelated`,
  `Papers.«arxiv-2205.10446».IsModeledBy`,
  `Papers.«arxiv-2205.10446».FulfillsPAtPair.of_isModeledBy`,
  `Papers.«arxiv-2205.10446».IsRModeledBy`,
  `Papers.«arxiv-2205.10446».ramseyDegreePair_le_of_isRModeledBy`

## Source correspondence

- Section 1 (`main.tex:109–140, 193–201, 248`), `\label{E:rdt}`, `\label{E:rdo}`:
  `intInterval`, `natInterval`, `finsetIntInterval`, `finsetNatInterval`, `HasRamseyProperty`,
  `IsRamseyCategory`, `HasRamseyDegreeBound`, `hasRamseyDegreeBound_iff_forall_finite_range`,
  `ramseyDegreePair`, `ramseyDegree`, `HasFiniteRamseyDegrees`,
  `hasRamseyProperty_iff_ramseyDegree_eq_one`, `ramseyDegreePair_le_hom_encard`.
- Section 2.1, Definition 1 (`\label{D:defp}`) & Proposition 2 (`\label{P:bas}`):
  `FulfillsPAtPair`, `FulfillsPAt`, `FulfillsP`, `ramseyDegreePair_le_iInf`,
  `ramseyDegree_le_iSup_iInf`, `ramseyDegreePair_le_sInf`, `ramseyDegree_le_iSup_sInf`.
- Section 2.2, Definition 3 & Lemma 4 (`\label{L:trz}`), Section 2.4 Example 1:
  `IsFrank`, `isFrank_iff_functorHomImage_eq_univ`, `isFrank_id`, `IsFrank.comp`,
  `IsFrank.exists_lift_hom`, `IsFrank.finite_hom`, `fulfillsP_id`.
- Section 3.1, Theorem 6 (`\label{T:semig}`), Claim (`\label{E:tro}`) & Corollary 7
  (`\label{C:pest}`): `FulfillsPAtPair.exists_lift_of_isFrank`,
  `FulfillsPAtPair.comp_of_isFrank`, `FulfillsPAt.comp_of_isFrank`, `FulfillsP.comp_of_isFrank`,
  `FulfillsPAtPair.comp_of_frank_at_target`, `endofunctorSemigroup`,
  `ramseyDegreePair_le_sInf_semigroup`, `ramseyDegree_le_iSup_sInf_semigroup`.
- Section 3.3, Definitions 11, 12 (`\label{E:crtr}`) & 14, Eq. `\label{E:subs}`, Theorem 13
  (`\label{T:mod}`) & Proposition 15:
  `IsCrossRelatedBy`, `IsCrossRelated`, `isCrossRelatedBy_of_eq_imp`, `isCrossRelatedBy_iff_eq_imp`,
  `IsModeledBy`, `FulfillsPAtPair.of_isModeledBy`, `IsRModeledBy`,
  `ramseyDegreePair_le_of_isRModeledBy`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10446

open CategoryTheory

universe w u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-! ### 1. Standing Interval Conventions -/

section Intervals

/-- The closed integer interval `[m, n] = {i ∈ ℤ | m ≤ i ≤ n}` as a set of integers. -/
def intInterval (m n : ℤ) : Set ℤ := Set.Icc m n

lemma intInterval_def (m n : ℤ) : intInterval m n = Set.Icc m n := rfl

@[simp, grind =]
lemma mem_intInterval {m n i : ℤ} : i ∈ intInterval m n ↔ m ≤ i ∧ i ≤ n := Set.mem_Icc

@[simp]
lemma intInterval_eq_empty_iff {m n : ℤ} : intInterval m n = ∅ ↔ n < m := by
  rw [intInterval, Set.Icc_eq_empty_iff, not_le]

@[simp]
lemma intInterval_nonempty_iff {m n : ℤ} : (intInterval m n).Nonempty ↔ m ≤ n := Set.nonempty_Icc

/-- The closed integer interval `[1, n] = {i ∈ ℤ | 1 ≤ i ≤ n}` for `n : ℕ` as a set of integers. -/
def natInterval (n : ℕ) : Set ℤ := Set.Icc 1 (n : ℤ)

lemma natInterval_def (n : ℕ) : natInterval n = Set.Icc 1 (n : ℤ) := rfl

lemma natInterval_eq_intInterval (n : ℕ) : natInterval n = intInterval 1 (n : ℤ) := rfl

@[simp, grind =]
lemma mem_natInterval {n : ℕ} {i : ℤ} : i ∈ natInterval n ↔ 1 ≤ i ∧ i ≤ (n : ℤ) := Set.mem_Icc

@[simp, grind =]
lemma natInterval_zero : natInterval 0 = ∅ := by simp [natInterval]

@[simp]
lemma natInterval_eq_empty_iff {n : ℕ} : natInterval n = ∅ ↔ n = 0 := by
  rw [natInterval, Set.Icc_eq_empty_iff]; omega

@[simp]
lemma natInterval_nonempty_iff {n : ℕ} : (natInterval n).Nonempty ↔ 1 ≤ n := by
  rw [natInterval, Set.nonempty_Icc]; omega

/-- The closed integer interval `[m, n] = {i ∈ ℤ | m ≤ i ≤ n}` as a `Finset ℤ`. -/
def finsetIntInterval (m n : ℤ) : Finset ℤ := Finset.Icc m n

lemma finsetIntInterval_def (m n : ℤ) : finsetIntInterval m n = Finset.Icc m n := rfl

@[simp, grind =]
lemma mem_finsetIntInterval {m n i : ℤ} : i ∈ finsetIntInterval m n ↔ m ≤ i ∧ i ≤ n :=
  Finset.mem_Icc

@[simp, norm_cast]
lemma coe_finsetIntInterval (m n : ℤ) : (finsetIntInterval m n : Set ℤ) = intInterval m n :=
  Finset.coe_Icc m n

@[simp]
lemma finsetIntInterval_eq_empty_iff {m n : ℤ} : finsetIntInterval m n = ∅ ↔ n < m := by
  rw [finsetIntInterval, Finset.Icc_eq_empty_iff, not_le]

/-- The closed integer interval `[1, n] = {i ∈ ℤ | 1 ≤ i ≤ n}` for `n : ℕ` as a `Finset ℤ`. -/
def finsetNatInterval (n : ℕ) : Finset ℤ := Finset.Icc 1 (n : ℤ)

lemma finsetNatInterval_def (n : ℕ) : finsetNatInterval n = Finset.Icc 1 (n : ℤ) := rfl

lemma finsetNatInterval_eq_finsetIntInterval (n : ℕ) :
    finsetNatInterval n = finsetIntInterval 1 (n : ℤ) := rfl

@[simp, grind =]
lemma mem_finsetNatInterval {n : ℕ} {i : ℤ} : i ∈ finsetNatInterval n ↔ 1 ≤ i ∧ i ≤ (n : ℤ) :=
  Finset.mem_Icc

@[simp, norm_cast]
lemma coe_finsetNatInterval (n : ℕ) : (finsetNatInterval n : Set ℤ) = natInterval n :=
  Finset.coe_Icc 1 (n : ℤ)

@[simp, grind =]
lemma finsetNatInterval_zero : finsetNatInterval 0 = ∅ := by simp [finsetNatInterval]

@[simp]
lemma finsetNatInterval_eq_empty_iff {n : ℕ} : finsetNatInterval n = ∅ ↔ n = 0 := by
  rw [finsetNatInterval, Finset.Icc_eq_empty_iff]; omega

@[simp]
lemma card_finsetNatInterval (n : ℕ) : (finsetNatInterval n).card = n := by simp [finsetNatInterval]

@[simp]
lemma encard_natInterval (n : ℕ) : (natInterval n).encard = (n : ℕ∞) := by
  rw [← coe_finsetNatInterval, Set.encard_coe_eq_coe_finsetCard, card_finsetNatInterval]

end Intervals

/-! ### 2. Ramsey Property and Ramsey Degrees -/

section RamseyDegrees

variable {C : Type u₁} [Category.{v₁} C]

/-- An object `a : C` has the Ramsey property if for every `b : C` and `r : ℕ`, there exists `c : C`
such that every `r`-coloring `χ : (a ⟶ c) → Fin r` is constant on `{f ≫ g | f : a ⟶ b}` for some
morphism `g : b ⟶ c`. -/
def HasRamseyProperty (a : C) : Prop :=
  ∀ (b : C) (r : ℕ), ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
    ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b, χ (f₁ ≫ g) = χ (f₂ ≫ g)

lemma hasRamseyProperty_def (a : C) :
    HasRamseyProperty a =
      ∀ (b : C) (r : ℕ), ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
        ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b, χ (f₁ ≫ g) = χ (f₂ ≫ g) := rfl

@[simp, grind =]
lemma hasRamseyProperty_iff {a : C} :
    HasRamseyProperty a ↔
      ∀ (b : C) (r : ℕ), ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
        ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b, χ (f₁ ≫ g) = χ (f₂ ≫ g) := Iff.rfl

/-- A category `C` is a Ramsey category if every object of `C` has the Ramsey property. -/
def IsRamseyCategory (C : Type u₁) [Category.{v₁} C] : Prop :=
  ∀ a : C, HasRamseyProperty a

lemma isRamseyCategory_def (C : Type u₁) [Category.{v₁} C] :
    IsRamseyCategory C = ∀ a : C, HasRamseyProperty a := rfl

@[simp, grind =]
lemma isRamseyCategory_iff : IsRamseyCategory C ↔ ∀ a : C, HasRamseyProperty a := Iff.rfl

/-- The pair `(a, b)` of objects in `C` has Ramsey degree bounded by `k : ℕ` if for every `r : ℕ`,
there exists `c : C` such that for every `r`-coloring `χ : (a ⟶ c) → Fin r`, there exists
`g : b ⟶ c` on which `f ↦ χ (f ≫ g)` attains at most `k` values. -/
def HasRamseyDegreeBound (a b : C) (k : ℕ) : Prop :=
  ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
    ∃ g : b ⟶ c, (Set.range (fun f : a ⟶ b ↦ χ (f ≫ g))).encard ≤ (k : ℕ∞)

lemma hasRamseyDegreeBound_def (a b : C) (k : ℕ) :
    HasRamseyDegreeBound a b k =
      ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
        ∃ g : b ⟶ c, (Set.range (fun f : a ⟶ b ↦ χ (f ≫ g))).encard ≤ (k : ℕ∞) := rfl

@[simp, grind =]
lemma hasRamseyDegreeBound_iff {a b : C} {k : ℕ} :
    HasRamseyDegreeBound a b k ↔
      ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
        ∃ g : b ⟶ c, (Set.range (fun f : a ⟶ b ↦ χ (f ≫ g))).encard ≤ (k : ℕ∞) := Iff.rfl

/-- Monotonicity of `HasRamseyDegreeBound` in the bound `k`. -/
lemma HasRamseyDegreeBound.mono {a b : C} {k₁ k₂ : ℕ} (h : HasRamseyDegreeBound a b k₁)
    (hle : k₁ ≤ k₂) : HasRamseyDegreeBound a b k₂ := by
  intro r
  obtain ⟨c, hc⟩ := h r
  refine ⟨c, fun χ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hc χ
  exact ⟨g, hg.trans (Nat.cast_le.mpr hle)⟩

/-- Equivalence between `Fin r`-valued `r`-colorings in `HasRamseyDegreeBound` and colorings into
arbitrary types `α` whose range is finite and has cardinality at most `r` (including `r = 0`). -/
theorem hasRamseyDegreeBound_iff_forall_finite_range {a b : C} {k : ℕ} :
    HasRamseyDegreeBound a b k ↔
      ∀ (r : ℕ), ∃ c : C, ∀ (α : Type w) (χ : (a ⟶ c) → α),
        (Set.range χ).Finite → (Set.range χ).encard ≤ (r : ℕ∞) →
          ∃ g : b ⟶ c, (Set.range (fun f : a ⟶ b ↦ χ (f ≫ g))).encard ≤ (k : ℕ∞) := by
  constructor
  · intro hk r
    obtain ⟨c, hc⟩ := hk r
    refine ⟨c, fun α χ hfin hcard ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hempty_range : Set.range χ = ∅ := by simpa using hcard
      have hempty_hom : IsEmpty (a ⟶ c) :=
        ⟨fun f ↦ Set.eq_empty_iff_forall_notMem.mp hempty_range (χ f) ⟨f, rfl⟩⟩
      obtain ⟨g, _⟩ := hc (fun f ↦ hempty_hom.elim f)
      have hemp_ab : IsEmpty (a ⟶ b) := ⟨fun f ↦ hempty_hom.false (f ≫ g)⟩
      have hrng : Set.range (fun f : a ⟶ b ↦ χ (f ≫ g)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨f, _⟩ ↦ hemp_ab.false f
      exact ⟨g, by simp [hrng]⟩
    · have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
      have hcard_fin : (Set.range χ).encard ≤ (Set.univ : Set (Fin r)).encard := by
        simpa using hcard
      obtain ⟨φ, -, hφ_inj⟩ := hfin.exists_injOn_of_encard_le hcard_fin
      obtain ⟨g, hg⟩ := hc (fun h ↦ φ (χ h))
      have hsub : Set.range (fun f : a ⟶ b ↦ χ (f ≫ g)) ⊆ Set.range χ := by
        rintro _ ⟨f, rfl⟩; exact ⟨f ≫ g, rfl⟩
      have himg : φ '' Set.range (fun f : a ⟶ b ↦ χ (f ≫ g)) =
          Set.range (fun f : a ⟶ b ↦ φ (χ (f ≫ g))) := by ext y; simp
      exact ⟨g, by rw [← (hφ_inj.mono hsub).encard_image, himg]; exact hg⟩
  · intro h r
    obtain ⟨c, hc⟩ := h r
    refine ⟨c, fun χ ↦ ?_⟩
    let χ' : (a ⟶ c) → ULift.{w} (Fin r) := fun h ↦ ULift.up (χ h)
    have hcard : (Set.range χ').encard ≤ (r : ℕ∞) := (Set.encard_le_card).trans (by simp)
    obtain ⟨g, hg⟩ := hc (ULift.{w} (Fin r)) χ' (Set.toFinite _) hcard
    have himg : ULift.down '' Set.range (fun f : a ⟶ b ↦ χ' (f ≫ g)) =
        Set.range (fun f : a ⟶ b ↦ χ (f ≫ g)) := by ext y; simp [χ']
    exact ⟨g, by rw [← himg]; exact (Set.encard_image_le _ _).trans hg⟩

/-- The Ramsey degree `rd(a, b) : ℕ∞` of a pair of objects `(a, b)` in `C`: the smallest `k : ℕ`
such that `HasRamseyDegreeBound a b k`, or `⊤` if no such natural number exists. -/
noncomputable def ramseyDegreePair (a b : C) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ k : ℕ, d = k ∧ HasRamseyDegreeBound a b k }

lemma ramseyDegreePair_def (a b : C) :
    ramseyDegreePair a b = sInf { d : ℕ∞ | ∃ k : ℕ, d = k ∧ HasRamseyDegreeBound a b k } := rfl

/-- The Ramsey degree `rd(a) : ℕ∞` of a single object `a : C`, defined as the supremum of
`ramseyDegreePair a b` over all `b : C`. -/
noncomputable def ramseyDegree (a : C) : ℕ∞ := ⨆ b : C, ramseyDegreePair a b

lemma ramseyDegree_def (a : C) : ramseyDegree a = ⨆ b : C, ramseyDegreePair a b := rfl

/-- A category `C` has finite Ramsey degrees if `ramseyDegree a < ⊤` for every object `a : C`. -/
def HasFiniteRamseyDegrees (C : Type u₁) [Category.{v₁} C] : Prop := ∀ a : C, ramseyDegree a < ⊤

lemma hasFiniteRamseyDegrees_def (C : Type u₁) [Category.{v₁} C] :
    HasFiniteRamseyDegrees C = ∀ a : C, ramseyDegree a < ⊤ := rfl

@[simp, grind =]
lemma hasFiniteRamseyDegrees_iff : HasFiniteRamseyDegrees C ↔ ∀ a : C, ramseyDegree a < ⊤ :=
  Iff.rfl

/-- `ramseyDegreePair a b ≤ k` holds if and only if `HasRamseyDegreeBound a b k`. -/
@[simp, grind =]
theorem ramseyDegreePair_le_coe_iff {a b : C} {k : ℕ} :
    ramseyDegreePair a b ≤ (k : ℕ∞) ↔ HasRamseyDegreeBound a b k := by
  constructor
  · intro hle
    let S : Set ℕ∞ := { d : ℕ∞ | ∃ m : ℕ, d = m ∧ HasRamseyDegreeBound a b m }
    have hdef : ramseyDegreePair a b = sInf S := rfl
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : ramseyDegreePair a b = ⊤ := by rw [hdef, hempty, sInf_empty]
      exact ENat.natCast_ne_top k (top_le_iff.mp (htop ▸ hle))
    obtain ⟨m, hm_eq, hm_bd⟩ := csInf_mem hne
    rw [hdef, hm_eq] at hle
    exact hm_bd.mono (Nat.cast_le.mp hle)
  · exact fun hk ↦ sInf_le ⟨k, rfl, hk⟩

/-- `ramseyDegreePair a b = ⊤` holds if and only if `HasRamseyDegreeBound a b k` fails for all
`k : ℕ`. -/
theorem ramseyDegreePair_eq_top_iff {a b : C} :
    ramseyDegreePair a b = ⊤ ↔ ∀ k : ℕ, ¬ HasRamseyDegreeBound a b k := by
  constructor
  · intro htop k hk
    have hle : ramseyDegreePair a b ≤ (k : ℕ∞) := ramseyDegreePair_le_coe_iff.mpr hk
    exact ENat.natCast_ne_top k (top_le_iff.mp (htop ▸ hle))
  · intro hnone
    have hempty : { d : ℕ∞ | ∃ k : ℕ, d = k ∧ HasRamseyDegreeBound a b k } = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨k, _, hk⟩ ↦ hnone k hk
    rw [ramseyDegreePair_def, hempty, sInf_empty]

/-- `ramseyDegreePair a b = 0` holds if and only if `a ⟶ b` is empty. -/
@[simp]
theorem ramseyDegreePair_eq_zero_iff {a b : C} :
    ramseyDegreePair a b = 0 ↔ IsEmpty (a ⟶ b) := by
  have hcast : ramseyDegreePair a b = 0 ↔ ramseyDegreePair a b ≤ ((0 : ℕ) : ℕ∞) := by simp
  rw [hcast, ramseyDegreePair_le_coe_iff]
  constructor
  · intro h0
    obtain ⟨c, hc⟩ := h0 1
    obtain ⟨g, hg⟩ := hc (fun _ ↦ 0)
    have hrng : Set.range (fun _ : a ⟶ b ↦ (0 : Fin 1)) = ∅ := by simpa using hg
    exact ⟨fun f ↦ Set.eq_empty_iff_forall_notMem.mp hrng 0 ⟨f, rfl⟩⟩
  · intro hemp r
    refine ⟨b, fun χ ↦ ⟨𝟙 b, ?_⟩⟩
    have hrng : Set.range (fun f : a ⟶ b ↦ χ (f ≫ 𝟙 b)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨f, _⟩ ↦ hemp.false f
    rw [hrng]; simp

/-- Whenever `a ⟶ b` is nonempty, `1 ≤ ramseyDegreePair a b`. -/
theorem one_le_ramseyDegreePair_of_nonempty {a b : C} (h : Nonempty (a ⟶ b)) :
    1 ≤ ramseyDegreePair a b := by
  rwa [Order.one_le_iff_ne_zero, Ne, ramseyDegreePair_eq_zero_iff, not_isEmpty_iff]

/-- For every object `a : C`, `1 ≤ ramseyDegreePair a a` (witnessed by `𝟙 a`). -/
theorem one_le_ramseyDegreePair_self (a : C) : 1 ≤ ramseyDegreePair a a :=
  one_le_ramseyDegreePair_of_nonempty ⟨𝟙 a⟩

/-- For every object `a : C`, `1 ≤ ramseyDegree a`. -/
theorem one_le_ramseyDegree (a : C) : 1 ≤ ramseyDegree a :=
  (one_le_ramseyDegreePair_self a).trans (le_iSup (fun b ↦ ramseyDegreePair a b) a)

lemma ramseyDegreePair_le_ramseyDegree (a b : C) : ramseyDegreePair a b ≤ ramseyDegree a :=
  le_iSup (fun b' ↦ ramseyDegreePair a b') b

private lemma hasRamseyDegreeBound_one_iff {a b : C} :
    HasRamseyDegreeBound a b 1 ↔
      ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
        ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b, χ (f₁ ≫ g) = χ (f₂ ≫ g) := by
  simp only [HasRamseyDegreeBound, Nat.cast_one, Set.encard_le_one_iff]
  refine forall_congr' fun r ↦ exists_congr fun c ↦ forall_congr' fun χ ↦ exists_congr fun g ↦ ?_
  exact ⟨fun h f₁ f₂ ↦ h (χ (f₁ ≫ g)) (χ (f₂ ≫ g)) ⟨f₁, rfl⟩ ⟨f₂, rfl⟩,
    by rintro h _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact h f₁ f₂⟩

/-- An object `a : C` has the Ramsey property if and only if its Ramsey degree equals `1`. -/
theorem hasRamseyProperty_iff_ramseyDegree_eq_one (a : C) :
    HasRamseyProperty a ↔ ramseyDegree a = 1 := by
  constructor
  · intro hR
    refine le_antisymm (iSup_le fun b ↦ ?_) (one_le_ramseyDegree a)
    change ramseyDegreePair a b ≤ ((1 : ℕ) : ℕ∞)
    rw [ramseyDegreePair_le_coe_iff, hasRamseyDegreeBound_one_iff]
    exact hR b
  · intro h1 b
    rw [← hasRamseyDegreeBound_one_iff, ← ramseyDegreePair_le_coe_iff]
    exact (ramseyDegreePair_le_ramseyDegree a b).trans (by simp [h1])

/-- A category `C` is a Ramsey category if and only if every object has Ramsey degree `1`. -/
theorem isRamseyCategory_iff_forall_ramseyDegree_eq_one :
    IsRamseyCategory C ↔ ∀ a : C, ramseyDegree a = 1 :=
  forall_congr' hasRamseyProperty_iff_ramseyDegree_eq_one

/-- Every Ramsey category has finite Ramsey degrees. -/
theorem IsRamseyCategory.hasFiniteRamseyDegrees (h : IsRamseyCategory C) :
    HasFiniteRamseyDegrees C := fun a ↦ by
  rw [(hasRamseyProperty_iff_ramseyDegree_eq_one a).mp (h a)]
  exact WithTop.coe_lt_top 1

/-- Trivial upper bound `rd(a, b) ≤ |hom(a, b)|` for any pair of objects `a, b : C`. -/
theorem ramseyDegreePair_le_hom_encard (a b : C) :
    ramseyDegreePair a b ≤ (Set.univ : Set (a ⟶ b)).encard := by
  rcases eq_top_or_lt_top (Set.univ : Set (a ⟶ b)).encard with htop | hlt
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hk, ramseyDegreePair_le_coe_iff]
    refine fun r ↦ ⟨b, fun χ ↦ ⟨𝟙 b, ?_⟩⟩
    rw [hk, ← Set.image_univ (f := fun f : a ⟶ b ↦ χ (f ≫ 𝟙 b))]
    exact Set.encard_image_le _ _

end RamseyDegrees

/-! ### 3. Condition (P) and Frank Functors -/

section ConditionPAndFrank

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The image `δ(hom(a, b))` of `a ⟶ b` in `δ.obj a ⟶ δ.obj b` under a functor `δ : C ⥤ D`. -/
def functorHomImage (δ : C ⥤ D) (a b : C) : Set (δ.obj a ⟶ δ.obj b) :=
  Set.range (fun f : a ⟶ b ↦ δ.map f)

lemma functorHomImage_def (δ : C ⥤ D) (a b : C) :
    functorHomImage δ a b = Set.range (fun f : a ⟶ b ↦ δ.map f) := rfl

@[simp, grind =]
lemma mem_functorHomImage {δ : C ⥤ D} {a b : C} {h : δ.obj a ⟶ δ.obj b} :
    h ∈ functorHomImage δ a b ↔ ∃ f : a ⟶ b, δ.map f = h := Iff.rfl

@[simp]
lemma functorHomImage_id (a b : C) : functorHomImage (𝟭 C) a b = Set.univ := by
  ext f; simp [functorHomImage]

/-- A functor `δ : C ⥤ D` fulfills condition (P) at `a, b : C` if for every `r : ℕ`, there exists
`c : C` such that for every `r`-coloring `χ : (a ⟶ c) → Fin r`, there exists `g : b ⟶ c` with
`δ.map f₁ = δ.map f₂ → χ (f₁ ≫ g) = χ (f₂ ≫ g)` for all `f₁, f₂ : a ⟶ b`. -/
def FulfillsPAtPair (δ : C ⥤ D) (a b : C) : Prop :=
  ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
    ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b, δ.map f₁ = δ.map f₂ → χ (f₁ ≫ g) = χ (f₂ ≫ g)

lemma fulfillsPAtPair_def (δ : C ⥤ D) (a b : C) :
    FulfillsPAtPair δ a b =
      ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
        ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b, δ.map f₁ = δ.map f₂ → χ (f₁ ≫ g) = χ (f₂ ≫ g) := rfl

@[simp, grind =]
lemma fulfillsPAtPair_iff {δ : C ⥤ D} {a b : C} :
    FulfillsPAtPair δ a b ↔
      ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
        ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b, δ.map f₁ = δ.map f₂ → χ (f₁ ≫ g) = χ (f₂ ≫ g) := Iff.rfl

/-- A functor `δ : C ⥤ D` fulfills condition (P) at `a : C` if it fulfills (P) at `a, b` for every
`b : C`. -/
def FulfillsPAt (δ : C ⥤ D) (a : C) : Prop := ∀ b : C, FulfillsPAtPair δ a b

lemma fulfillsPAt_def (δ : C ⥤ D) (a : C) : FulfillsPAt δ a = ∀ b : C, FulfillsPAtPair δ a b := rfl

@[simp, grind =]
lemma fulfillsPAt_iff {δ : C ⥤ D} {a : C} : FulfillsPAt δ a ↔ ∀ b : C, FulfillsPAtPair δ a b :=
  Iff.rfl

/-- A functor `δ : C ⥤ D` fulfills condition (P) if it fulfills (P) at `a, b` for all `a, b : C`. -/
def FulfillsP (δ : C ⥤ D) : Prop := ∀ a b : C, FulfillsPAtPair δ a b

lemma fulfillsP_def (δ : C ⥤ D) : FulfillsP δ = ∀ a b : C, FulfillsPAtPair δ a b := rfl

@[simp, grind =]
lemma fulfillsP_iff {δ : C ⥤ D} : FulfillsP δ ↔ ∀ a b : C, FulfillsPAtPair δ a b := Iff.rfl

lemma FulfillsP.atObj {δ : C ⥤ D} (h : FulfillsP δ) (a : C) : FulfillsPAt δ a := fun b ↦ h a b

/-- If `δ : C ⥤ D` fulfills condition (P) at `a, b` and `|δ(hom(a, b))| ≤ k`, then `(a, b)` has
Ramsey degree bounded by `k`. -/
theorem FulfillsPAtPair.hasRamseyDegreeBound_of_encard_le {δ : C ⥤ D} {a b : C} {k : ℕ}
    (hP : FulfillsPAtPair δ a b) (hk : (functorHomImage δ a b).encard ≤ (k : ℕ∞)) :
    HasRamseyDegreeBound a b k := by
  intro r
  obtain ⟨c, hc⟩ := hP r
  refine ⟨c, fun χ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hc χ
  refine ⟨g, ?_⟩
  classical
  rcases isEmpty_or_nonempty (Fin r) with hemp | hne_fin
  · have hemp_ab : IsEmpty (a ⟶ b) := ⟨fun f ↦ hemp.false (χ (f ≫ g))⟩
    have hrng : Set.range (fun f : a ⟶ b ↦ χ (f ≫ g)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨f, _⟩ ↦ hemp_ab.false f
    simp [hrng]
  · let θ : (δ.obj a ⟶ δ.obj b) → Fin r := fun h ↦
      if hh : ∃ f : a ⟶ b, δ.map f = h then χ (hh.choose ≫ g) else hne_fin.some
    have hsub : Set.range (fun f : a ⟶ b ↦ χ (f ≫ g)) ⊆ θ '' functorHomImage δ a b := by
      rintro _ ⟨f, rfl⟩
      have hh : ∃ f' : a ⟶ b, δ.map f' = δ.map f := ⟨f, rfl⟩
      refine ⟨δ.map f, ⟨f, rfl⟩, ?_⟩
      simp only [θ, hh, ↓reduceDIte]
      exact hg hh.choose f hh.choose_spec
    exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le θ _).trans hk)

/-- If `δ : C ⥤ D` fulfills condition (P) at `a, b`, then `rd(a, b) ≤ |δ(hom(a, b))|`. -/
theorem FulfillsPAtPair.ramseyDegreePair_le {δ : C ⥤ D} {a b : C} (hP : FulfillsPAtPair δ a b) :
    ramseyDegreePair a b ≤ (functorHomImage δ a b).encard := by
  rcases eq_top_or_lt_top (functorHomImage δ a b).encard with htop | hlt
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hk, ramseyDegreePair_le_coe_iff]
    exact hP.hasRamseyDegreeBound_of_encard_le (le_of_eq hk.symm)

/-- Family bound on pairwise Ramsey degrees: if every functor `Δ i : C ⥤ D i` in an indexed family
fulfills condition (P) at `a, b`, then `rd(a, b) ≤ ⨅ i, |Δ_i(hom(a, b))|`. -/
theorem ramseyDegreePair_le_iInf {ι : Sort w} {D : ι → Type u₂} [∀ i, Category.{v₂} (D i)]
    (Δ : ∀ i, C ⥤ D i) (a b : C) (hΔ : ∀ i, FulfillsPAtPair (Δ i) a b) :
    ramseyDegreePair a b ≤ ⨅ i, (functorHomImage (Δ i) a b).encard :=
  le_iInf fun i ↦ (hΔ i).ramseyDegreePair_le

/-- Family bound on single-object Ramsey degrees: if every functor `Δ i : C ⥤ D i` in an indexed
family fulfills condition (P) at `a`, then `rd(a) ≤ ⨆ b, ⨅ i, |Δ_i(hom(a, b))|`. -/
theorem ramseyDegree_le_iSup_iInf {ι : Sort w} {D : ι → Type u₂} [∀ i, Category.{v₂} (D i)]
    (Δ : ∀ i, C ⥤ D i) (a : C) (hΔ : ∀ i, FulfillsPAt (Δ i) a) :
    ramseyDegree a ≤ ⨆ b : C, ⨅ i, (functorHomImage (Δ i) a b).encard :=
  iSup_mono fun b ↦ ramseyDegreePair_le_iInf Δ a b fun i ↦ hΔ i b

/-- Set-of-functors bound on pairwise Ramsey degrees: if every `δ ∈ Δ` fulfills condition (P) at
`a, b`, then `rd(a, b) ≤ ⨅ δ ∈ Δ, |δ(hom(a, b))|`. -/
theorem ramseyDegreePair_le_sInf (Δ : Set (C ⥤ D)) (a b : C)
    (hΔ : ∀ δ ∈ Δ, FulfillsPAtPair δ a b) :
    ramseyDegreePair a b ≤ ⨅ δ ∈ Δ, (functorHomImage δ a b).encard :=
  le_iInf₂ fun δ hδ ↦ (hΔ δ hδ).ramseyDegreePair_le

/-- Set-of-functors bound on single-object Ramsey degrees: if every `δ ∈ Δ` fulfills condition (P)
at `a`, then `rd(a) ≤ ⨆ b, ⨅ δ ∈ Δ, |δ(hom(a, b))|`. -/
theorem ramseyDegree_le_iSup_sInf (Δ : Set (C ⥤ D)) (a : C)
    (hΔ : ∀ δ ∈ Δ, FulfillsPAt δ a) :
    ramseyDegree a ≤ ⨆ b : C, ⨅ δ ∈ Δ, (functorHomImage δ a b).encard :=
  iSup_mono fun b ↦ ramseyDegreePair_le_sInf Δ a b fun δ hδ ↦ hΔ δ hδ b

/-- A functor `δ : C ⥤ D` is frank if for every `a : C` and `b' : D`, there exists `b : C` with
`δ.obj b = b'` such that `f ↦ δ.map f` is surjective from `a ⟶ b` onto `δ.obj a ⟶ δ.obj b`. -/
def IsFrank (δ : C ⥤ D) : Prop :=
  ∀ (a : C) (b' : D), ∃ b : C, δ.obj b = b' ∧ Function.Surjective (fun f : a ⟶ b ↦ δ.map f)

lemma isFrank_def (δ : C ⥤ D) :
    IsFrank δ =
      ∀ (a : C) (b' : D), ∃ b : C, δ.obj b = b' ∧ Function.Surjective (fun f : a ⟶ b ↦ δ.map f) :=
  rfl

@[simp, grind =]
lemma isFrank_iff {δ : C ⥤ D} :
    IsFrank δ ↔
      ∀ (a : C) (b' : D), ∃ b : C, δ.obj b = b' ∧ Function.Surjective (fun f : a ⟶ b ↦ δ.map f) :=
  Iff.rfl

/-- Characterization of frankness in terms of `functorHomImage δ a b = Set.univ`. -/
theorem isFrank_iff_functorHomImage_eq_univ (δ : C ⥤ D) :
    IsFrank δ ↔ ∀ (a : C) (b' : D), ∃ b : C, δ.obj b = b' ∧ functorHomImage δ a b = Set.univ := by
  simp only [IsFrank, functorHomImage, Set.range_eq_univ]

/-- The identity functor `𝟭 C` is frank. -/
theorem isFrank_id : IsFrank (𝟭 C) := fun _ b' ↦ ⟨b', rfl, Function.surjective_id⟩

/-- The composition `γ ⋙ δ` of frank functors `γ : C ⥤ D` and `δ : D ⥤ E` is frank. -/
theorem IsFrank.comp {γ : C ⥤ D} {δ : D ⥤ E} (hγ : IsFrank γ) (hδ : IsFrank δ) :
    IsFrank (γ ⋙ δ) := by
  intro a e
  obtain ⟨d, rfl, hδ_surj⟩ := hδ (γ.obj a) e
  obtain ⟨b, rfl, hγ_surj⟩ := hγ a d
  refine ⟨b, rfl, fun k ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hδ_surj k
  obtain ⟨f, rfl⟩ := hγ_surj h
  exact ⟨f, rfl⟩

/-- If `δ : C ⥤ D` is frank and `C` is nonempty, then for any `d₁, d₂ : D` there exist `c₁, c₂ : C`
with `δ.obj c₁ = d₁` and `δ.obj c₂ = d₂` such that `δ.map` (transported along `eqToHom`) surjects
`c₁ ⟶ c₂` onto `d₁ ⟶ d₂`. -/
theorem IsFrank.exists_lift_hom [Nonempty C] {δ : C ⥤ D} (hδ : IsFrank δ) (d₁ d₂ : D) :
    ∃ (c₁ c₂ : C) (h₁ : δ.obj c₁ = d₁) (h₂ : δ.obj c₂ = d₂),
      Function.Surjective (fun f : c₁ ⟶ c₂ ↦ eqToHom h₁.symm ≫ δ.map f ≫ eqToHom h₂) := by
  obtain ⟨c₁, h₁, -⟩ := hδ (Classical.arbitrary C) d₁
  obtain ⟨c₂, h₂, hsurj⟩ := hδ c₁ d₂
  subst h₁ h₂
  refine ⟨c₁, c₂, rfl, rfl, fun g ↦ ?_⟩
  obtain ⟨f, rfl⟩ := hsurj g
  exact ⟨f, by simp⟩

/-- If `δ : C ⥤ D` is frank, `C` is nonempty, and all hom-types in `C` are finite, then all
hom-types in `D` are finite. -/
theorem IsFrank.finite_hom [Nonempty C] {δ : C ⥤ D} (hδ : IsFrank δ)
    [∀ c₁ c₂ : C, Finite (c₁ ⟶ c₂)] (d₁ d₂ : D) : Finite (d₁ ⟶ d₂) := by
  obtain ⟨c₁, c₂, h₁, h₂, hsurj⟩ := hδ.exists_lift_hom d₁ d₂
  exact Finite.of_surjective _ hsurj

/-- The identity functor `𝟭 C` fulfills condition (P) at every pair of objects of `C`. -/
theorem fulfillsP_id : FulfillsP (𝟭 C) := fun _ b _ ↦
  ⟨b, fun _ ↦ ⟨𝟙 b, fun f₁ f₂ h ↦ by change f₁ = f₂ at h; rw [h]⟩⟩

end ConditionPAndFrank

/-! ### 4. Propagating Condition (P) under Composition and Endofunctor Semigroups -/

section Composition

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Lifting a witness for condition (P) of `δ : D ⥤ E` at `γ.obj a, γ.obj b` along a frank functor
`γ : C ⥤ D` to an object `c : C` controlling `r`-colorings of `γ.obj a ⟶ γ.obj c`. -/
theorem FulfillsPAtPair.exists_lift_of_isFrank {γ : C ⥤ D} {δ : D ⥤ E} {a b : C}
    (hγ_frank : IsFrank γ) (hδ : FulfillsPAtPair δ (γ.obj a) (γ.obj b)) (r : ℕ) :
    ∃ c : C, ∀ χ : (γ.obj a ⟶ γ.obj c) → Fin r,
      ∃ g : b ⟶ c, ∀ f₁ f₂ : a ⟶ b,
        (γ ⋙ δ).map f₁ = (γ ⋙ δ).map f₂ → χ (γ.map (f₁ ≫ g)) = χ (γ.map (f₂ ≫ g)) := by
  obtain ⟨d, hd⟩ := hδ r
  obtain ⟨c, rfl, hsurj⟩ := hγ_frank b d
  refine ⟨c, fun χ ↦ ?_⟩
  obtain ⟨g', hg'⟩ := hd χ
  obtain ⟨g, rfl⟩ := hsurj g'
  exact ⟨g, fun f₁ f₂ hfg ↦ by simpa only [Functor.map_comp] using hg' (γ.map f₁) (γ.map f₂) hfg⟩

/-- Targeted composition propagation of condition (P): if `γ : C ⥤ D` fulfills (P) at `a`,
`δ : D ⥤ E` fulfills (P) at `γ.obj a, γ.obj b`, and every `d : D` with nonempty `γ.obj b ⟶ d`
lifts to some `c : C` with `γ.obj c = d` and `γ.map : (b ⟶ c) → (γ.obj b ⟶ γ.obj c)` surjective,
then `γ ⋙ δ` fulfills (P) at `a, b`. -/
theorem FulfillsPAtPair.comp_of_frank_at_target {γ : C ⥤ D} {δ : D ⥤ E} {a b : C}
    (hγ_tgt : ∀ d : D, Nonempty (γ.obj b ⟶ d) →
      ∃ c : C, γ.obj c = d ∧ Function.Surjective (fun g : b ⟶ c ↦ γ.map g))
    (hγ : FulfillsPAt γ a) (hδ : FulfillsPAtPair δ (γ.obj a) (γ.obj b)) :
    FulfillsPAtPair (γ ⋙ δ) a b := by
  intro r
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨b, fun χ ↦ ⟨𝟙 b, fun f₁ _ _ ↦ Fin.elim0 (χ (f₁ ≫ 𝟙 b))⟩⟩
  · have hclaim : ∃ c' : C, ∀ χ : (γ.obj a ⟶ γ.obj c') → Fin r,
        ∃ g : b ⟶ c', ∀ f₁ f₂ : a ⟶ b,
          (γ ⋙ δ).map f₁ = (γ ⋙ δ).map f₂ → χ (γ.map (f₁ ≫ g)) = χ (γ.map (f₂ ≫ g)) := by
      obtain ⟨d, hd⟩ := hδ r
      have hne_bd : Nonempty (γ.obj b ⟶ d) := by
        obtain ⟨g', -⟩ := hd (fun _ ↦ ⟨0, hr_pos⟩)
        exact ⟨g'⟩
      obtain ⟨c', rfl, hsurj⟩ := hγ_tgt d hne_bd
      refine ⟨c', fun χ ↦ ?_⟩
      obtain ⟨g', hg'⟩ := hd χ
      obtain ⟨g, rfl⟩ := hsurj g'
      refine ⟨g, fun f₁ f₂ hfg ↦ ?_⟩
      simpa only [Functor.map_comp] using hg' (γ.map f₁) (γ.map f₂) hfg
    obtain ⟨c', hc'⟩ := hclaim
    obtain ⟨c, hc⟩ := hγ c' r
    refine ⟨c, fun χ ↦ ?_⟩
    obtain ⟨g', hg'⟩ := hc χ
    classical
    let c₀ : Fin r := ⟨0, hr_pos⟩
    let barχ : (γ.obj a ⟶ γ.obj c') → Fin r := fun k ↦
      if hk : ∃ p : (a ⟶ b) × (b ⟶ c'), γ.map (p.1 ≫ p.2) = k then
        χ ((hk.choose.1 ≫ hk.choose.2) ≫ g')
      else
        c₀
    have hbarχ : ∀ (f : a ⟶ b) (h : b ⟶ c'),
        barχ (γ.map (f ≫ h)) = χ ((f ≫ h) ≫ g') := by
      intro f h
      have hk : ∃ p : (a ⟶ b) × (b ⟶ c'), γ.map (p.1 ≫ p.2) = γ.map (f ≫ h) := ⟨(f, h), rfl⟩
      simp only [barχ, hk, ↓reduceDIte]
      exact hg' (hk.choose.1 ≫ hk.choose.2) (f ≫ h) hk.choose_spec
    obtain ⟨g'', hg''⟩ := hc' barχ
    refine ⟨g'' ≫ g', fun f₁ f₂ hfg ↦ ?_⟩
    have h12 := hg'' f₁ f₂ hfg
    rw [hbarχ f₁ g'', hbarχ f₂ g'', Category.assoc, Category.assoc] at h12
    exact h12

/-- Preservation of condition (P) at `a, b` under composition `γ ⋙ δ` when `γ` is frank, `γ`
fulfills (P) at `a`, and `δ` fulfills (P) at `γ.obj a, γ.obj b`. -/
theorem FulfillsPAtPair.comp_of_isFrank {γ : C ⥤ D} {δ : D ⥤ E} {a b : C}
    (hγ_frank : IsFrank γ) (hγ : FulfillsPAt γ a)
    (hδ : FulfillsPAtPair δ (γ.obj a) (γ.obj b)) :
    FulfillsPAtPair (γ ⋙ δ) a b :=
  FulfillsPAtPair.comp_of_frank_at_target (fun d _ ↦ hγ_frank b d) hγ hδ

/-- Preservation of condition (P) at `a` under composition `γ ⋙ δ` when `γ` is frank, `γ` fulfills
(P) at `a`, and `δ` fulfills (P) at `γ.obj a`. -/
theorem FulfillsPAt.comp_of_isFrank {γ : C ⥤ D} {δ : D ⥤ E} {a : C}
    (hγ_frank : IsFrank γ) (hγ : FulfillsPAt γ a) (hδ : FulfillsPAt δ (γ.obj a)) :
    FulfillsPAt (γ ⋙ δ) a :=
  fun b ↦ FulfillsPAtPair.comp_of_isFrank hγ_frank hγ (hδ (γ.obj b))

/-- Preservation of condition (P) under composition `γ ⋙ δ` when `γ` is frank and both `γ` and `δ`
fulfill (P). -/
theorem FulfillsP.comp_of_isFrank {γ : C ⥤ D} {δ : D ⥤ E}
    (hγ_frank : IsFrank γ) (hγ : FulfillsP γ) (hδ : FulfillsP δ) :
    FulfillsP (γ ⋙ δ) :=
  fun a b ↦ FulfillsPAtPair.comp_of_isFrank hγ_frank (hγ.atObj a) (hδ (γ.obj a) (γ.obj b))

/-- Inductive predicate generating the composition semigroup `⟨Δ⟩` of endofunctors on `C`. -/
inductive InEndofunctorSemigroup (Δ : Set (C ⥤ C)) : (C ⥤ C) → Prop
  /-- Every generator in `Δ` belongs to `InEndofunctorSemigroup Δ`. -/
  | of {δ : C ⥤ C} (h : δ ∈ Δ) : InEndofunctorSemigroup Δ δ
  /-- Closure of `InEndofunctorSemigroup Δ` under functor composition `⋙`. -/
  | comp {δ₁ δ₂ : C ⥤ C} (h₁ : InEndofunctorSemigroup Δ δ₁)
      (h₂ : InEndofunctorSemigroup Δ δ₂) : InEndofunctorSemigroup Δ (δ₁ ⋙ δ₂)

/-- The semigroup `⟨Δ⟩` of endofunctors on `C` generated by a set `Δ : Set (C ⥤ C)` under functor
composition `⋙`. -/
def endofunctorSemigroup (Δ : Set (C ⥤ C)) : Set (C ⥤ C) :=
  { F : C ⥤ C | InEndofunctorSemigroup Δ F }

lemma endofunctorSemigroup_def (Δ : Set (C ⥤ C)) :
    endofunctorSemigroup Δ = { F : C ⥤ C | InEndofunctorSemigroup Δ F } := rfl

@[simp, grind =]
lemma mem_endofunctorSemigroup_iff {Δ : Set (C ⥤ C)} {F : C ⥤ C} :
    F ∈ endofunctorSemigroup Δ ↔ InEndofunctorSemigroup Δ F := Iff.rfl

/-- Every generator `δ ∈ Δ` belongs to `endofunctorSemigroup Δ`. -/
theorem endofunctorSemigroup.of {Δ : Set (C ⥤ C)} {δ : C ⥤ C} (h : δ ∈ Δ) :
    δ ∈ endofunctorSemigroup Δ :=
  InEndofunctorSemigroup.of h

/-- `endofunctorSemigroup Δ` is closed under functor composition `⋙`. -/
theorem endofunctorSemigroup.comp {Δ : Set (C ⥤ C)} {δ₁ δ₂ : C ⥤ C}
    (h₁ : δ₁ ∈ endofunctorSemigroup Δ) (h₂ : δ₂ ∈ endofunctorSemigroup Δ) :
    (δ₁ ⋙ δ₂) ∈ endofunctorSemigroup Δ :=
  InEndofunctorSemigroup.comp h₁ h₂

/-- Folded composition `δ₁ ⋙ ⋯ ⋙ δₙ` of a nonempty list of endofunctors `δ :: l`. -/
def composeEndofunctorList (δ : C ⥤ C) : List (C ⥤ C) → C ⥤ C
  | [] => δ
  | δ' :: l => δ ⋙ composeEndofunctorList δ' l

@[simp]
lemma composeEndofunctorList_nil (δ : C ⥤ C) : composeEndofunctorList δ [] = δ := rfl

@[simp]
lemma composeEndofunctorList_cons (δ δ' : C ⥤ C) (l : List (C ⥤ C)) :
    composeEndofunctorList δ (δ' :: l) = δ ⋙ composeEndofunctorList δ' l := rfl

private lemma composeEndofunctorList_append (δ₁ : C ⥤ C) (l₁ : List (C ⥤ C))
    (δ₂ : C ⥤ C) (l₂ : List (C ⥤ C)) :
    composeEndofunctorList δ₁ (l₁ ++ δ₂ :: l₂) =
      composeEndofunctorList δ₁ l₁ ⋙ composeEndofunctorList δ₂ l₂ := by
  induction l₁ generalizing δ₁ with
  | nil => rfl
  | cons d l ih => simp only [List.cons_append, composeEndofunctorList_cons, ih]; rfl

/-- Equivalence between membership in `endofunctorSemigroup Δ` and nonempty list compositions of
elements of `Δ`. -/
theorem mem_endofunctorSemigroup_iff_exists_list {Δ : Set (C ⥤ C)} {F : C ⥤ C} :
    F ∈ endofunctorSemigroup Δ ↔
      ∃ (δ : C ⥤ C) (l : List (C ⥤ C)), δ ∈ Δ ∧ (∀ δ' ∈ l, δ' ∈ Δ) ∧
        F = composeEndofunctorList δ l := by
  constructor
  · intro hF
    induction hF with
    | of h => exact ⟨_, [], h, by simp, rfl⟩
    | comp _ _ ih₁ ih₂ =>
      obtain ⟨δ₁, l₁, hδ₁, hl₁, rfl⟩ := ih₁
      obtain ⟨δ₂, l₂, hδ₂, hl₂, rfl⟩ := ih₂
      refine ⟨δ₁, l₁ ++ δ₂ :: l₂, hδ₁, ?_, (composeEndofunctorList_append δ₁ l₁ δ₂ l₂).symm⟩
      intro d hd
      simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with hd | rfl | hd
      · exact hl₁ d hd
      · exact hδ₂
      · exact hl₂ d hd
  · rintro ⟨δ, l, hδ, hl, rfl⟩
    induction l generalizing δ with
    | nil => exact endofunctorSemigroup.of hδ
    | cons δ' l ih =>
      exact endofunctorSemigroup.comp (endofunctorSemigroup.of hδ)
        (ih δ' (hl δ' List.mem_cons_self) fun d hd ↦ hl d (List.mem_cons_of_mem _ hd))

/-- Positive composition power `Nat.repeat (· ⋙ δ) m δ` (the `(m + 1)`-fold composition of `δ`)
belongs to `endofunctorSemigroup Δ` whenever `δ ∈ Δ`. -/
theorem repeat_mem_endofunctorSemigroup {Δ : Set (C ⥤ C)} {δ : C ⥤ C} (hδ : δ ∈ Δ) (m : ℕ) :
    Nat.repeat (· ⋙ δ) m δ ∈ endofunctorSemigroup Δ := by
  induction m with
  | zero => exact endofunctorSemigroup.of hδ
  | succ m ih => exact endofunctorSemigroup.comp ih (endofunctorSemigroup.of hδ)

/-- The `n`-fold composition iterate of an endofunctor `δ : C ⥤ C`, with
`functorIter δ 0 = 𝟭 C` and `functorIter δ (n + 1) = functorIter δ n ⋙ δ`. -/
def functorIter (δ : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | n + 1 => functorIter δ n ⋙ δ

@[simp]
lemma functorIter_zero (δ : C ⥤ C) : functorIter δ 0 = 𝟭 C := rfl

@[simp]
lemma functorIter_succ (δ : C ⥤ C) (n : ℕ) :
    functorIter δ (n + 1) = functorIter δ n ⋙ δ := rfl

@[simp]
lemma functorIter_succ_obj (δ : C ⥤ C) (n : ℕ) (x : C) :
    (functorIter δ (n + 1)).obj x = δ.obj ((functorIter δ n).obj x) := rfl

lemma functorIter_obj_eq_iterate (δ : C ⥤ C) (n : ℕ) (x : C) :
    (functorIter δ n).obj x = δ.obj^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [functorIter_succ_obj, Function.iterate_succ_apply', ih]

/-- For every `n ≥ 1`, the `n`-fold iterate `functorIter δ n` belongs to `endofunctorSemigroup Δ`
whenever `δ ∈ Δ`. -/
theorem pow_mem_endofunctorSemigroup {Δ : Set (C ⥤ C)} {δ : C ⥤ C} (hδ : δ ∈ Δ) {n : ℕ}
    (hn : 1 ≤ n) : functorIter δ n ∈ endofunctorSemigroup Δ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  suffices ∀ k : ℕ, functorIter δ (k + 1) ∈ endofunctorSemigroup Δ from this m
  intro k
  induction k with
  | zero =>
    change (𝟭 C ⋙ δ) ∈ endofunctorSemigroup Δ
    rw [Functor.id_comp]; exact endofunctorSemigroup.of hδ
  | succ k ih => exact endofunctorSemigroup.comp ih (endofunctorSemigroup.of hδ)

/-- Every endofunctor in `endofunctorSemigroup Δ` is frank if every generator in `Δ` is frank. -/
theorem IsFrank.of_mem_endofunctorSemigroup {Δ : Set (C ⥤ C)} {F : C ⥤ C}
    (hΔ : ∀ δ ∈ Δ, IsFrank δ) (hF : F ∈ endofunctorSemigroup Δ) : IsFrank F := by
  induction hF with
  | of h => exact hΔ _ h
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂

/-- Every endofunctor in `endofunctorSemigroup Δ` fulfills condition (P) if every generator in `Δ`
is frank and fulfills (P). -/
theorem FulfillsP.of_mem_endofunctorSemigroup {Δ : Set (C ⥤ C)} {F : C ⥤ C}
    (hΔ_frank : ∀ δ ∈ Δ, IsFrank δ) (hΔ_P : ∀ δ ∈ Δ, FulfillsP δ)
    (hF : F ∈ endofunctorSemigroup Δ) : FulfillsP F := by
  induction hF with
  | of h => exact hΔ_P _ h
  | comp h₁ _ ih₁ ih₂ =>
    exact FulfillsP.comp_of_isFrank (IsFrank.of_mem_endofunctorSemigroup hΔ_frank h₁) ih₁ ih₂

/-- Semigroup upper bound on pairwise Ramsey degrees: if every endofunctor in `Δ` is frank and
fulfills condition (P), then `rd(a, b) ≤ ⨅ δ ∈ ⟨Δ⟩, |δ(hom(a, b))|`. -/
theorem ramseyDegreePair_le_sInf_semigroup {Δ : Set (C ⥤ C)}
    (hΔ_frank : ∀ δ ∈ Δ, IsFrank δ) (hΔ_P : ∀ δ ∈ Δ, FulfillsP δ) (a b : C) :
    ramseyDegreePair a b ≤ ⨅ δ ∈ endofunctorSemigroup Δ, (functorHomImage δ a b).encard :=
  ramseyDegreePair_le_sInf (endofunctorSemigroup Δ) a b fun _ hδ ↦
    FulfillsP.of_mem_endofunctorSemigroup hΔ_frank hΔ_P hδ a b

/-- Semigroup upper bound on single-object Ramsey degrees: if every endofunctor in `Δ` is frank and
fulfills condition (P), then `rd(a) ≤ ⨆ b, ⨅ δ ∈ ⟨Δ⟩, |δ(hom(a, b))|`. -/
theorem ramseyDegree_le_iSup_sInf_semigroup {Δ : Set (C ⥤ C)}
    (hΔ_frank : ∀ δ ∈ Δ, IsFrank δ) (hΔ_P : ∀ δ ∈ Δ, FulfillsP δ) (a : C) :
    ramseyDegree a ≤ ⨆ b : C, ⨅ δ ∈ endofunctorSemigroup Δ, (functorHomImage δ a b).encard :=
  ramseyDegree_le_iSup_sInf (endofunctorSemigroup Δ) a fun _ hδ ↦
    (FulfillsP.of_mem_endofunctorSemigroup hΔ_frank hΔ_P hδ).atObj a

end Composition

/-! ### 5. Cross-Relatedness, Modeling, and R-Modeling -/

section Modeling

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F : Type u₄} [Category.{v₄} F]

/-- Objects `c₁, c₂, c₃ : C` and `d₁, d₂, d₃ : D` are cross-related by `(ϕ, ψ)` if there exists a
function `ζ : (d₁ ⟶ d₃) → (c₁ ⟶ c₃)` such that `ζ (ϕ (f, g) ≫ g) = f ≫ ψ g` for all
`f : c₁ ⟶ c₂` and `g : d₂ ⟶ d₃`. -/
def IsCrossRelatedBy (c₁ c₂ c₃ : C) (d₁ d₂ d₃ : D)
    (ϕ : (c₁ ⟶ c₂) × (d₂ ⟶ d₃) → (d₁ ⟶ d₂)) (ψ : (d₂ ⟶ d₃) → (c₂ ⟶ c₃)) : Prop :=
  ∃ ζ : (d₁ ⟶ d₃) → (c₁ ⟶ c₃), ∀ (f : c₁ ⟶ c₂) (g : d₂ ⟶ d₃), ζ (ϕ (f, g) ≫ g) = f ≫ ψ g

lemma isCrossRelatedBy_def (c₁ c₂ c₃ : C) (d₁ d₂ d₃ : D)
    (ϕ : (c₁ ⟶ c₂) × (d₂ ⟶ d₃) → (d₁ ⟶ d₂)) (ψ : (d₂ ⟶ d₃) → (c₂ ⟶ c₃)) :
    IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ =
      ∃ ζ : (d₁ ⟶ d₃) → (c₁ ⟶ c₃),
        ∀ (f : c₁ ⟶ c₂) (g : d₂ ⟶ d₃), ζ (ϕ (f, g) ≫ g) = f ≫ ψ g := rfl

@[simp, grind =]
lemma isCrossRelatedBy_iff {c₁ c₂ c₃ : C} {d₁ d₂ d₃ : D}
    {ϕ : (c₁ ⟶ c₂) × (d₂ ⟶ d₃) → (d₁ ⟶ d₂)} {ψ : (d₂ ⟶ d₃) → (c₂ ⟶ c₃)} :
    IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ ↔
      ∃ ζ : (d₁ ⟶ d₃) → (c₁ ⟶ c₃),
        ∀ (f : c₁ ⟶ c₂) (g : d₂ ⟶ d₃), ζ (ϕ (f, g) ≫ g) = f ≫ ψ g := Iff.rfl

/-- Objects `c₁, c₂, c₃ : C` and `d₁, d₂, d₃ : D` are cross-related if they are cross-related by
some pair of maps `(ϕ, ψ)`. -/
def IsCrossRelated (c₁ c₂ c₃ : C) (d₁ d₂ d₃ : D) : Prop :=
  ∃ ϕ ψ, IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ

lemma isCrossRelated_def (c₁ c₂ c₃ : C) (d₁ d₂ d₃ : D) :
    IsCrossRelated c₁ c₂ c₃ d₁ d₂ d₃ = ∃ ϕ ψ, IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ := rfl

@[simp, grind =]
lemma isCrossRelated_iff {c₁ c₂ c₃ : C} {d₁ d₂ d₃ : D} :
    IsCrossRelated c₁ c₂ c₃ d₁ d₂ d₃ ↔ ∃ ϕ ψ, IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ := Iff.rfl

/-- Necessity of the functional-dependency condition `ϕ(f, g) ≫ g = ϕ(f', g') ≫ g' →
f ≫ ψ(g) = f' ≫ ψ(g')` for `IsCrossRelatedBy`. -/
theorem IsCrossRelatedBy.eq_of_comp_eq {c₁ c₂ c₃ : C} {d₁ d₂ d₃ : D}
    {ϕ : (c₁ ⟶ c₂) × (d₂ ⟶ d₃) → (d₁ ⟶ d₂)} {ψ : (d₂ ⟶ d₃) → (c₂ ⟶ c₃)}
    (h : IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ)
    {f f' : c₁ ⟶ c₂} {g g' : d₂ ⟶ d₃} (heq : ϕ (f, g) ≫ g = ϕ (f', g') ≫ g') :
    f ≫ ψ g = f' ≫ ψ g' := by
  obtain ⟨ζ, hζ⟩ := h; rw [← hζ f g, ← hζ f' g', heq]

/-- Equational criterion for cross-relatedness without mentioning `ζ`: if `ϕ (f, g) ≫ g` uniquely
determines `f ≫ ψ g` and either `d₁ ⟶ d₃` is empty or `c₁ ⟶ c₃` is nonempty, then `c₁, c₂, c₃` and
`d₁, d₂, d₃` are cross-related by `(ϕ, ψ)`. -/
theorem isCrossRelatedBy_of_eq_imp {c₁ c₂ c₃ : C} {d₁ d₂ d₃ : D}
    {ϕ : (c₁ ⟶ c₂) × (d₂ ⟶ d₃) → (d₁ ⟶ d₂)} {ψ : (d₂ ⟶ d₃) → (c₂ ⟶ c₃)}
    (h_ne : IsEmpty (d₁ ⟶ d₃) ∨ Nonempty (c₁ ⟶ c₃))
    (h_imp : ∀ (f f' : c₁ ⟶ c₂) (g g' : d₂ ⟶ d₃),
      ϕ (f, g) ≫ g = ϕ (f', g') ≫ g' → f ≫ ψ g = f' ≫ ψ g') :
    IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ := by
  rcases h_ne with hemp | hne_c
  · exact ⟨fun k ↦ hemp.elim k, fun f g ↦ hemp.elim (ϕ (f, g) ≫ g)⟩
  · classical
    refine ⟨fun k ↦
      if hk : ∃ p : (c₁ ⟶ c₂) × (d₂ ⟶ d₃), ϕ p ≫ p.2 = k then
        hk.choose.1 ≫ ψ hk.choose.2
      else hne_c.some, fun f g ↦ ?_⟩
    have hk : ∃ p : (c₁ ⟶ c₂) × (d₂ ⟶ d₃), ϕ p ≫ p.2 = ϕ (f, g) ≫ g := ⟨(f, g), rfl⟩
    simp only [hk, ↓reduceDIte]
    exact h_imp hk.choose.1 f hk.choose.2 g hk.choose_spec

/-- Full characterization of `IsCrossRelatedBy` via the functional-dependency condition together
with `IsEmpty (d₁ ⟶ d₃) ∨ Nonempty (c₁ ⟶ c₃)`. -/
theorem isCrossRelatedBy_iff_eq_imp {c₁ c₂ c₃ : C} {d₁ d₂ d₃ : D}
    {ϕ : (c₁ ⟶ c₂) × (d₂ ⟶ d₃) → (d₁ ⟶ d₂)} {ψ : (d₂ ⟶ d₃) → (c₂ ⟶ c₃)} :
    IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ ↔
      (IsEmpty (d₁ ⟶ d₃) ∨ Nonempty (c₁ ⟶ c₃)) ∧
        ∀ (f f' : c₁ ⟶ c₂) (g g' : d₂ ⟶ d₃),
          ϕ (f, g) ≫ g = ϕ (f', g') ≫ g' → f ≫ ψ g = f' ≫ ψ g' := by
  constructor
  · intro h
    refine ⟨?_, fun f f' g g' heq ↦ h.eq_of_comp_eq heq⟩
    obtain ⟨ζ, -⟩ := h
    exact (isEmpty_or_nonempty (d₁ ⟶ d₃)).imp id fun hne_d ↦ ⟨ζ hne_d.some⟩
  · exact fun ⟨h_ne, h_imp⟩ ↦ isCrossRelatedBy_of_eq_imp h_ne h_imp

/-- A functor `γ : C ⥤ E` at `c₁, c₂` is modeled by `δ : D ⥤ F` at `d₁, d₂` if for every `d₃ : D`,
there exists `c₃ : C` and maps `(ϕ, ψ)` cross-relating `c₁, c₂, c₃` and `d₁, d₂, d₃` such that
`γ.map f = γ.map f' → δ.map (ϕ (f, g)) = δ.map (ϕ (f', g))` for all `f, f' : c₁ ⟶ c₂` and
`g : d₂ ⟶ d₃`. -/
def IsModeledBy (γ : C ⥤ E) (c₁ c₂ : C) (δ : D ⥤ F) (d₁ d₂ : D) : Prop :=
  ∀ d₃ : D, ∃ c₃ : C, ∃ ϕ ψ,
    IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ ∧
      ∀ (f f' : c₁ ⟶ c₂) (g : d₂ ⟶ d₃),
        γ.map f = γ.map f' → δ.map (ϕ (f, g)) = δ.map (ϕ (f', g))

lemma isModeledBy_def (γ : C ⥤ E) (c₁ c₂ : C) (δ : D ⥤ F) (d₁ d₂ : D) :
    IsModeledBy γ c₁ c₂ δ d₁ d₂ =
      ∀ d₃ : D, ∃ c₃ : C, ∃ ϕ ψ,
        IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ ∧
          ∀ (f f' : c₁ ⟶ c₂) (g : d₂ ⟶ d₃),
            γ.map f = γ.map f' → δ.map (ϕ (f, g)) = δ.map (ϕ (f', g)) := rfl

@[simp, grind =]
lemma isModeledBy_iff {γ : C ⥤ E} {c₁ c₂ : C} {δ : D ⥤ F} {d₁ d₂ : D} :
    IsModeledBy γ c₁ c₂ δ d₁ d₂ ↔
      ∀ d₃ : D, ∃ c₃ : C, ∃ ϕ ψ,
        IsCrossRelatedBy c₁ c₂ c₃ d₁ d₂ d₃ ϕ ψ ∧
          ∀ (f f' : c₁ ⟶ c₂) (g : d₂ ⟶ d₃),
            γ.map f = γ.map f' → δ.map (ϕ (f, g)) = δ.map (ϕ (f', g)) := Iff.rfl

/-- Transfer of condition (P) through modeling: if `γ` at `a, b` is modeled by `δ` at `d₁, d₂` and
`δ` fulfills condition (P) at `d₁, d₂`, then `γ` fulfills condition (P) at `a, b`. -/
theorem FulfillsPAtPair.of_isModeledBy {γ : C ⥤ E} {a b : C} {δ : D ⥤ F} {d₁ d₂ : D}
    (hmod : IsModeledBy γ a b δ d₁ d₂) (hP : FulfillsPAtPair δ d₁ d₂) :
    FulfillsPAtPair γ a b := by
  intro r
  obtain ⟨d₃, hd₃⟩ := hP r
  obtain ⟨c, ϕ, ψ, ⟨ζ, hζ⟩, hcompat⟩ := hmod d₃
  refine ⟨c, fun χ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hd₃ (χ ∘ ζ)
  refine ⟨ψ g, fun f f' hff' ↦ ?_⟩
  simpa only [Function.comp_apply, hζ] using hg (ϕ (f, g)) (ϕ (f', g)) (hcompat f f' g hff')

/-- A pair of objects `c₁, c₂ : C` is R-modeled by `d₁, d₂ : D` if for every `d₃ : D`, there exists
`c₃ : C` such that `c₁, c₂, c₃` and `d₁, d₂, d₃` are cross-related. -/
def IsRModeledBy (c₁ c₂ : C) (d₁ d₂ : D) : Prop :=
  ∀ d₃ : D, ∃ c₃ : C, IsCrossRelated c₁ c₂ c₃ d₁ d₂ d₃

lemma isRModeledBy_def (c₁ c₂ : C) (d₁ d₂ : D) :
    IsRModeledBy c₁ c₂ d₁ d₂ = ∀ d₃ : D, ∃ c₃ : C, IsCrossRelated c₁ c₂ c₃ d₁ d₂ d₃ := rfl

@[simp, grind =]
lemma isRModeledBy_iff {c₁ c₂ : C} {d₁ d₂ : D} :
    IsRModeledBy c₁ c₂ d₁ d₂ ↔ ∀ d₃ : D, ∃ c₃ : C, IsCrossRelated c₁ c₂ c₃ d₁ d₂ d₃ := Iff.rfl

/-- Any modeling relation between functors induces R-modeling on the underlying object pairs. -/
theorem IsModeledBy.isRModeledBy {γ : C ⥤ E} {c₁ c₂ : C} {δ : D ⥤ F} {d₁ d₂ : D}
    (h : IsModeledBy γ c₁ c₂ δ d₁ d₂) : IsRModeledBy c₁ c₂ d₁ d₂ := fun d₃ ↦
  let ⟨c₃, ϕ, ψ, hcr, _⟩ := h d₃; ⟨c₃, ϕ, ψ, hcr⟩

/-- Transfer of `HasRamseyDegreeBound` along R-modeling. -/
theorem HasRamseyDegreeBound.of_isRModeledBy {a b : C} {d₁ d₂ : D} {k : ℕ}
    (hmod : IsRModeledBy a b d₁ d₂) (hk : HasRamseyDegreeBound d₁ d₂ k) :
    HasRamseyDegreeBound a b k := by
  intro r
  obtain ⟨d₃, hd₃⟩ := hk r
  obtain ⟨c, ϕ, ψ, ζ, hζ⟩ := hmod d₃
  refine ⟨c, fun χ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hd₃ (χ ∘ ζ)
  have hsub : Set.range (fun f : a ⟶ b ↦ χ (f ≫ ψ g)) ⊆
      Set.range (fun h : d₁ ⟶ d₂ ↦ (χ ∘ ζ) (h ≫ g)) := by
    rintro _ ⟨f, rfl⟩; exact ⟨ϕ (f, g), by simp [hζ]⟩
  exact ⟨ψ g, (Set.encard_le_encard hsub).trans hg⟩

/-- Monotonicity of pairwise Ramsey degrees under R-modeling: if `a, b` is R-modeled by `d₁, d₂`,
then `rd(a, b) ≤ rd(d₁, d₂)`. -/
theorem ramseyDegreePair_le_of_isRModeledBy {a b : C} {d₁ d₂ : D}
    (h : IsRModeledBy a b d₁ d₂) :
    ramseyDegreePair a b ≤ ramseyDegreePair d₁ d₂ := by
  rcases eq_top_or_lt_top (ramseyDegreePair d₁ d₂) with htop | hlt
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hk, ramseyDegreePair_le_coe_iff]
    exact (ramseyDegreePair_le_coe_iff.mp (le_of_eq hk.symm)).of_isRModeledBy h

end Modeling

end Papers.arxiv_2205_10446
