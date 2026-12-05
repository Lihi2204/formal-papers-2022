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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2205_10446.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Condition (FP), the Subset Category `R`, and Classical Ramsey Theory

This module formalizes Condition (FP), the local-to-global implication from Condition (FP) to
Condition (P), the semigroup Ramsey-degree bounds under Condition (FP) (together with a
counterexample to the literal pointwise-only hypothesis and two sharp repaired theorems), the
finite-subset category `R` with its truncation endofunctor `∂_R`, and the derivation of the
classical finite Ramsey theorem from Sławomir Solecki, *Finite Ramsey theory through category
theory* (`arXiv:2205.10446v1`), proved under standard Lean axioms:

1. **Condition (FP)**: morphism fibers `homFiber` (`\mathrm{hom}(a, b)_h`), `FulfillsFPAtPair`,
   `FulfillsFPAt`, `FulfillsFP`, `Finset` reformulation `fulfillsFPAtPair_iff_finset`, and
   injective-map sufficient condition `fulfillsFPAtPair_of_injective_map`.
2. **Condition (FP) implies Condition (P)**: `FulfillsFPAt.fulfillsPAtPair`,
   `FulfillsFPAt.fulfillsPAt`, and `FulfillsFP.fulfillsP`.
3. **Semigroup Ramsey-degree bounds under Condition (FP)**: explicit counterexample category
   `LpesCounterCat` and frank endofunctor `lpesCounterFunctor` refuting the pointwise-only
   semigroup bound (`not_ramseyDegreePair_le_sInf_semigroup_of_pointwise_fp`), together with the
   sharp orbit-repaired bound `ramseyDegreePair_le_sInf_semigroup_of_fulfillsFPAt_orbit` and the
   global-(FP) bound `ramseyDegreePair_le_sInf_semigroup_of_fulfillsFP`.
4. **Finite-subset category `CatR`, truncation functor `partialR`, and classical Ramsey**:
   `CatR`, `CatRHom`, `partialR`, `isFrank_partialR`, `fulfillsFP_partialR`, `fulfillsP_partialR`,
   `ramseyDegreePair_catR_le_one`, `isRamseyCategory_catR`, and `classical_ramsey`.

## Main declarations

- `Papers.«arxiv-2205.10446».homFiber`, `Papers.«arxiv-2205.10446».FulfillsFPAtPair`,
  `Papers.«arxiv-2205.10446».FulfillsFPAt`, `Papers.«arxiv-2205.10446».FulfillsFP`,
  `Papers.«arxiv-2205.10446».fulfillsFPAtPair_iff_finset`
- `Papers.«arxiv-2205.10446».FulfillsFPAt.fulfillsPAtPair`,
  `Papers.«arxiv-2205.10446».FulfillsFP.fulfillsP`
- `Papers.«arxiv-2205.10446».LpesCounterCat`, `Papers.«arxiv-2205.10446».lpesCounterFunctor`,
  `Papers.«arxiv-2205.10446».not_ramseyDegreePair_le_sInf_semigroup_of_pointwise_fp`,
  `Papers.«arxiv-2205.10446».ramseyDegreePair_le_sInf_semigroup_of_fulfillsFPAt_orbit`,
  `Papers.«arxiv-2205.10446».ramseyDegreePair_le_sInf_semigroup_of_fulfillsFP`
- `Papers.«arxiv-2205.10446».CatR`, `Papers.«arxiv-2205.10446».CatRHom`,
  `Papers.«arxiv-2205.10446».partialR`, `Papers.«arxiv-2205.10446».isFrank_partialR`,
  `Papers.«arxiv-2205.10446».fulfillsFP_partialR`, `Papers.«arxiv-2205.10446».fulfillsP_partialR`,
  `Papers.«arxiv-2205.10446».ramseyDegreePair_catR_le_one`,
  `Papers.«arxiv-2205.10446».isRamseyCategory_catR`,
  `Papers.«arxiv-2205.10446».classical_ramsey`

## Source correspondence

- Section 2.4 Example 3 (`main.tex:448–488`): `CatR`, `CatRHom`, `partialR`, `isFrank_partialR`.
- Section 4.1, Definition 18 (`main.tex:1197–1244`): `homFiber`, `FulfillsFPAtPair`, `FulfillsFPAt`,
  `FulfillsFP`, `fulfillsFPAtPair_iff_finset`.
- Section 4.2, Lemma 19 (`\label{L:ramram}`, `main.tex:1252–1310`): `fulfillsFP_partialR`,
  `fulfillsP_partialR`.
- Section 4.3, Theorem 20 (`\label{T:lpp}`, `main.tex:1320–1418`):
  `FulfillsFPAt.fulfillsPAtPair`, `FulfillsFPAt.fulfillsPAt`, `FulfillsFP.fulfillsP`.
- Section 4.3, Corollary 21 (`\label{C:lpes}`, `main.tex:1423–1429`):
  `LpesCounterCat`, `lpesCounterFunctor`,
  `not_ramseyDegreePair_le_sInf_semigroup_of_pointwise_fp`,
  `ramseyDegreePair_le_sInf_semigroup_of_fulfillsFPAt_orbit`,
  `ramseyDegreePair_le_sInf_semigroup_of_fulfillsFP`.
- Section 4.3, Corollary 22 (`main.tex:1434–1447`): `encard_functorHomImage_repeat_partialR_le_one`,
  `encard_functorHomImage_partialR_zero_le_one`, `ramseyDegreePair_catR_le_one`,
  `isRamseyCategory_catR`, `classical_ramsey`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10446

open CategoryTheory

universe u₁ v₁ u₂ v₂

/-! ### 1. Condition (FP) -/

section ConditionFP

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The fiber `\mathrm{hom}(a, b)_h = {f : a ⟶ b | δ.map f = h}` of morphisms in `a ⟶ b` mapped to
`h : δ.obj a ⟶ δ.obj b` by `δ : C ⥤ D`. -/
def homFiber (δ : C ⥤ D) (a b : C) (h : δ.obj a ⟶ δ.obj b) : Set (a ⟶ b) :=
  { f : a ⟶ b | δ.map f = h }

lemma homFiber_def (δ : C ⥤ D) (a b : C) (h : δ.obj a ⟶ δ.obj b) :
    homFiber δ a b h = { f : a ⟶ b | δ.map f = h } := rfl

@[simp, grind =]
lemma mem_homFiber {δ : C ⥤ D} {a b : C} {h : δ.obj a ⟶ δ.obj b} {f : a ⟶ b} :
    f ∈ homFiber δ a b h ↔ δ.map f = h := Iff.rfl

/-- A functor `δ : C ⥤ D` fulfills Condition (FP) at `a, b : C` if for every `r : ℕ` and every
finite nonempty subset `s ⊆ δ(\mathrm{hom}(a, b))`, there exist `c : C`, `f' ∈ s`, and
`g' ∈ δ(\mathrm{hom}(b, c))` such that for every `r`-coloring `χ : (a ⟶ c) → Fin r`, there exists
`g : b ⟶ c` making `{f ≫ g | f ∈ homFiber δ a b f'}` `χ`-monochromatic and satisfying
`e ≫ δ.map g = e ≫ g'` for every `e ∈ s`. -/
def FulfillsFPAtPair (δ : C ⥤ D) (a b : C) : Prop :=
  ∀ (r : ℕ) (s : Set (δ.obj a ⟶ δ.obj b)),
    s.Finite → s.Nonempty → s ⊆ functorHomImage δ a b →
      ∃ (c : C) (f' : δ.obj a ⟶ δ.obj b) (g' : δ.obj b ⟶ δ.obj c),
        f' ∈ s ∧ g' ∈ functorHomImage δ b c ∧
          ∀ χ : (a ⟶ c) → Fin r, ∃ g : b ⟶ c,
            (∀ f₁ ∈ homFiber δ a b f', ∀ f₂ ∈ homFiber δ a b f',
              χ (f₁ ≫ g) = χ (f₂ ≫ g)) ∧
            (∀ e ∈ s, e ≫ δ.map g = e ≫ g')

lemma fulfillsFPAtPair_def (δ : C ⥤ D) (a b : C) :
    FulfillsFPAtPair δ a b =
      ∀ (r : ℕ) (s : Set (δ.obj a ⟶ δ.obj b)),
        s.Finite → s.Nonempty → s ⊆ functorHomImage δ a b →
          ∃ (c : C) (f' : δ.obj a ⟶ δ.obj b) (g' : δ.obj b ⟶ δ.obj c),
            f' ∈ s ∧ g' ∈ functorHomImage δ b c ∧
              ∀ χ : (a ⟶ c) → Fin r, ∃ g : b ⟶ c,
                (∀ f₁ ∈ homFiber δ a b f', ∀ f₂ ∈ homFiber δ a b f',
                  χ (f₁ ≫ g) = χ (f₂ ≫ g)) ∧
                (∀ e ∈ s, e ≫ δ.map g = e ≫ g') := rfl

@[simp, grind =]
lemma fulfillsFPAtPair_iff {δ : C ⥤ D} {a b : C} :
    FulfillsFPAtPair δ a b ↔
      ∀ (r : ℕ) (s : Set (δ.obj a ⟶ δ.obj b)),
        s.Finite → s.Nonempty → s ⊆ functorHomImage δ a b →
          ∃ (c : C) (f' : δ.obj a ⟶ δ.obj b) (g' : δ.obj b ⟶ δ.obj c),
            f' ∈ s ∧ g' ∈ functorHomImage δ b c ∧
              ∀ χ : (a ⟶ c) → Fin r, ∃ g : b ⟶ c,
                (∀ f₁ ∈ homFiber δ a b f', ∀ f₂ ∈ homFiber δ a b f',
                  χ (f₁ ≫ g) = χ (f₂ ≫ g)) ∧
                (∀ e ∈ s, e ≫ δ.map g = e ≫ g') := Iff.rfl

/-- Reformulation of `FulfillsFPAtPair` quantifying over nonempty `Finset`s contained in
`functorHomImage δ a b`. -/
theorem fulfillsFPAtPair_iff_finset {δ : C ⥤ D} {a b : C} :
    FulfillsFPAtPair δ a b ↔
      ∀ (r : ℕ) (s : Finset (δ.obj a ⟶ δ.obj b)),
        s.Nonempty → (↑s : Set (δ.obj a ⟶ δ.obj b)) ⊆ functorHomImage δ a b →
          ∃ (c : C) (f' : δ.obj a ⟶ δ.obj b) (g' : δ.obj b ⟶ δ.obj c),
            f' ∈ s ∧ g' ∈ functorHomImage δ b c ∧
              ∀ χ : (a ⟶ c) → Fin r, ∃ g : b ⟶ c,
                (∀ f₁ ∈ homFiber δ a b f', ∀ f₂ ∈ homFiber δ a b f',
                  χ (f₁ ≫ g) = χ (f₂ ≫ g)) ∧
                (∀ e ∈ s, e ≫ δ.map g = e ≫ g') := by
  constructor
  · intro hFP r s hs_ne hs_sub
    obtain ⟨c, f', g', hf', hg', hχ⟩ :=
      hFP r (↑s) s.finite_toSet (Finset.coe_nonempty.mpr hs_ne) hs_sub
    exact ⟨c, f', g', Finset.mem_coe.mp hf', hg', hχ⟩
  · intro hFP r s hs_fin hs_ne hs_sub
    classical
    have hS_sub : (↑hs_fin.toFinset : Set (δ.obj a ⟶ δ.obj b)) ⊆ functorHomImage δ a b := by
      rwa [hs_fin.coe_toFinset]
    obtain ⟨c, f', g', hf', hg', hχ⟩ := hFP r hs_fin.toFinset (hs_fin.toFinset_nonempty.mpr hs_ne)
      hS_sub
    refine ⟨c, f', g', hs_fin.mem_toFinset.mp hf', hg', fun χ ↦ ?_⟩
    obtain ⟨g, hmono, heq⟩ := hχ χ
    exact ⟨g, hmono, fun e he ↦ heq e (hs_fin.mem_toFinset.mpr he)⟩

/-- A functor `δ : C ⥤ D` fulfills Condition (FP) at `a : C` if it fulfills Condition (FP) at
`a, b` for every `b : C`. -/
def FulfillsFPAt (δ : C ⥤ D) (a : C) : Prop := ∀ b : C, FulfillsFPAtPair δ a b

lemma fulfillsFPAt_def (δ : C ⥤ D) (a : C) :
    FulfillsFPAt δ a = ∀ b : C, FulfillsFPAtPair δ a b := rfl

@[simp, grind =]
lemma fulfillsFPAt_iff {δ : C ⥤ D} {a : C} :
    FulfillsFPAt δ a ↔ ∀ b : C, FulfillsFPAtPair δ a b := Iff.rfl

/-- A functor `δ : C ⥤ D` fulfills Condition (FP) if it fulfills Condition (FP) at `a, b` for all
`a, b : C`. -/
def FulfillsFP (δ : C ⥤ D) : Prop := ∀ a b : C, FulfillsFPAtPair δ a b

lemma fulfillsFP_def (δ : C ⥤ D) : FulfillsFP δ = ∀ a b : C, FulfillsFPAtPair δ a b := rfl

@[simp, grind =]
lemma fulfillsFP_iff {δ : C ⥤ D} : FulfillsFP δ ↔ ∀ a b : C, FulfillsFPAtPair δ a b := Iff.rfl

lemma FulfillsFP.atObj {δ : C ⥤ D} (h : FulfillsFP δ) (a : C) : FulfillsFPAt δ a := fun b ↦ h a b

/-- Whenever `f ↦ δ.map f` is injective on `a ⟶ b`, every fiber `homFiber δ a b f'` is a
subsingleton, so `δ` fulfills Condition (FP) at `a, b` (witnessed by `c = b` and `g = 𝟙 b`). -/
theorem fulfillsFPAtPair_of_injective_map {δ : C ⥤ D} {a b : C}
    (hinj : Function.Injective (fun f : a ⟶ b ↦ δ.map f)) : FulfillsFPAtPair δ a b := by
  intro r s _ hs_ne _
  refine ⟨b, hs_ne.some, δ.map (𝟙 b), hs_ne.some_mem, ⟨𝟙 b, rfl⟩,
    fun χ ↦ ⟨𝟙 b, ?_, fun _ _ ↦ rfl⟩⟩
  intro f₁ hf₁ f₂ hf₂
  rw [hinj ((mem_homFiber.mp hf₁).trans (mem_homFiber.mp hf₂).symm)]

end ConditionFP

/-! ### 2. Condition (FP) Implies Condition (P) -/

section FPImpliesP

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Recursive fiber-monochromaticity step along finite subsets `T ⊆ δ(\mathrm{hom}(a, b))` of size
at most `n`. -/
private lemma fulfillsPAtPair_aux {δ : C ⥤ D} {a : C} (hFP : FulfillsFPAt δ a) (n : ℕ) :
    ∀ {b : C} (T : Set (δ.obj a ⟶ δ.obj b)),
      T.Finite → T ⊆ functorHomImage δ a b → T.ncard ≤ n →
        ∀ r : ℕ, ∃ c : C, ∀ χ : (a ⟶ c) → Fin r,
          ∃ g : b ⟶ c, ∀ e ∈ T, ∀ f₁ ∈ homFiber δ a b e, ∀ f₂ ∈ homFiber δ a b e,
            χ (f₁ ≫ g) = χ (f₂ ≫ g) := by
  induction n with
  | zero =>
    intro b T hT_fin _ hT_card _
    rw [(Set.ncard_eq_zero hT_fin).mp (Nat.eq_zero_of_le_zero hT_card)]
    exact ⟨b, fun _ ↦ ⟨𝟙 b, fun _ he ↦ False.elim he⟩⟩
  | succ n ih =>
    intro b T hT_fin hT_sub hT_card r
    rcases T.eq_empty_or_nonempty with rfl | hT_ne
    · exact ⟨b, fun _ ↦ ⟨𝟙 b, fun _ he ↦ False.elim he⟩⟩
    · obtain ⟨c₁, f', g', hf'_mem, hg'_mem, hFP_step⟩ := hFP b r T hT_fin hT_ne hT_sub
      let T' : Set (δ.obj a ⟶ δ.obj c₁) := (fun e ↦ e ≫ g') '' (T \ {f'})
      have hT'_sub : T' ⊆ functorHomImage δ a c₁ := by
        rintro _ ⟨e, ⟨he_T, -⟩, rfl⟩
        obtain ⟨f₀, rfl⟩ := mem_functorHomImage.mp (hT_sub he_T)
        obtain ⟨h₀, rfl⟩ := mem_functorHomImage.mp hg'_mem
        exact mem_functorHomImage.mpr ⟨f₀ ≫ h₀, δ.map_comp f₀ h₀⟩
      have hT'_card : T'.ncard ≤ n := by
        have h_ins : insert f' (T \ {f'}) = T :=
          Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hf'_mem)
        have h_diff_card : T.ncard = (T \ {f'}).ncard + 1 := by
          nth_rw 1 [← h_ins]; exact Set.ncard_insert_of_notMem (by simp) hT_fin.sdiff
        have h_img : T'.ncard ≤ (T \ {f'}).ncard := Set.ncard_image_le hT_fin.sdiff
        omega
      obtain ⟨c, hc⟩ := ih T' (hT_fin.sdiff.image _) hT'_sub hT'_card r
      refine ⟨c, fun χ ↦ ?_⟩
      obtain ⟨g₂, hg₂⟩ := hc χ
      obtain ⟨g₁, hmono₁, heq₁⟩ := hFP_step (fun k ↦ χ (k ≫ g₂))
      refine ⟨g₁ ≫ g₂, fun e he_T f₁ hf₁ f₂ hf₂ ↦ ?_⟩
      by_cases hef' : e = f'
      · subst hef'; simpa only [Category.assoc] using hmono₁ f₁ hf₁ f₂ hf₂
      · have hk₁ : f₁ ≫ g₁ ∈ homFiber δ a c₁ (e ≫ g') := by
          rw [mem_homFiber, δ.map_comp, mem_homFiber.mp hf₁, heq₁ e he_T]
        have hk₂ : f₂ ≫ g₁ ∈ homFiber δ a c₁ (e ≫ g') := by
          rw [mem_homFiber, δ.map_comp, mem_homFiber.mp hf₂, heq₁ e he_T]
        simpa only [Category.assoc] using
          hg₂ (e ≫ g') ⟨e, ⟨he_T, hef'⟩, rfl⟩ (f₁ ≫ g₁) hk₁ (f₂ ≫ g₁) hk₂

/-- Local-to-global principle: if `δ : C ⥤ D` fulfills Condition (FP) at `a : C`, then `δ` fulfills
Condition (P) at `a, b` for every `b : C` with `δ(\mathrm{hom}(a, b))` finite. -/
theorem FulfillsFPAt.fulfillsPAtPair {δ : C ⥤ D} {a b : C}
    (hFP : FulfillsFPAt δ a) (hfin : (functorHomImage δ a b).Finite) :
    FulfillsPAtPair δ a b := by
  rw [fulfillsPAtPair_iff]
  intro r
  obtain ⟨c, hc⟩ := fulfillsPAtPair_aux hFP (functorHomImage δ a b).ncard
    (functorHomImage δ a b) hfin Set.Subset.rfl le_rfl r
  refine ⟨c, fun χ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hc χ
  exact ⟨g, fun f₁ f₂ heq ↦ hg (δ.map f₁) (mem_functorHomImage.mpr ⟨f₁, rfl⟩) f₁ rfl f₂ heq.symm⟩

/-- If `δ : C ⥤ D` fulfills Condition (FP) at `a : C` and `δ(\mathrm{hom}(a, b))` is finite for
every `b : C`, then `δ` fulfills Condition (P) at `a`. -/
theorem FulfillsFPAt.fulfillsPAt {δ : C ⥤ D} {a : C}
    (hFP : FulfillsFPAt δ a) (hfin : ∀ b : C, (functorHomImage δ a b).Finite) :
    FulfillsPAt δ a :=
  fulfillsPAt_iff.mpr fun b ↦ hFP.fulfillsPAtPair (hfin b)

/-- If `δ : C ⥤ D` fulfills Condition (FP) and all hom-types in `C` are finite, then `δ` fulfills
Condition (P). -/
theorem FulfillsFP.fulfillsP {δ : C ⥤ D} [∀ x y : C, Finite (x ⟶ y)]
    (hFP : FulfillsFP δ) : FulfillsP δ :=
  fulfillsP_iff.mpr fun a b ↦
    (hFP.atObj a).fulfillsPAtPair (by rw [functorHomImage_def]; exact Set.finite_range _)

end FPImpliesP

/-! ### 3. Counterexample to Pointwise-Only Semigroup Bound and Sharp Repaired Bounds -/

section SemigroupBoundsAndErratum

/-- Object carrier of the counterexample category `LpesCounterCat`, indexed by integers `ℤ`. -/
@[ext]
structure LpesCounterCat where
  /-- Underlying integer coordinate of an object of `LpesCounterCat`. -/
  val : ℤ

/-- Morphisms in `LpesCounterCat`: empty for `x > y`, singleton (`tag = false`) for `x = y` and for
`x < y` with `0 < x`, and binary (`tag ∈ {false, true}`) for `x < y` with `x ≤ 0`. -/
@[ext]
structure LpesCounterHom (x y : LpesCounterCat) where
  /-- Boolean label distinguishing the two morphisms when `x < y` and `x ≤ 0`. -/
  tag : Bool
  /-- Existence of a morphism requires `x.val ≤ y.val`. -/
  le_val : x.val ≤ y.val
  /-- Whenever `x = y` or `0 < x`, the unique morphism has `tag = false`. -/
  tag_eq_false : x.val = y.val ∨ 0 < x.val → tag = false

/-- Identity morphism on `x : LpesCounterCat`. -/
def LpesCounterHom.id (x : LpesCounterCat) : LpesCounterHom x x where
  tag := false
  le_val := le_rfl
  tag_eq_false _ := rfl

/-- Composition of morphisms in `LpesCounterCat`, acting as first projection on `tag` whenever
`x.val < y.val`. -/
def LpesCounterHom.comp {x y z : LpesCounterCat}
    (f : LpesCounterHom x y) (g : LpesCounterHom y z) : LpesCounterHom x z where
  tag := if x.val = y.val then g.tag else f.tag
  le_val := le_trans f.le_val g.le_val
  tag_eq_false h := by
    have := f.le_val; have := g.le_val
    split_ifs with hxy <;> [exact g.tag_eq_false (by omega); exact f.tag_eq_false (by omega)]

instance : Category LpesCounterCat where
  Hom := LpesCounterHom
  id := LpesCounterHom.id
  comp := LpesCounterHom.comp
  id_comp _ := by ext; simp [LpesCounterHom.comp]
  comp_id f := by
    ext; dsimp [LpesCounterHom.comp, LpesCounterHom.id]
    split_ifs with hxy <;> [exact (f.tag_eq_false (Or.inl hxy)).symm; rfl]
  assoc f g _ := by
    ext; have := f.le_val; have := g.le_val
    dsimp [LpesCounterHom.comp]; split_ifs <;> first | rfl | omega

/-- Every hom-type in `LpesCounterCat` embeds into `Bool` and therefore has size at most `2`. -/
instance (x y : LpesCounterCat) : Finite (x ⟶ y) :=
  Finite.of_injective LpesCounterHom.tag fun _ _ ↦ LpesCounterHom.ext

/-- Action of the shift endofunctor `x ↦ x + 1` on morphisms of `LpesCounterCat`. -/
def lpesCounterMap {x y : LpesCounterCat} (f : x ⟶ y) :
    LpesCounterCat.mk (x.val + 1) ⟶ LpesCounterCat.mk (y.val + 1) where
  tag := if x.val + 1 ≤ 0 then f.tag else false
  le_val := by have := f.le_val; dsimp; omega
  tag_eq_false h := by
    dsimp at h; split_ifs with hx1 <;> [exact f.tag_eq_false (by omega); rfl]

/-- The shift endofunctor `x ↦ x + 1` on `LpesCounterCat`, which preserves binary labels on
strictly negative coordinates and collapses `0 ⟶ y` onto `1 ⟶ y + 1`. -/
def lpesCounterFunctor : LpesCounterCat ⥤ LpesCounterCat where
  obj x := ⟨x.val + 1⟩
  map := lpesCounterMap
  map_id _ := by
    apply LpesCounterHom.ext; dsimp [lpesCounterMap, CategoryStruct.id, LpesCounterHom.id]
    split_ifs <;> rfl
  map_comp _ _ := by
    apply LpesCounterHom.ext; dsimp [lpesCounterMap, CategoryStruct.comp, LpesCounterHom.comp]
    split_ifs <;> first | rfl | omega

@[simp]
lemma lpesCounterFunctor_obj (x : LpesCounterCat) : lpesCounterFunctor.obj x = ⟨x.val + 1⟩ := rfl

@[simp]
lemma lpesCounterFunctor_map_tag {x y : LpesCounterCat} (f : x ⟶ y) :
    (lpesCounterFunctor.map f).tag = if x.val + 1 ≤ 0 then f.tag else false := rfl

/-- `lpesCounterFunctor` is frank. -/
theorem isFrank_lpesCounterFunctor : IsFrank lpesCounterFunctor := by
  rw [isFrank_iff]
  intro a b'
  refine ⟨⟨b'.val - 1⟩, by ext; simp, fun h ↦ ?_⟩
  have hle : a.val ≤ b'.val - 1 := by
    have := h.le_val; simp only [lpesCounterFunctor_obj] at this; omega
  refine ⟨⟨h.tag, hle, fun ha ↦
    h.tag_eq_false (by dsimp at ha; simp only [lpesCounterFunctor_obj]; omega)⟩, ?_⟩
  apply LpesCounterHom.ext; rw [lpesCounterFunctor_map_tag]
  split_ifs with ha1
  · rfl
  · exact (h.tag_eq_false (by simp only [lpesCounterFunctor_obj]; omega)).symm

/-- `lpesCounterFunctor` fulfills Condition (FP) at `-1` because it acts injectively on
`(-1) ⟶ b` for every `b : LpesCounterCat`. -/
theorem fulfillsFPAt_lpesCounterFunctor_neg_one : FulfillsFPAt lpesCounterFunctor ⟨-1⟩ := by
  rw [fulfillsFPAt_iff]
  refine fun _ ↦ fulfillsFPAtPair_of_injective_map fun _ _ heq ↦ LpesCounterHom.ext ?_
  simpa only [lpesCounterFunctor_map_tag, show (-1 : ℤ) + 1 ≤ 0 by decide, ↓reduceIte] using
    congrArg LpesCounterHom.tag heq

/-- The two-fold iterate `lpesCounterFunctor ⋙ lpesCounterFunctor` maps `(-1) ⟶ 0` onto a
singleton hom-set `1 ⟶ 2` of cardinality `1`. -/
theorem encard_functorHomImage_lpesCounterFunctor_sq :
    (functorHomImage (lpesCounterFunctor ⋙ lpesCounterFunctor) ⟨-1⟩ ⟨0⟩).encard = 1 := by
  let f₀ : (⟨-1⟩ : LpesCounterCat) ⟶ ⟨0⟩ := ⟨false, by decide, fun h ↦ by dsimp at h; omega⟩
  let g₀ := (lpesCounterFunctor ⋙ lpesCounterFunctor).map f₀
  have hS : functorHomImage (lpesCounterFunctor ⋙ lpesCounterFunctor) ⟨-1⟩ ⟨0⟩ = {g₀} := by
    ext g; simp only [Set.mem_singleton_iff]
    refine ⟨fun _ ↦ LpesCounterHom.ext ?_, fun h ↦ h ▸ mem_functorHomImage.mpr ⟨f₀, rfl⟩⟩
    have hpos : 0 < ((lpesCounterFunctor ⋙ lpesCounterFunctor).obj ⟨-1⟩).val := by simp
    exact (g.tag_eq_false (Or.inr hpos)).trans (g₀.tag_eq_false (Or.inr hpos)).symm
  rw [hS, Set.encard_singleton]

/-- The Ramsey degree of `(-1, 0)` in `LpesCounterCat` equals `2`. -/
theorem ramseyDegreePair_lpesCounterCat_neg_one_zero :
    ramseyDegreePair (⟨-1⟩ : LpesCounterCat) ⟨0⟩ = 2 := by
  let f₀ : (⟨-1⟩ : LpesCounterCat) ⟶ ⟨0⟩ := ⟨false, by decide, fun h ↦ by dsimp at h; omega⟩
  let f₁ : (⟨-1⟩ : LpesCounterCat) ⟶ ⟨0⟩ := ⟨true, by decide, fun h ↦ by dsimp at h; omega⟩
  have hcard_hom : (Set.univ : Set ((⟨-1⟩ : LpesCounterCat) ⟶ ⟨0⟩)).encard = 2 := by
    have huniv : (Set.univ : Set ((⟨-1⟩ : LpesCounterCat) ⟶ ⟨0⟩)) = {f₀, f₁} := by
      ext f; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      exact (Bool.dichotomy f.tag).imp LpesCounterHom.ext LpesCounterHom.ext
    rw [huniv, Set.encard_pair (fun h ↦ Bool.false_ne_true (congrArg LpesCounterHom.tag h))]
  have hle2 : ramseyDegreePair (⟨-1⟩ : LpesCounterCat) ⟨0⟩ ≤ 2 :=
    hcard_hom ▸ ramseyDegreePair_le_hom_encard (⟨-1⟩ : LpesCounterCat) ⟨0⟩
  have hnot1 : ¬ (ramseyDegreePair (⟨-1⟩ : LpesCounterCat) ⟨0⟩ ≤ ((1 : ℕ) : ℕ∞)) := by
    rw [ramseyDegreePair_le_coe_iff, hasRamseyDegreeBound_iff]; intro hbd
    obtain ⟨c, hc⟩ := hbd 2
    let χ : ((⟨-1⟩ : LpesCounterCat) ⟶ c) → Fin 2 := fun h ↦ if h.tag then 1 else 0
    obtain ⟨g, hg⟩ := hc χ
    have h0 : (0 : Fin 2) ∈ Set.range (fun f : (⟨-1⟩ : LpesCounterCat) ⟶ ⟨0⟩ ↦ χ (f ≫ g)) :=
      ⟨f₀, by change (if (LpesCounterHom.comp f₀ g).tag then (1 : Fin 2) else 0) = 0;
              simp [LpesCounterHom.comp, f₀]⟩
    have h1 : (1 : Fin 2) ∈ Set.range (fun f : (⟨-1⟩ : LpesCounterCat) ⟶ ⟨0⟩ ↦ χ (f ≫ g)) :=
      ⟨f₁, by change (if (LpesCounterHom.comp f₁ g).tag then (1 : Fin 2) else 0) = 1;
              simp [LpesCounterHom.comp, f₁]⟩
    exact Fin.zero_ne_one ((Set.encard_le_one_iff.mp (by simpa using hg)) 0 1 h0 h1)
  rcases eq_top_or_lt_top (ramseyDegreePair (⟨-1⟩ : LpesCounterCat) ⟨0⟩) with htop | hlt
  · rw [htop] at hle2; exact absurd hle2 (by decide)
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hk] at hle2 hnot1 ⊢
    have hk_le : k ≤ 2 := Nat.cast_le.mp hle2
    have hk_gt : ¬ (k ≤ 1) := fun h ↦ hnot1 (Nat.cast_le.mpr h)
    have hk_eq : k = 2 := by omega
    simp [hk_eq]

/-- Counterexample refuting the literal pointwise-only semigroup Ramsey-degree bound: the singleton
family `Δ = {lpesCounterFunctor}` consists of frank endofunctors fulfilling Condition (FP) at `-1`
and every hom-type `(-1) ⟶ b` is finite, yet `\mathrm{rd}(-1, 0) = 2` strictly exceeds
`⨅ δ ∈ ⟨Δ⟩, |δ(\mathrm{hom}(-1, 0))| ≤ 1`. -/
theorem not_ramseyDegreePair_le_sInf_semigroup_of_pointwise_fp :
    let Δ : Set (LpesCounterCat ⥤ LpesCounterCat) := {lpesCounterFunctor}
    (∀ δ ∈ Δ, IsFrank δ) ∧
      (∀ δ ∈ Δ, FulfillsFPAt δ ⟨-1⟩) ∧
      (∀ b : LpesCounterCat, Finite (⟨-1⟩ ⟶ b)) ∧
      ¬ (ramseyDegreePair (⟨-1⟩ : LpesCounterCat) ⟨0⟩ ≤
        ⨅ δ ∈ endofunctorSemigroup Δ, (functorHomImage δ ⟨-1⟩ ⟨0⟩).encard) := by
  dsimp only
  refine ⟨by rintro _ rfl; exact isFrank_lpesCounterFunctor,
    by rintro _ rfl; exact fulfillsFPAt_lpesCounterFunctor_neg_one,
    fun _ ↦ inferInstance, fun hle ↦ ?_⟩
  have hmem : lpesCounterFunctor ⋙ lpesCounterFunctor ∈
      endofunctorSemigroup ({lpesCounterFunctor} : Set _) :=
    endofunctorSemigroup.comp (endofunctorSemigroup.of rfl) (endofunctorSemigroup.of rfl)
  have hinf_le := (biInf_le (fun δ ↦ (functorHomImage δ ⟨-1⟩ ⟨0⟩).encard) hmem).trans
    (le_of_eq encard_functorHomImage_lpesCounterFunctor_sq)
  have h2le1 : (2 : ℕ∞) ≤ 1 := by
    rw [← ramseyDegreePair_lpesCounterCat_neg_one_zero]; exact hle.trans hinf_le
  exact absurd h2le1 (by decide)

section RepairedSemigroupBounds

variable {C : Type u₁} [Category.{v₁} C]

/-- Any frank functor transfers finiteness of outgoing hom-types from `a : C` to `γ.obj a`. -/
private lemma finite_hom_obj_of_isFrank {γ : C ⥤ C} (hγ : IsFrank γ) (a : C)
    [∀ b : C, Finite (a ⟶ b)] (d : C) : Finite (γ.obj a ⟶ d) := by
  obtain ⟨b, rfl, hsurj⟩ := isFrank_iff.mp hγ a d
  exact Finite.of_surjective _ hsurj

/-- Orbit propagation of Condition (P) across `endofunctorSemigroup Δ` from Condition (FP) on
`{a} ∪ {γ.obj a | γ ∈ ⟨Δ⟩}`. -/
private lemma fulfillsPAt_of_mem_semigroup_of_fulfillsFPAt_orbit {Δ : Set (C ⥤ C)} {a : C}
    (hΔ_frank : ∀ δ ∈ Δ, IsFrank δ)
    (hFP_a : ∀ δ ∈ Δ, FulfillsFPAt δ a)
    (hFP_orbit : ∀ δ ∈ Δ, ∀ γ ∈ endofunctorSemigroup Δ, FulfillsFPAt δ (γ.obj a))
    [∀ b : C, Finite (a ⟶ b)] {F : C ⥤ C} (hF : F ∈ endofunctorSemigroup Δ) :
    FulfillsPAt F a ∧ ∀ γ ∈ endofunctorSemigroup Δ, FulfillsPAt F (γ.obj a) := by
  rw [mem_endofunctorSemigroup_iff] at hF
  induction hF with
  | of hδ =>
    refine ⟨(hFP_a _ hδ).fulfillsPAt fun b ↦ ?_, fun γ hγ ↦ ?_⟩
    · rw [functorHomImage_def]; exact Set.finite_range _
    · refine (hFP_orbit _ hδ γ hγ).fulfillsPAt fun d ↦ ?_
      have : Finite (γ.obj a ⟶ d) :=
        finite_hom_obj_of_isFrank (IsFrank.of_mem_endofunctorSemigroup hΔ_frank hγ) a d
      rw [functorHomImage_def]; exact Set.finite_range _
  | comp h₁ _ ih₁ ih₂ =>
    have h₁_mem : _ ∈ endofunctorSemigroup Δ := mem_endofunctorSemigroup_iff.mpr h₁
    have h₁_frank : IsFrank _ := IsFrank.of_mem_endofunctorSemigroup hΔ_frank h₁_mem
    exact ⟨FulfillsPAt.comp_of_isFrank h₁_frank ih₁.1 (ih₂.2 _ h₁_mem), fun γ hγ ↦
      FulfillsPAt.comp_of_isFrank h₁_frank (ih₁.2 γ hγ)
        (ih₂.2 (γ ⋙ _) (endofunctorSemigroup.comp hγ h₁_mem))⟩

/-- Sharp orbit-repaired semigroup upper bound on pairwise Ramsey degrees under Condition (FP): if
every `δ ∈ Δ` is frank, fulfills Condition (FP) at `a` and along the semigroup orbit `γ.obj a`
(`γ ∈ ⟨Δ⟩`), and `a ⟶ b` is finite for every `b : C`, then
`\mathrm{rd}(a, b) ≤ ⨅ δ ∈ ⟨Δ⟩, |δ(\mathrm{hom}(a, b))|`. -/
theorem ramseyDegreePair_le_sInf_semigroup_of_fulfillsFPAt_orbit {Δ : Set (C ⥤ C)} {a : C}
    (hΔ_frank : ∀ δ ∈ Δ, IsFrank δ)
    (hFP_a : ∀ δ ∈ Δ, FulfillsFPAt δ a)
    (hFP_orbit : ∀ δ ∈ Δ, ∀ γ ∈ endofunctorSemigroup Δ, FulfillsFPAt δ (γ.obj a))
    [∀ b : C, Finite (a ⟶ b)] (b : C) :
    ramseyDegreePair a b ≤ ⨅ δ ∈ endofunctorSemigroup Δ, (functorHomImage δ a b).encard :=
  ramseyDegreePair_le_sInf (endofunctorSemigroup Δ) a b fun _ hF ↦
    fulfillsPAt_iff.mp
      (fulfillsPAt_of_mem_semigroup_of_fulfillsFPAt_orbit hΔ_frank hFP_a hFP_orbit hF).1 b

/-- Semigroup upper bound on pairwise Ramsey degrees when every `δ ∈ Δ` is frank and fulfills
Condition (FP) globally, requiring finiteness only on outgoing hom-types `a ⟶ b`. -/
theorem ramseyDegreePair_le_sInf_semigroup_of_fulfillsFP {Δ : Set (C ⥤ C)} {a : C}
    (hΔ_frank : ∀ δ ∈ Δ, IsFrank δ)
    (hΔ_FP : ∀ δ ∈ Δ, FulfillsFP δ)
    [∀ b : C, Finite (a ⟶ b)] (b : C) :
    ramseyDegreePair a b ≤ ⨅ δ ∈ endofunctorSemigroup Δ, (functorHomImage δ a b).encard :=
  ramseyDegreePair_le_sInf_semigroup_of_fulfillsFPAt_orbit hΔ_frank
    (fun δ hδ ↦ (hΔ_FP δ hδ).atObj a)
    (fun δ hδ γ _ ↦ (hΔ_FP δ hδ).atObj (γ.obj a)) b

end RepairedSemigroupBounds

end SemigroupBoundsAndErratum

/-! ### 4. Category `CatR`, Truncation Functor `partialR`, and Classical Ramsey Theorem -/

section SubsetCategoryAndClassicalRamsey

/-- Objects of the finite-subset category `CatR`, wrapping natural numbers `n : ℕ`. -/
@[ext]
structure CatR where
  /-- Underlying natural number of an object of `CatR`. -/
  val : ℕ

/-- A morphism in `CatR` from `l` to `m`, consisting of a finite subset `set ⊆ [m]` of cardinality
`l`. -/
@[ext]
structure CatRHom (l m : CatR) where
  /-- Underlying finite subset `x ⊆ [m]`. -/
  set : Finset ℤ
  /-- Inclusion `(↑set : Set ℤ) ⊆ [m]`. -/
  subset_interval : (↑set : Set ℤ) ⊆ natInterval m.val
  /-- Cardinality condition `|set| = l`. -/
  card_eq : set.card = l.val

namespace CatRHom

lemma subset_finsetNatInterval {l m : CatR} (x : CatRHom l m) :
    x.set ⊆ finsetNatInterval m.val := by
  intro a ha
  rw [← Finset.mem_coe, coe_finsetNatInterval]
  exact x.subset_interval (Finset.mem_coe.mpr ha)

/-- The unique order isomorphism `↥[m] ≃o ↥y.set` associated to a morphism `y : CatRHom m n`. -/
def orderIso {m n : CatR} (y : CatRHom m n) :
    ↥(finsetNatInterval m.val) ≃o ↥y.set :=
  ((finsetNatInterval m.val).orderIsoOfFin (card_finsetNatInterval m.val)).symm.trans
    (y.set.orderIsoOfFin y.card_eq)

/-- Total extension to `ℤ → ℤ` of the unique strictly increasing bijection `[m] → y.set`. -/
def orderFun {m n : CatR} (y : CatRHom m n) (a : ℤ) : ℤ :=
  if ha : a ∈ finsetNatInterval m.val then (y.orderIso ⟨a, ha⟩ : ℤ) else a

private lemma orderFun_apply_of_mem {m n : CatR} (y : CatRHom m n) {a : ℤ}
    (ha : a ∈ finsetNatInterval m.val) : y.orderFun a = (y.orderIso ⟨a, ha⟩ : ℤ) := by
  simp [orderFun, ha]

private lemma orderFun_mem_set {m n : CatR} (y : CatRHom m n) {a : ℤ}
    (ha : a ∈ natInterval m.val) : y.orderFun a ∈ y.set := by
  have ha' : a ∈ finsetNatInterval m.val := by rwa [← Finset.mem_coe, coe_finsetNatInterval]
  rw [orderFun_apply_of_mem y ha']; exact (y.orderIso ⟨a, ha'⟩).2

private lemma strictMonoOn_orderFun {m n : CatR} (y : CatRHom m n) :
    StrictMonoOn y.orderFun (natInterval m.val) := by
  intro a ha b hb hab
  have ha' : a ∈ finsetNatInterval m.val := by rwa [← Finset.mem_coe, coe_finsetNatInterval]
  have hb' : b ∈ finsetNatInterval m.val := by rwa [← Finset.mem_coe, coe_finsetNatInterval]
  rw [orderFun_apply_of_mem y ha', orderFun_apply_of_mem y hb']
  exact y.orderIso.strictMono hab

private lemma image_finsetNatInterval_orderFun {m n : CatR} (y : CatRHom m n) :
    (finsetNatInterval m.val).image y.orderFun = y.set := by
  ext b; simp only [Finset.mem_image]
  refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ orderFun_mem_set y
    (by rwa [← coe_finsetNatInterval, Finset.mem_coe]), fun hb ↦ ?_⟩
  let a := y.orderIso.symm ⟨b, hb⟩
  exact ⟨a.1, a.2, by rw [orderFun_apply_of_mem y a.2, OrderIso.apply_symm_apply]⟩

/-- Uniqueness of the strictly increasing bijection `[m] → y.set`: any map `φ : ℤ → ℤ` strictly
increasing on `[m]` and mapping `[m]` into `y.set` coincides with `y.orderFun` on `[m]`. -/
private lemma orderFun_eq_of_strictMonoOn {m n : CatR} (y : CatRHom m n) {φ : ℤ → ℤ}
    (hmono : StrictMonoOn φ (natInterval m.val)) (hmem : ∀ a ∈ natInterval m.val, φ a ∈ y.set)
    {a : ℤ} (ha : a ∈ natInterval m.val) : y.orderFun a = φ a := by
  let eA := (finsetNatInterval m.val).orderIsoOfFin (card_finsetNatInterval m.val)
  let f : Fin m.val → ℤ := fun i ↦ φ (eA i).1
  have hf_mem : ∀ i : Fin m.val, f i ∈ y.set := fun i ↦
    hmem (eA i).1 (by rw [← coe_finsetNatInterval]; exact (eA i).2)
  have hf_mono : StrictMono f := fun i j hij ↦
    hmono (by rw [← coe_finsetNatInterval]; exact (eA i).2)
      (by rw [← coe_finsetNatInterval]; exact (eA j).2) (eA.strictMono hij)
  have hf_eq := Finset.orderEmbOfFin_unique y.card_eq hf_mem hf_mono
  have ha' : a ∈ finsetNatInterval m.val := by rwa [← Finset.mem_coe, coe_finsetNatInterval]
  rw [orderFun_apply_of_mem y ha']
  change (y.set.orderEmbOfFin y.card_eq (eA.symm ⟨a, ha'⟩)) = φ a
  rw [← hf_eq]; simp [f, OrderIso.apply_symm_apply]

/-- Identity morphism `([m], m)` on `m : CatR`. -/
def id (m : CatR) : CatRHom m m :=
  ⟨finsetNatInterval m.val, by rw [coe_finsetNatInterval], card_finsetNatInterval m.val⟩

/-- Composition `(y, n) · (x, m) = (f_y(x), n)` of morphisms in `CatR`. -/
def comp {l m n : CatR} (x : CatRHom l m) (y : CatRHom m n) : CatRHom l n where
  set := x.set.image y.orderFun
  subset_interval := by
    intro b hb; rw [Finset.mem_coe, Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact y.subset_interval (orderFun_mem_set y (x.subset_interval ha))
  card_eq := by
    rw [Finset.card_image_of_injOn ((strictMonoOn_orderFun y).injOn.mono x.subset_interval),
      x.card_eq]

end CatRHom

instance : Category CatR where
  Hom := CatRHom
  id := CatRHom.id
  comp := CatRHom.comp
  id_comp y := by exact CatRHom.ext (CatRHom.image_finsetNatInterval_orderFun y)
  comp_id {l m} x := by
    apply CatRHom.ext; dsimp [CatRHom.comp]
    have hid : ∀ a ∈ x.set, (CatRHom.id m).orderFun a = a := fun a ha ↦
      CatRHom.orderFun_eq_of_strictMonoOn (CatRHom.id m) strictMonoOn_id
        (fun b hb ↦ by rwa [CatRHom.id, ← Finset.mem_coe, coe_finsetNatInterval])
        (x.subset_interval ha)
    exact (Finset.image_congr hid).trans Finset.image_id
  assoc {k l m n} x y z := by
    apply CatRHom.ext; dsimp [CatRHom.comp]; rw [Finset.image_image]
    refine (Finset.image_congr fun a ha ↦ ?_).symm
    have hmono : StrictMonoOn (z.orderFun ∘ y.orderFun) (natInterval l.val) :=
      fun b₁ hb₁ b₂ hb₂ hlt ↦
        CatRHom.strictMonoOn_orderFun z (y.subset_interval (CatRHom.orderFun_mem_set y hb₁))
          (y.subset_interval (CatRHom.orderFun_mem_set y hb₂))
          (CatRHom.strictMonoOn_orderFun y hb₁ hb₂ hlt)
    have hmem : ∀ b ∈ natInterval l.val, (z.orderFun ∘ y.orderFun) b ∈ (y.comp z).set :=
      fun b hb ↦ Finset.mem_image_of_mem z.orderFun (CatRHom.orderFun_mem_set y hb)
    exact CatRHom.orderFun_eq_of_strictMonoOn (y.comp z) hmono hmem (x.subset_interval ha)

@[simp]
lemma catR_id_set (m : CatR) : (𝟙 m : m ⟶ m).set = finsetNatInterval m.val := rfl

@[simp]
lemma catR_comp_set {l m n : CatR} (x : l ⟶ m) (y : m ⟶ n) :
    (x ≫ y).set = x.set.image y.orderFun := rfl

/-- Every hom-type `l ⟶ m` in `CatR` is finite, as morphisms embed into subsets of `[m]`. -/
instance (l m : CatR) : Finite (l ⟶ m) :=
  Finite.of_injective (fun x : l ⟶ m ↦
    (⟨x.set, Finset.mem_powerset.mpr x.subset_finsetNatInterval⟩ :
      { s : Finset ℤ // s ∈ (finsetNatInterval m.val).powerset }))
    fun _ _ heq ↦ CatRHom.ext (congrArg Subtype.val heq)

/-- Truncation operation removing the maximum element of a nonempty `Finset ℤ` and leaving `∅`
fixed. -/
def partialRSet (s : Finset ℤ) : Finset ℤ :=
  if h : s.Nonempty then s.erase (s.max' h) else ∅

@[simp]
lemma partialRSet_empty : partialRSet ∅ = ∅ := by simp [partialRSet]

lemma partialRSet_of_nonempty {s : Finset ℤ} (hs : s.Nonempty) :
    partialRSet s = s.erase (s.max' hs) := by simp [partialRSet, hs]

private lemma partialRSet_subset_interval {m : ℕ} {s : Finset ℤ}
    (hs : (↑s : Set ℤ) ⊆ natInterval m) :
    (↑(partialRSet s) : Set ℤ) ⊆ natInterval (m - 1) := by
  intro a ha
  by_cases h : s.Nonempty
  · rw [partialRSet_of_nonempty h, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at ha
    have ha_int := mem_natInterval.mp (hs ha.1)
    have hmax_int := mem_natInterval.mp (hs (Finset.max'_mem s h))
    have ha_le : a ≤ s.max' h := Finset.le_max' s a ha.1
    rw [mem_natInterval]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, partialRSet_empty] at ha; simp at ha

private lemma card_partialRSet {l : ℕ} {s : Finset ℤ} (hcard : s.card = l) :
    (partialRSet s).card = l - 1 := by
  by_cases h : s.Nonempty
  · rw [partialRSet_of_nonempty h, Finset.card_erase_of_mem (Finset.max'_mem s h), hcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h] at hcard ⊢; simp [← hcard]

/-- Action of the truncation endofunctor `∂_R` on morphisms of `CatR`. -/
def partialRMap {l m : CatR} (x : l ⟶ m) :
    CatR.mk (l.val - 1) ⟶ CatR.mk (m.val - 1) :=
  ⟨partialRSet x.set, by exact partialRSet_subset_interval x.subset_interval,
    by exact card_partialRSet x.card_eq⟩

private lemma orderFun_partialRMap_eq {m n : CatR} (y : m ⟶ n) (hm : 1 ≤ m.val)
    {a : ℤ} (ha : a ∈ natInterval (m.val - 1)) :
    (partialRMap y).orderFun a = y.orderFun a := by
  have hy_ne : y.set.Nonempty := Finset.card_pos.mp (by rw [y.card_eq]; exact hm)
  have hm_mem : (m.val : ℤ) ∈ natInterval m.val := by rw [mem_natInterval]; omega
  have hsub : natInterval (m.val - 1) ⊆ natInterval m.val := by
    intro b hb; rw [mem_natInterval] at hb ⊢; omega
  have hmono : StrictMonoOn y.orderFun (natInterval (m.val - 1)) :=
    fun b₁ hb₁ b₂ hb₂ hlt ↦ CatRHom.strictMonoOn_orderFun y (hsub hb₁) (hsub hb₂) hlt
  have hmax_eq : y.orderFun (m.val : ℤ) = y.set.max' hy_ne := by
    refine le_antisymm (Finset.le_max' y.set _ (CatRHom.orderFun_mem_set y hm_mem))
      (Finset.max'_le y.set _ _ fun b hb ↦ ?_)
    rw [← CatRHom.image_finsetNatInterval_orderFun y, Finset.mem_image] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    have hc_int : c ∈ natInterval m.val := by rwa [← coe_finsetNatInterval, Finset.mem_coe]
    rcases eq_or_lt_of_le (mem_natInterval.mp hc_int).2 with rfl | hlt
    · exact le_rfl
    · exact (CatRHom.strictMonoOn_orderFun y hc_int hm_mem hlt).le
  have hmem : ∀ b ∈ natInterval (m.val - 1), y.orderFun b ∈ (partialRMap y).set := fun b hb ↦ by
    change y.orderFun b ∈ partialRSet y.set
    rw [partialRSet_of_nonempty hy_ne, Finset.mem_erase]
    have hb_lt : b < (m.val : ℤ) := by rw [mem_natInterval] at hb; omega
    exact ⟨(hmax_eq ▸ CatRHom.strictMonoOn_orderFun y (hsub hb) hm_mem hb_lt).ne,
      CatRHom.orderFun_mem_set y (hsub hb)⟩
  exact CatRHom.orderFun_eq_of_strictMonoOn (partialRMap y) hmono hmem ha

/-- The truncation endofunctor `∂_R : CatR ⥤ CatR`, sending `n` to `n - 1` and erasing the maximum
element of nonempty subsets. -/
def partialR : CatR ⥤ CatR where
  obj n := ⟨n.val - 1⟩
  map := partialRMap
  map_id n := by
    apply CatRHom.ext
    change partialRSet (finsetNatInterval n.val) = finsetNatInterval (n.val - 1)
    rcases Nat.eq_zero_or_pos n.val with h0 | hpos
    · simp [h0]
    · have hne : (finsetNatInterval n.val).Nonempty :=
        Finset.card_pos.mp (by rw [card_finsetNatInterval]; exact hpos)
      have hmax : (finsetNatInterval n.val).max' hne = (n.val : ℤ) :=
        le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ (mem_finsetNatInterval.mp ha).2)
          (Finset.le_max' _ (n.val : ℤ) (by rw [mem_finsetNatInterval]; omega))
      rw [partialRSet_of_nonempty hne, hmax]
      ext a; simp only [Finset.mem_erase, mem_finsetNatInterval]; omega
  map_comp {l m n} x y := by
    apply CatRHom.ext
    change partialRSet (x.set.image y.orderFun) =
      (partialRSet x.set).image (partialRMap y).orderFun
    rcases x.set.eq_empty_or_nonempty with hx0 | hx_ne
    · simp [hx0]
    · have hl_pos : 1 ≤ l.val := by rw [← x.card_eq]; exact Finset.card_pos.mpr hx_ne
      have hm_pos : 1 ≤ m.val := le_trans hl_pos <| by
        rw [← x.card_eq, ← card_finsetNatInterval m.val]
        exact Finset.card_le_card x.subset_finsetNatInterval
      have himg_ne : (x.set.image y.orderFun).Nonempty := hx_ne.image _
      have hinj := (CatRHom.strictMonoOn_orderFun y).injOn.mono x.subset_interval
      have hmax_img : (x.set.image y.orderFun).max' himg_ne = y.orderFun (x.set.max' hx_ne) := by
        refine le_antisymm (Finset.max'_le _ _ _ fun b hb ↦ ?_)
          (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem x.set hx_ne)))
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        rcases eq_or_lt_of_le (Finset.le_max' x.set a ha) with heq | hlt
        · rw [heq]
        · exact (CatRHom.strictMonoOn_orderFun y (x.subset_interval ha)
            (x.subset_interval (Finset.max'_mem x.set hx_ne)) hlt).le
      rw [partialRSet_of_nonempty himg_ne, partialRSet_of_nonempty hx_ne, hmax_img]
      have herase_img :
          (x.set.image y.orderFun).erase (y.orderFun (x.set.max' hx_ne)) =
            (x.set.erase (x.set.max' hx_ne)).image y.orderFun := by
        ext b; simp only [Finset.mem_erase, Finset.mem_image]
        exact ⟨fun ⟨hne, a, ha, hba⟩ ↦ ⟨a, ⟨fun h ↦ hne (hba ▸ congrArg y.orderFun h), ha⟩, hba⟩,
          fun ⟨a, ⟨hane, ha⟩, hba⟩ ↦
            ⟨fun h ↦ hane (hinj ha (Finset.max'_mem x.set hx_ne) (hba.trans h)), a, ha, hba⟩⟩
      rw [herase_img]
      refine Finset.image_congr fun a ha ↦ (orderFun_partialRMap_eq y hm_pos ?_).symm
      have hsub := partialRSet_subset_interval x.subset_interval
      rw [partialRSet_of_nonempty hx_ne] at hsub
      exact hsub ha

@[simp]
lemma partialR_obj (n : CatR) : partialR.obj n = ⟨n.val - 1⟩ := rfl

@[simp]
lemma partialR_map_set {l m : CatR} (x : l ⟶ m) :
    (partialR.map x).set = partialRSet x.set := rfl

/-- `partialR` is a frank endofunctor of `CatR`. -/
theorem isFrank_partialR : IsFrank partialR := by
  rw [isFrank_iff]
  intro k l'
  refine ⟨⟨l'.val + 1⟩, rfl, fun x' ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
  · have hx'_empty : x'.set = ∅ := Finset.card_eq_zero.mp (by simpa [hk0] using x'.card_eq)
    exact ⟨⟨∅, by simp, by simp [hk0]⟩, CatRHom.ext (by simp [hx'_empty])⟩
  · have hx'_sub : (↑x'.set : Set ℤ) ⊆ natInterval l'.val := by
      simpa [partialR] using x'.subset_interval
    have hnotMem : ((l'.val : ℤ) + 1) ∉ x'.set := fun hmem ↦ by
      have := mem_natInterval.mp (hx'_sub hmem); omega
    have hsub : (↑(insert ((l'.val : ℤ) + 1) x'.set) : Set ℤ) ⊆ natInterval (l'.val + 1) := by
      intro a ha; rw [Finset.coe_insert, Set.mem_insert_iff] at ha
      rcases ha with rfl | ha' <;> [skip; have := mem_natInterval.mp (hx'_sub ha')]
      all_goals rw [mem_natInterval]; omega
    have hcard : (insert ((l'.val : ℤ) + 1) x'.set).card = k.val := by
      rw [Finset.card_insert_of_notMem hnotMem, x'.card_eq]; dsimp; omega
    refine ⟨⟨insert ((l'.val : ℤ) + 1) x'.set, hsub, hcard⟩, CatRHom.ext ?_⟩
    have hne : (insert ((l'.val : ℤ) + 1) x'.set).Nonempty := Finset.insert_nonempty _ _
    have hmax : (insert ((l'.val : ℤ) + 1) x'.set).max' hne = (l'.val : ℤ) + 1 := by
      refine le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ ?_)
        (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact le_rfl
      · have := mem_natInterval.mp (hx'_sub ha'); omega
    rw [partialR_map_set, partialRSet_of_nonempty hne, hmax, Finset.erase_insert hnotMem]

/-- Maximum element of a `Finset ℤ` as a natural number, defaulting to `0` on `∅` when subsets lie
in positive integer intervals. -/
private def finsetMaxNat (s : Finset ℤ) : ℕ :=
  if hs : s.Nonempty then (s.max' hs).toNat else 0

private lemma finsetMaxNat_le_of_subset_natInterval {n : ℕ} {s : Finset ℤ}
    (hs : (↑s : Set ℤ) ⊆ natInterval n) : finsetMaxNat s ≤ n := by
  by_cases h : s.Nonempty
  · have := mem_natInterval.mp (hs (Finset.max'_mem s h)); simp only [finsetMaxNat, h, ↓reduceDIte]
    omega
  · simp [finsetMaxNat, h]

private lemma subset_natInterval_of_finsetMaxNat_le {n p : ℕ} {s : Finset ℤ}
    (hs : (↑s : Set ℤ) ⊆ natInterval n) (hp : finsetMaxNat s ≤ p) :
    (↑s : Set ℤ) ⊆ natInterval p := by
  intro a ha
  have hne : s.Nonempty := ⟨a, ha⟩
  simp only [finsetMaxNat, hne, ↓reduceDIte] at hp
  have := mem_natInterval.mp (hs ha); have := mem_natInterval.mp (hs (Finset.max'_mem s hne))
  have := Finset.le_max' s a ha; rw [mem_natInterval]; omega

/-- The truncation endofunctor `partialR : CatR ⥤ CatR` fulfills Condition (FP). -/
theorem fulfillsFP_partialR : FulfillsFP partialR := by
  rw [fulfillsFP_iff]
  intro k l
  by_cases hsub_hom : Subsingleton (k ⟶ l)
  · exact fulfillsFPAtPair_of_injective_map fun f₁ f₂ _ ↦ Subsingleton.elim f₁ f₂
  · obtain ⟨f₀, f₁, hf01⟩ := not_subsingleton_iff_nontrivial.mp hsub_hom
    have hk_pos : 1 ≤ k.val := by
      by_contra hk0
      have h0 : k.val = 0 := by omega
      exact hf01 (CatRHom.ext ((Finset.card_eq_zero.mp (f₀.card_eq.trans h0)).trans
        (Finset.card_eq_zero.mp (f₁.card_eq.trans h0)).symm))
    have hkl_lt : k.val < l.val := by
      have hle : k.val ≤ l.val := by
        rw [← f₀.card_eq, ← card_finsetNatInterval l.val]
        exact Finset.card_le_card f₀.subset_finsetNatInterval
      refine lt_of_le_of_ne hle fun h_eq ↦ hf01 (CatRHom.ext ?_)
      have hfull : ∀ f : k ⟶ l, f.set = finsetNatInterval l.val := fun f ↦
        Finset.eq_of_subset_of_card_le f.subset_finsetNatInterval
          (by rw [card_finsetNatInterval, f.card_eq, h_eq])
      exact (hfull f₀).trans (hfull f₁).symm
    rw [fulfillsFPAtPair_iff]
    intro r s hs_fin hs_ne _
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact ⟨l, hs_ne.some, partialR.map (𝟙 l), hs_ne.some_mem, ⟨𝟙 l, rfl⟩,
        fun χ ↦ Fin.elim0 (χ f₀)⟩
    · classical
      let m_val : ℕ := (r + 1) * l.val
      let c : CatR := ⟨m_val⟩
      have hlm : l.val ≤ m_val := Nat.le_mul_of_pos_left l.val (by omega)
      obtain ⟨f', hf'_S, hf'_max⟩ := Finset.exists_max_image hs_fin.toFinset
        (fun u ↦ finsetMaxNat u.set) (hs_fin.toFinset_nonempty.mpr hs_ne)
      have hf'_s : f' ∈ s := hs_fin.mem_toFinset.mp hf'_S
      let p : ℕ := finsetMaxNat f'.set
      have hp_le : p ≤ l.val - 1 := finsetMaxNat_le_of_subset_natInterval f'.subset_interval
      have hp_lt_l : p < l.val := by omega
      have he_sub_p : ∀ e ∈ s, (↑e.set : Set ℤ) ⊆ natInterval p := fun e he ↦
        subset_natInterval_of_finsetMaxNat_le e.subset_interval
          (hf'_max e (hs_fin.mem_toFinset.mpr he))
      have hf'_sub_p : (↑f'.set : Set ℤ) ⊆ natInterval p := he_sub_p f' hf'_s
      let g₀ : l ⟶ c := ⟨finsetNatInterval l.val, fun a ha ↦ by
        rw [coe_finsetNatInterval, mem_natInterval] at ha
        exact mem_natInterval.mpr ⟨ha.1, le_trans ha.2 (Nat.cast_le.mpr hlm)⟩,
        card_finsetNatInterval l.val⟩
      let g' : partialR.obj l ⟶ partialR.obj c := partialR.map g₀
      have hg'_set : g'.set = finsetNatInterval (l.val - 1) :=
        congrArg CatRHom.set (partialR.map_id l)
      refine ⟨c, f', g', hf'_s, ⟨g₀, rfl⟩, fun χ ↦ ?_⟩
      let J : Finset ℤ := finsetIntInterval (l.val : ℤ) (m_val : ℤ)
      let xHom : ∀ i ∈ J, (k ⟶ c) := fun i hi ↦
        have hi_int := mem_finsetIntInterval.mp hi
        have hnotMem : i ∉ f'.set := fun hmem ↦ by
          have := mem_natInterval.mp (hf'_sub_p hmem); omega
        ⟨insert i f'.set, fun a ha ↦ by
          rw [Finset.coe_insert, Set.mem_insert_iff] at ha
          rcases ha with rfl | ha' <;> [skip; have := mem_natInterval.mp (hf'_sub_p ha')]
          all_goals rw [mem_natInterval]; dsimp only [c]; omega,
          by rw [Finset.card_insert_of_notMem hnotMem, f'.card_eq]; dsimp; omega⟩
      let colorJ : ℤ → Fin r := fun i ↦ if hi : i ∈ J then χ (xHom i hi) else ⟨0, hr_pos⟩
      have hJ_card : (Finset.univ : Finset (Fin r)).card * (l.val - p) ≤ J.card := by
        dsimp only [J]
        rw [Finset.card_univ, Fintype.card_fin, finsetIntInterval_def, Int.card_Icc]
        have hcast : (m_val : ℤ) + 1 - (l.val : ℤ) = ((r * l.val + 1 : ℕ) : ℤ) := by
          rw [show m_val = r * l.val + l.val from Nat.add_one_mul r l.val]; push_cast; omega
        rw [hcast, Int.toNat_natCast]
        exact le_trans (Nat.mul_le_mul_left r (Nat.sub_le l.val p)) (Nat.le_succ _)
      obtain ⟨col, -, hfiber_card⟩ :=
        Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
          (fun i _ ↦ Finset.mem_univ (colorJ i)) ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ hJ_card
      obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hfiber_card
      have hI_mem_J : ∀ i ∈ I, i ∈ J := fun i hi ↦ (Finset.mem_filter.mp (hI_sub hi)).1
      have hI_col : ∀ (i : ℤ) (hi : i ∈ I), χ (xHom i (hI_mem_J i hi)) = col := fun i hi ↦ by
        simpa [colorJ, hI_mem_J i hi] using (Finset.mem_filter.mp (hI_sub hi)).2
      have hdisj : Disjoint (finsetNatInterval p) I := Finset.disjoint_left.mpr fun a ha hi ↦ by
        have := mem_finsetNatInterval.mp ha; have := mem_finsetIntInterval.mp (hI_mem_J a hi); omega
      let g : l ⟶ c := ⟨finsetNatInterval p ∪ I, fun a ha ↦ by
        rw [Finset.coe_union, Set.mem_union] at ha
        rcases ha with ha_p | ha_I
        · rw [coe_finsetNatInterval, mem_natInterval] at ha_p
          rw [mem_natInterval]; dsimp only [c]; omega
        · have := mem_finsetIntInterval.mp (hI_mem_J a ha_I)
          rw [mem_natInterval]; dsimp only [c]; omega,
        by rw [Finset.card_union_of_disjoint hdisj, card_finsetNatInterval, hI_card]; omega⟩
      let eI := I.orderIsoOfFin hI_card
      have heI_ge : ∀ idx : Fin (l.val - p), (l.val : ℤ) ≤ (eI idx : ℤ) := fun idx ↦
        (mem_finsetIntInterval.mp (hI_mem_J _ (eI idx).2)).1
      let idxOf : ℤ → Fin (l.val - p) := fun a ↦
        ⟨min (a - (p : ℤ) - 1).toNat (l.val - p - 1), by omega⟩
      let φ : ℤ → ℤ := fun a ↦ if a ≤ (p : ℤ) then a else (eI (idxOf a) : ℤ)
      have hφ_mem : ∀ a ∈ natInterval l.val, φ a ∈ g.set := fun a ha ↦ by
        rw [mem_natInterval] at ha
        by_cases hap : a ≤ (p : ℤ)
        · simp only [φ, hap, ↓reduceIte]
          exact Finset.mem_union_left _ (mem_finsetNatInterval.mpr ⟨ha.1, hap⟩)
        · simp only [φ, hap, ↓reduceIte]; exact Finset.mem_union_right _ (eI (idxOf a)).2
      have hφ_mono : StrictMonoOn φ (natInterval l.val) := fun a ha b hb hab ↦ by
        rw [mem_natInterval] at ha hb
        by_cases hap : a ≤ (p : ℤ)
        · by_cases hbp : b ≤ (p : ℤ)
          · simp [φ, hap, hbp, hab]
          · simp only [φ, hap, hbp, ↓reduceIte]; have := heI_ge (idxOf b); omega
        · have hbp : ¬ b ≤ (p : ℤ) := by omega
          simp only [φ, hap, hbp, ↓reduceIte]; refine eI.strictMono ?_
          change min (a - (p : ℤ) - 1).toNat (l.val - p - 1) <
            min (b - (p : ℤ) - 1).toNat (l.val - p - 1)
          omega
      have hg_low : ∀ a ∈ natInterval p, g.orderFun a = a := fun a ha ↦ by
        have ha_l : a ∈ natInterval l.val := by rw [mem_natInterval] at ha ⊢; omega
        rw [CatRHom.orderFun_eq_of_strictMonoOn g hφ_mono hφ_mem ha_l]
        simp [φ, (mem_natInterval.mp ha).2]
      have hg_high : ∀ a : ℤ, (p : ℤ) < a → a ≤ (l.val : ℤ) → g.orderFun a ∈ I :=
        fun a hpa hal ↦ by
          have ha_l : a ∈ natInterval l.val := by rw [mem_natInterval]; omega
          rw [CatRHom.orderFun_eq_of_strictMonoOn g hφ_mono hφ_mem ha_l]
          simp only [φ, not_le.mpr hpa, ↓reduceIte]; exact (eI (idxOf a)).2
      have hcol_fiber : ∀ x ∈ homFiber partialR k l f', χ (x ≫ g) = col := fun x hx ↦ by
        rw [mem_homFiber] at hx
        have hx_ne : x.set.Nonempty := Finset.card_pos.mp (by rw [x.card_eq]; exact hk_pos)
        let M := x.set.max' hx_ne
        have hf'_eq : x.set.erase M = f'.set := by
          have := congrArg CatRHom.set hx
          rwa [partialR_map_set, partialRSet_of_nonempty hx_ne] at this
        have hx_ins : x.set = insert M f'.set := by
          rw [← hf'_eq, Finset.insert_erase (Finset.max'_mem x.set hx_ne)]
        have hM_notMem : M ∉ f'.set := by rw [← hf'_eq]; exact Finset.notMem_erase M x.set
        have hM_int := mem_natInterval.mp (x.subset_interval (Finset.max'_mem x.set hx_ne))
        have hM_gt_p : (p : ℤ) < M := by
          by_cases hf'_ne : f'.set.Nonempty
          · have hp_eq : (p : ℤ) = f'.set.max' hf'_ne := by
              have := mem_natInterval.mp (f'.subset_interval (Finset.max'_mem _ hf'_ne))
              simp only [p, finsetMaxNat, hf'_ne, ↓reduceDIte]; omega
            have hp_mem : (p : ℤ) ∈ x.set := by
              rw [hx_ins, hp_eq]; exact Finset.mem_insert_of_mem (Finset.max'_mem _ hf'_ne)
            exact lt_of_le_of_ne (Finset.le_max' x.set _ hp_mem) fun heq ↦
              hM_notMem (heq ▸ hp_eq ▸ Finset.max'_mem _ hf'_ne)
          · simp only [p, finsetMaxNat, hf'_ne, ↓reduceDIte, Nat.cast_zero]; omega
        have hi_I : g.orderFun M ∈ I := hg_high M hM_gt_p hM_int.2
        have hcomp_eq : x ≫ g = xHom (g.orderFun M) (hI_mem_J _ hi_I) := by
          apply CatRHom.ext; rw [catR_comp_set, hx_ins, Finset.image_insert]
          change insert (g.orderFun M) (f'.set.image g.orderFun) = insert (g.orderFun M) f'.set
          congr 1
          exact (Finset.image_congr fun a ha ↦ hg_low a (hf'_sub_p ha)).trans Finset.image_id
        rw [hcomp_eq, hI_col _ hi_I]
      refine ⟨g, fun x₁ hx₁ x₂ hx₂ ↦ (hcol_fiber x₁ hx₁).trans (hcol_fiber x₂ hx₂).symm,
        fun e he ↦ CatRHom.ext ?_⟩
      rw [catR_comp_set, catR_comp_set]
      have hl_pos : 1 ≤ l.val := by omega
      have hsub_p_l1 : natInterval p ⊆ natInterval (l.val - 1) := by
        intro a ha; rw [mem_natInterval] at ha ⊢; omega
      have h1 : e.set.image (partialR.map g).orderFun = e.set :=
        (Finset.image_congr fun a ha ↦ by
          change (partialRMap g).orderFun a = a
          rw [orderFun_partialRMap_eq g hl_pos (hsub_p_l1 (he_sub_p e he ha)),
            hg_low a (he_sub_p e he ha)]).trans Finset.image_id
      have hg'_id : ∀ a ∈ natInterval (l.val - 1), g'.orderFun a = a := fun a ha ↦
        CatRHom.orderFun_eq_of_strictMonoOn g' strictMonoOn_id
          (fun b hb ↦ by rwa [hg'_set, ← Finset.mem_coe, coe_finsetNatInterval]) ha
      rw [h1, (Finset.image_congr fun a ha ↦ hg'_id a (hsub_p_l1 (he_sub_p e he ha))).trans
        Finset.image_id]

/-- The truncation endofunctor `partialR : CatR ⥤ CatR` fulfills Condition (P). -/
theorem fulfillsP_partialR : FulfillsP partialR := fulfillsFP_partialR.fulfillsP

private lemma repeat_partialR_obj (m n : ℕ) :
    (Nat.repeat (· ⋙ partialR) m partialR).obj ⟨n⟩ = ⟨n - (m + 1)⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change partialR.obj ((Nat.repeat (· ⋙ partialR) m partialR).obj ⟨n⟩) = _
    rw [ih, partialR_obj]; ext; dsimp; omega

private lemma subsingleton_catR_hom_of_val_zero {u d : CatR} (hu : u.val = 0) :
    Subsingleton (u ⟶ d) :=
  ⟨fun u₁ u₂ ↦ CatRHom.ext <| (Finset.card_eq_zero.mp (u₁.card_eq.trans hu)).trans
    (Finset.card_eq_zero.mp (u₂.card_eq.trans hu)).symm⟩

/-- For `k ≥ 1`, the `k`-fold composition `Nat.repeat (· ⋙ partialR) (k - 1) partialR` maps
`⟨k⟩ ⟶ ⟨l⟩` to a set of cardinality at most `1`. -/
theorem encard_functorHomImage_repeat_partialR_le_one {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    (functorHomImage (Nat.repeat (· ⋙ partialR) (k - 1) partialR) ⟨k⟩ ⟨l⟩).encard ≤ 1 := by
  have hu : ((Nat.repeat (· ⋙ partialR) (k - 1) partialR).obj ⟨k⟩).val = 0 := by
    rw [repeat_partialR_obj]; dsimp; omega
  have := subsingleton_catR_hom_of_val_zero
    (d := (Nat.repeat (· ⋙ partialR) (k - 1) partialR).obj ⟨l⟩) hu
  exact Set.encard_le_one_iff.mpr fun h₁ h₂ _ _ ↦ Subsingleton.elim h₁ h₂

/-- At `k = 0`, `partialR` maps `⟨0⟩ ⟶ ⟨l⟩` to a set of cardinality at most `1`. -/
theorem encard_functorHomImage_partialR_zero_le_one (l : ℕ) :
    (functorHomImage partialR ⟨0⟩ ⟨l⟩).encard ≤ 1 := by
  have := subsingleton_catR_hom_of_val_zero (u := partialR.obj ⟨0⟩) (d := partialR.obj ⟨l⟩) rfl
  exact Set.encard_le_one_iff.mpr fun h₁ h₂ _ _ ↦ Subsingleton.elim h₁ h₂

/-- Every pair of objects `(⟨k⟩, ⟨l⟩)` in `CatR` has Ramsey degree bounded by `1`. -/
theorem ramseyDegreePair_catR_le_one (k l : ℕ) : ramseyDegreePair (⟨k⟩ : CatR) ⟨l⟩ ≤ 1 := by
  have hsem := ramseyDegreePair_le_sInf_semigroup_of_fulfillsFP (Δ := {partialR}) (a := ⟨k⟩)
    (by rintro _ rfl; exact isFrank_partialR) (by rintro _ rfl; exact fulfillsFP_partialR) ⟨l⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact hsem.trans <| (biInf_le _ (endofunctorSemigroup.of rfl)).trans
      (encard_functorHomImage_partialR_zero_le_one l)
  · exact hsem.trans <| (biInf_le _ (repeat_mem_endofunctorSemigroup (hδ := rfl) (k - 1))).trans
      (encard_functorHomImage_repeat_partialR_le_one hk_pos l)

/-- `CatR` is a Ramsey category. -/
theorem isRamseyCategory_catR : IsRamseyCategory CatR := by
  rw [isRamseyCategory_iff_forall_ramseyDegree_eq_one]
  refine fun x ↦ le_antisymm ?_ (one_le_ramseyDegree x)
  rw [ramseyDegree_def]; exact iSup_le fun y ↦ ramseyDegreePair_catR_le_one x.val y.val

private lemma image_filter_orderFun_eq {l m : ℕ} (g : (⟨l⟩ : CatR) ⟶ ⟨m⟩) {a : Finset ℤ}
    (ha_sub : a ⊆ g.set) :
    ((finsetNatInterval l).filter (fun x ↦ g.orderFun x ∈ a)).image g.orderFun = a := by
  ext y; simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨_, ⟨_, hx_a⟩, hxy⟩ ↦ hxy ▸ hx_a, fun hy_a ↦ ?_⟩
  have hy_g : y ∈ (finsetNatInterval l).image g.orderFun := by
    rw [CatRHom.image_finsetNatInterval_orderFun]; exact ha_sub hy_a
  obtain ⟨x, hx_l, rfl⟩ := Finset.mem_image.mp hy_g
  exact ⟨x, ⟨hx_l, hy_a⟩, rfl⟩

/-- Pullback of a `k`-element subset `a ⊆ g.set` along `g : ⟨l⟩ ⟶ ⟨m⟩` in `CatR`. -/
private def pullbackCatRHom {k l m : ℕ} (g : (⟨l⟩ : CatR) ⟶ ⟨m⟩) (a : Finset ℤ)
    (ha_sub : a ⊆ g.set) (ha_card : a.card = k) : (⟨k⟩ : CatR) ⟶ ⟨l⟩ :=
  have ht_sub : (↑((finsetNatInterval l).filter (fun x ↦ g.orderFun x ∈ a)) : Set ℤ) ⊆
      natInterval l := by
    rw [← coe_finsetNatInterval, Finset.coe_subset]; exact Finset.filter_subset _ _
  ⟨(finsetNatInterval l).filter (fun x ↦ g.orderFun x ∈ a), ht_sub, by
    have hinj := (CatRHom.strictMonoOn_orderFun g).injOn.mono ht_sub
    rw [← Finset.card_image_of_injOn hinj, image_filter_orderFun_eq g ha_sub, ha_card]⟩

/-- Classical finite Ramsey theorem: for every `k, l, r : ℕ`, there exists `m : ℕ` such that for
every `r`-coloring `χ` of the `k`-element subsets of `[m]`, there exists an `l`-element subset
`b ⊆ [m]` all of whose `k`-element subsets receive the same color under `χ`. -/
theorem classical_ramsey (k l r : ℕ) :
    ∃ m : ℕ,
      ∀ χ : { a : Finset ℤ // (↑a : Set ℤ) ⊆ natInterval m ∧ a.card = k } → Fin r,
        ∃ b : Finset ℤ, (↑b : Set ℤ) ⊆ natInterval m ∧ b.card = l ∧
          ∀ (a₁ a₂ : { a : Finset ℤ // (↑a : Set ℤ) ⊆ natInterval m ∧ a.card = k }),
            a₁.1 ⊆ b → a₂.1 ⊆ b → χ a₁ = χ a₂ := by
  have hRP : HasRamseyProperty (⟨k⟩ : CatR) := isRamseyCategory_iff.mp isRamseyCategory_catR ⟨k⟩
  obtain ⟨c, hc⟩ := hasRamseyProperty_iff.mp hRP ⟨l⟩ r
  refine ⟨c.val, fun χ ↦ ?_⟩
  let χ' : ((⟨k⟩ : CatR) ⟶ c) → Fin r := fun u ↦ χ ⟨u.set, u.subset_interval, u.card_eq⟩
  obtain ⟨g, hg⟩ := hc χ'
  refine ⟨g.set, g.subset_interval, g.card_eq, fun a₁ a₂ ha₁ ha₂ ↦ ?_⟩
  let f₁ := pullbackCatRHom (m := c.val) g a₁.1 ha₁ a₁.2.2
  let f₂ := pullbackCatRHom (m := c.val) g a₂.1 ha₂ a₂.2.2
  have h1 : (⟨(f₁ ≫ g).set, (f₁ ≫ g).subset_interval, (f₁ ≫ g).card_eq⟩ :
      { a : Finset ℤ // (↑a : Set ℤ) ⊆ natInterval c.val ∧ a.card = k }) = a₁ :=
    Subtype.ext (image_filter_orderFun_eq g ha₁)
  have h2 : (⟨(f₂ ≫ g).set, (f₂ ≫ g).subset_interval, (f₂ ≫ g).card_eq⟩ :
      { a : Finset ℤ // (↑a : Set ℤ) ⊆ natInterval c.val ∧ a.card = k }) = a₂ :=
    Subtype.ext (image_filter_orderFun_eq g ha₂)
  simpa only [χ', h1, h2] using hg f₁ f₂

end SubsetCategoryAndClassicalRamsey

end Papers.arxiv_2205_10446
