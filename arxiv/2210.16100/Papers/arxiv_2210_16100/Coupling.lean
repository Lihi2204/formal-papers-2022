module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Disagreement Matchings, Joint Coupling Space, and Interpolating Sequence

This module constructs the uniform disagreement-matching coupling and adaptive interpolating
configuration sequence ${\bf Z}^{(0)}, \dots, {\bf Z}^{(n)}$ for the $k$-out-of-$E$ measure
$P_{k,E}$, and proves Observation 2.1.

## Main declarations

- `Papers.arxiv_2210_16100.disagreeSet`, `Papers.arxiv_2210_16100.disagree10`,
  `Papers.arxiv_2210_16100.disagree01`, `Papers.arxiv_2210_16100.disagreeDist`,
  `Papers.arxiv_2210_16100.IsDisagreementMatching`, `Papers.arxiv_2210_16100.matchingFinset`:
  disagreement loci, Hamming distance $d(x, y)$, and involutive disagreement matchings.
- `Papers.arxiv_2210_16100.CouplingSpace`, `Papers.arxiv_2210_16100.couplingWeight`,
  `Papers.arxiv_2210_16100.couplingMeasure`, `Papers.arxiv_2210_16100.couplingProb`: joint
  coupling space, point weights, and finite probability measure on $({\bf X}, {\bf Y}, \sigma)$.
- `Papers.arxiv_2210_16100.coupledZ`,
  `Papers.arxiv_2210_16100.coupledZ_apply_of_le_stoppingTime`,
  `Papers.arxiv_2210_16100.coupledZ_eq_of_ge_stoppingTime`,
  `Papers.arxiv_2210_16100.coupledZ_succ_eq_self_or_swapSites`,
  `Papers.arxiv_2210_16100.coupledZ_mem_sliceSet`: adaptive interpolating sequence
  ${\bf Z}^{(j)}$ and Observation 2.1.

## Source correspondence

- `\label{sect-Proof-main}`, `\label{Prelim}`: `disagreeSet`, `disagree10`, `disagree01`,
  `disagreeDist`, `card_disagree10_eq_card_disagree01`, `disagreeDist_eq_two_mul_card_disagree10`,
  `IsDisagreementMatching`, `matchingFinset`, `card_matchingFinset`,
  `uniformMatching_pair_prob_eq`, `CouplingSpace`, `couplingMeasure`, `couplingProb`.
- `\label{Z-def}`, `\label{Z-def-obs}`: `coupledZ`, `coupledZ_apply_of_le_stoppingTime`,
  `coupledZ_eq_of_ge_stoppingTime`, `coupledZ_succ_eq_self_or_swapSites`, `coupledZ_mem_sliceSet`.

## Formalization Notes

1. In the definition of a disagreement matching for $(x, y)$, the source writes the symmetric
   tautology "If $\sigma(e) = \sigma(f)$, then $\sigma(f) = \sigma(e)$" together with mapping
   type-$(1,0)$ disagreement points to type-$(0,1)$ disagreement points, where involutivity
   $\sigma(\sigma(e)) = e$ is intended and used throughout the proof. `IsDisagreementMatching`
   formalizes the intended involutive matching; the literal-condition counterexample is formalized
   in `Papers.arxiv_2210_16100.MainInequality`.
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-! ### Disagreement sets, Hamming distance, and involutive disagreement matchings -/

section DisagreementMatchings

/-- Finite set of disagreement coordinates $\{e \in E \mid x(e) \ne y(e)\}$ for $(x, y)$. -/
def disagreeSet {E : Type*} [Fintype E] (x y : E → Bool) : Finset E :=
  Finset.univ.filter fun e ↦ x e ≠ y e

/-- Definitional expansion of `disagreeSet`. -/
theorem disagreeSet_def {E : Type*} [Fintype E] (x y : E → Bool) :
    disagreeSet x y = Finset.univ.filter fun e ↦ x e ≠ y e := rfl

/-- Membership in `disagreeSet x y` holds iff $x(e) \ne y(e)$. -/
@[simp, grind =]
theorem mem_disagreeSet_iff {E : Type*} [Fintype E] {x y : E → Bool} {e : E} :
    e ∈ disagreeSet x y ↔ x e ≠ y e := by
  rw [disagreeSet_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ e, h⟩⟩

/-- Finite set of type-$(1, 0)$ disagreement coordinates $\{e \in E \mid x(e) = \mathrm{true}
\land y(e) = \mathrm{false}\}$. -/
def disagree10 {E : Type*} [Fintype E] (x y : E → Bool) : Finset E :=
  Finset.univ.filter fun e ↦ x e = true ∧ y e = false

/-- Definitional expansion of `disagree10`. -/
theorem disagree10_def {E : Type*} [Fintype E] (x y : E → Bool) :
    disagree10 x y = Finset.univ.filter fun e ↦ x e = true ∧ y e = false := rfl

/-- Membership in `disagree10 x y` holds iff $x(e) = \mathrm{true}$ and $y(e) = \mathrm{false}$. -/
@[simp, grind =]
theorem mem_disagree10_iff {E : Type*} [Fintype E] {x y : E → Bool} {e : E} :
    e ∈ disagree10 x y ↔ x e = true ∧ y e = false := by
  rw [disagree10_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ e, h⟩⟩

/-- Finite set of type-$(0, 1)$ disagreement coordinates $\{e \in E \mid x(e) = \mathrm{false}
\land y(e) = \mathrm{true}\}$. -/
def disagree01 {E : Type*} [Fintype E] (x y : E → Bool) : Finset E :=
  Finset.univ.filter fun e ↦ x e = false ∧ y e = true

/-- Definitional expansion of `disagree01`. -/
theorem disagree01_def {E : Type*} [Fintype E] (x y : E → Bool) :
    disagree01 x y = Finset.univ.filter fun e ↦ x e = false ∧ y e = true := rfl

/-- Membership in `disagree01 x y` holds iff $x(e) = \mathrm{false}$ and $y(e) = \mathrm{true}$. -/
@[simp, grind =]
theorem mem_disagree01_iff {E : Type*} [Fintype E] {x y : E → Bool} {e : E} :
    e ∈ disagree01 x y ↔ x e = false ∧ y e = true := by
  rw [disagree01_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ e, h⟩⟩

/-- Symmetry `disagree01 x y = disagree10 y x` between type-$(0,1)$ and type-$(1,0)$ loci. -/
theorem disagree01_eq_disagree10_comm {E : Type*} [Fintype E] (x y : E → Bool) :
    disagree01 x y = disagree10 y x := by
  ext e; simp [and_comm]

/-- Number of disagreement coordinates $d(x, y) = |\{e \in E \mid x(e) \ne y(e)\}|$. -/
def disagreeDist {E : Type*} [Fintype E] (x y : E → Bool) : ℕ :=
  (disagreeSet x y).card

/-- Definitional expansion of `disagreeDist`. -/
theorem disagreeDist_def {E : Type*} [Fintype E] (x y : E → Bool) :
    disagreeDist x y = (disagreeSet x y).card := rfl

/-- Symmetry $d(x, y) = d(y, x)$ of disagreement distance. -/
theorem disagreeDist_comm {E : Type*} [Fintype E] (x y : E → Bool) :
    disagreeDist x y = disagreeDist y x := by
  rw [disagreeDist_def, disagreeDist_def]
  congr 1; ext e; simp [ne_comm]

/-- Self-distance $d(x, x) = 0$. -/
@[simp, grind =]
theorem disagreeDist_self {E : Type*} [Fintype E] (x : E → Bool) :
    disagreeDist x x = 0 := by
  rw [disagreeDist_def]
  have hemp : disagreeSet x x = ∅ := by ext e; simp
  simp [hemp]

/-- Partition of `disagreeSet x y` into disjoint `disagree10 x y` and `disagree01 x y`. -/
theorem disagreeSet_eq_union {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) :
    disagreeSet x y = disagree10 x y ∪ disagree01 x y := by
  ext e; simp only [mem_disagreeSet_iff, Finset.mem_union, mem_disagree10_iff, mem_disagree01_iff]
  cases x e <;> cases y e <;> simp

/-- Disjointness of `disagree10 x y` and `disagree01 x y`. -/
theorem disjoint_disagree10_disagree01 {E : Type*} [Fintype E] (x y : E → Bool) :
    Disjoint (disagree10 x y) (disagree01 x y) :=
  Finset.disjoint_left.mpr fun _ h10 h01 ↦ by
    rcases mem_disagree10_iff.mp h10 with ⟨hx, _⟩
    rcases mem_disagree01_iff.mp h01 with ⟨hx', _⟩
    simp [hx] at hx'

/-- Additivity $d(x, y) = |\mathrm{disagree10}(x, y)| + |\mathrm{disagree01}(x, y)|$. -/
theorem disagreeDist_eq_add_card {E : Type*} [Fintype E] (x y : E → Bool) :
    disagreeDist x y = (disagree10 x y).card + (disagree01 x y).card := by
  classical
  rw [disagreeDist_def, disagreeSet_eq_union,
    Finset.card_union_of_disjoint (disjoint_disagree10_disagree01 x y)]

/-- For configurations $x, y$ in the same fixed-weight slice $\Omega_{k,E}$, the numbers of
type-$(1,0)$ and type-$(0,1)$ disagreement points are equal. -/
theorem card_disagree10_eq_card_disagree01 {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k) :
    (disagree10 x y).card = (disagree01 x y).card := by
  classical
  let s11 := Finset.univ.filter fun e : E ↦ x e = true ∧ y e = true
  have hx_eq : Finset.univ.filter (fun e : E ↦ x e = true) = s11 ∪ disagree10 x y := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_disagree10_iff, s11]
    cases x e <;> cases y e <;> simp
  have hy_eq : Finset.univ.filter (fun e : E ↦ y e = true) = s11 ∪ disagree01 x y := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_disagree01_iff, s11]
    cases x e <;> cases y e <;> simp
  have hdx : Disjoint s11 (disagree10 x y) := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp [s11] at h1 h2; simp [h1.2] at h2
  have hdy : Disjoint s11 (disagree01 x y) := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp [s11] at h1 h2; simp [h1.1] at h2
  have hwx : hammingWeight x = s11.card + (disagree10 x y).card := by
    rw [hammingWeight_def, hx_eq, Finset.card_union_of_disjoint hdx]
  have hwy : hammingWeight y = s11.card + (disagree01 x y).card := by
    rw [hammingWeight_def, hy_eq, Finset.card_union_of_disjoint hdy]
  rw [mem_sliceSet_iff] at hx hy
  omega

/-- For $x, y \in \Omega_{k,E}$, the disagreement distance satisfies
$d(x, y) = 2 |\mathrm{disagree10}(x, y)|$. -/
theorem disagreeDist_eq_two_mul_card_disagree10 {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k) :
    disagreeDist x y = 2 * (disagree10 x y).card := by
  rw [disagreeDist_eq_add_card, ← card_disagree10_eq_card_disagree01 hx hy]; omega

/-- Predicate asserting that $\sigma : E \to E$ is an involutive disagreement matching for $(x, y)$
extended by the identity on agreement singletons: $\sigma$ is an involution, fixes every $f$ with
$x(f) = y(f)$, and maps every type-$(1,0)$ coordinate to a type-$(0,1)$ coordinate. -/
def IsDisagreementMatching {E : Type*} (x y : E → Bool) (σ : E → E) : Prop :=
  Function.Involutive σ ∧
    (∀ f, x f = y f → σ f = f) ∧
    (∀ e, x e = true ∧ y e = false → x (σ e) = false ∧ y (σ e) = true)

/-- Definitional expansion of `IsDisagreementMatching`. -/
theorem isDisagreementMatching_def {E : Type*} (x y : E → Bool) (σ : E → E) :
    IsDisagreementMatching x y σ =
      (Function.Involutive σ ∧
        (∀ f, x f = y f → σ f = f) ∧
        (∀ e, x e = true ∧ y e = false → x (σ e) = false ∧ y (σ e) = true)) := rfl

/-- Unfolding equivalence for `IsDisagreementMatching`. -/
@[simp, grind =]
theorem isDisagreementMatching_iff {E : Type*} {x y : E → Bool} {σ : E → E} :
    IsDisagreementMatching x y σ ↔
      Function.Involutive σ ∧
        (∀ f, x f = y f → σ f = f) ∧
        (∀ e, x e = true ∧ y e = false → x (σ e) = false ∧ y (σ e) = true) := Iff.rfl

/-- An involutive disagreement matching on configurations in the same slice $\Omega_{k,E}$ also maps
every type-$(0,1)$ disagreement coordinate into a type-$(1,0)$ disagreement coordinate. -/
theorem IsDisagreementMatching.maps_disagree01 {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k)
    {σ : E → E} (hσ : IsDisagreementMatching x y σ) {e : E}
    (he : x e = false ∧ y e = true) :
    x (σ e) = true ∧ y (σ e) = false := by
  classical
  have himg : (disagree10 x y).image σ = disagree01 x y := by
    refine Finset.eq_of_subset_of_card_le (fun f hf ↦ ?_) ?_
    · rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
      exact mem_disagree01_iff.mpr (hσ.2.2 g (mem_disagree10_iff.mp hg))
    · rw [Finset.card_image_of_injective _ hσ.1.injective,
        card_disagree10_eq_card_disagree01 hx hy]
  have he' : e ∈ (disagree10 x y).image σ := by rw [himg]; exact mem_disagree01_iff.mpr he
  rcases Finset.mem_image.mp he' with ⟨g, hg, rfl⟩
  rw [hσ.1 g]
  exact mem_disagree10_iff.mp hg

/-- Under `IsDisagreementMatching x y σ` with $x, y \in \Omega_{k,E}$, $\sigma(e) = e$ iff
$x(e) = y(e)$. -/
theorem IsDisagreementMatching.apply_eq_self_iff {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k)
    {σ : E → E} (hσ : IsDisagreementMatching x y σ) (e : E) :
    σ e = e ↔ x e = y e := by
  refine ⟨fun hse ↦ ?_, hσ.2.1 e⟩
  by_contra hne
  cases hxe : x e <;> cases hye : y e
  · exact hne (hxe.trans hye.symm)
  · have h01 := hσ.maps_disagree01 hx hy ⟨hxe, hye⟩
    rw [hse, hxe] at h01; exact Bool.false_ne_true h01.1
  · have h10 := hσ.2.2 e ⟨hxe, hye⟩
    rw [hse, hxe] at h10; exact Bool.false_ne_true h10.1.symm
  · exact hne (hxe.trans hye.symm)

/-- Under `IsDisagreementMatching x y σ` with $x, y \in \Omega_{k,E}$ and $x(e) \ne y(e)$,
`x (σ e) = y e` and `y (σ e) = x e`. -/
theorem IsDisagreementMatching.val_apply_of_ne {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k)
    {σ : E → E} (hσ : IsDisagreementMatching x y σ) {e : E} (he : x e ≠ y e) :
    x (σ e) = y e ∧ y (σ e) = x e := by
  cases hxe : x e <;> cases hye : y e
  · exact absurd (hxe.trans hye.symm) he
  · exact hσ.maps_disagree01 hx hy ⟨hxe, hye⟩
  · exact hσ.2.2 e ⟨hxe, hye⟩
  · exact absurd (hxe.trans hye.symm) he

/-- Under `IsDisagreementMatching x y σ` with $x, y \in \Omega_{k,E}$, for every $e \in E$ we have
$x(\sigma(e)) = y(e)$ and $y(\sigma(e)) = x(e)$. -/
theorem IsDisagreementMatching.val_apply {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k)
    {σ : E → E} (hσ : IsDisagreementMatching x y σ) (e : E) :
    x (σ e) = y e ∧ y (σ e) = x e := by
  by_cases he : x e = y e
  · rw [hσ.2.1 e he]; exact ⟨he, he.symm⟩
  · exact hσ.val_apply_of_ne hx hy he

/-- Swapping $e$ and $\sigma(e)$ in $x \in \Omega_{k,E}$ preserves membership in $\Omega_{k,E}$. -/
theorem swapSites_matching_mem_sliceSet {E : Type*} [Fintype E] {k : ℕ}
    {x : E → Bool} (hx : x ∈ sliceSet E k) (σ : E → E) (e : E) :
    swapSites x e (σ e) ∈ sliceSet E k :=
  (swapSites_mem_sliceSet_iff x e (σ e)).mpr hx

/-- Finite set of all involutive disagreement matchings for $(x, y)$. -/
noncomputable def matchingFinset {E : Type*} [Fintype E] (x y : E → Bool) : Finset (E → E) :=
  @Finset.filter (E → E) (fun σ ↦ IsDisagreementMatching x y σ)
    (fun _ ↦ Classical.propDecidable _)
    (@Finset.univ (E → E) (Fintype.ofFinite (E → E)))

/-- Definitional expansion of `matchingFinset`. -/
theorem matchingFinset_def {E : Type*} [Fintype E] (x y : E → Bool) :
    matchingFinset x y =
      @Finset.filter (E → E) (fun σ ↦ IsDisagreementMatching x y σ)
        (fun _ ↦ Classical.propDecidable _)
        (@Finset.univ (E → E) (Fintype.ofFinite (E → E))) := rfl

/-- Membership in `matchingFinset x y` holds iff `IsDisagreementMatching x y σ`. -/
@[simp, grind =]
theorem mem_matchingFinset_iff {E : Type*} [Fintype E] {x y : E → Bool} {σ : E → E} :
    σ ∈ matchingFinset x y ↔ IsDisagreementMatching x y σ := by
  classical
  rw [matchingFinset_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
  exact ⟨And.right, fun h ↦ ⟨@Finset.mem_univ _ (Fintype.ofFinite _) σ, h⟩⟩

/-- Coercing `matchingFinset x y` to `Set (E → E)` yields `{σ | IsDisagreementMatching x y σ}`. -/
@[simp, grind =]
theorem coe_matchingFinset {E : Type*} [Fintype E] (x y : E → Bool) :
    (matchingFinset x y : Set (E → E)) = {σ | IsDisagreementMatching x y σ} := by
  ext σ; simp

/-- Equivalence between `matchingFinset x y` and bijections `disagree10 x y ≃ disagree01 x y`
when $x, y \in \Omega_{k,E}$. -/
private noncomputable def matchingEquivBij {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k) :
    {σ // σ ∈ matchingFinset x y} ≃ (disagree10 x y ≃ disagree01 x y) := by
  classical
  refine
    { toFun := fun ⟨σ, hσm⟩ ↦
        let hσ := mem_matchingFinset_iff.mp hσm
        { toFun := fun a ↦ ⟨σ a.1, mem_disagree01_iff.mpr (hσ.2.2 a.1 (mem_disagree10_iff.mp a.2))⟩
          invFun := fun b ↦ ⟨σ b.1,
            mem_disagree10_iff.mpr (hσ.maps_disagree01 hx hy (mem_disagree01_iff.mp b.2))⟩
          left_inv := fun a ↦ Subtype.ext (hσ.1 a.1)
          right_inv := fun b ↦ Subtype.ext (hσ.1 b.1) }
      invFun := fun bij ↦
        ⟨fun e ↦
          if h10 : e ∈ disagree10 x y then (bij ⟨e, h10⟩).1
          else if h01 : e ∈ disagree01 x y then (bij.symm ⟨e, h01⟩).1
          else e,
         mem_matchingFinset_iff.mpr ⟨fun e ↦ ?_, fun f hf ↦ ?_, fun e he ↦ ?_⟩⟩
      left_inv := fun ⟨σ, hσm⟩ ↦ ?_
      right_inv := fun bij ↦ ?_ }
  · by_cases h10 : e ∈ disagree10 x y
    · have h01 : (bij ⟨e, h10⟩).1 ∈ disagree01 x y := (bij ⟨e, h10⟩).2
      have hn10 : (bij ⟨e, h10⟩).1 ∉ disagree10 x y :=
        Finset.disjoint_right.mp (disjoint_disagree10_disagree01 x y) h01
      simp [h10, hn10, h01]
    · by_cases h01 : e ∈ disagree01 x y
      · have h10' : (bij.symm ⟨e, h01⟩).1 ∈ disagree10 x y := (bij.symm ⟨e, h01⟩).2
        simp [h10, h01, h10']
      · simp [h10, h01]
  · have hn10 : f ∉ disagree10 x y := by simp [hf]
    have hn01 : f ∉ disagree01 x y := by simp [hf]
    simp [hn10, hn01]
  · have h10 : e ∈ disagree10 x y := mem_disagree10_iff.mpr he
    simp only [h10, ↓reduceDIte]
    exact mem_disagree01_iff.mp (bij ⟨e, h10⟩).2
  · have hσ := mem_matchingFinset_iff.mp hσm
    ext e
    by_cases h10 : e ∈ disagree10 x y
    · simp [h10]
    · by_cases h01 : e ∈ disagree01 x y
      · simp [h10, h01]
      · have heq : x e = y e := by
          cases hxe : x e <;> cases hye : y e <;> simp_all
        simp [h10, h01, hσ.2.1 e heq]
  · ext ⟨e, he⟩
    simp

/-- For $x, y \in \Omega_{k,E}$, the number of involutive disagreement matchings equals
$|\mathrm{disagree10}(x, y)|!$. -/
theorem card_matchingFinset {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k) :
    (matchingFinset x y).card = ((disagree10 x y).card)! := by
  classical
  have hcard_eq : Fintype.card (disagree10 x y) = Fintype.card (disagree01 x y) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_disagree10_eq_card_disagree01 hx hy]
  have heq := Fintype.equivOfCardEq hcard_eq
  rw [← Fintype.card_coe, Fintype.card_congr (matchingEquivBij hx hy),
    Fintype.card_equiv heq, Fintype.card_coe]

/-- For $x, y \in \Omega_{k,E}$, `matchingFinset x y` is nonempty. -/
theorem matchingFinset_nonempty {E : Type*} [Fintype E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k) :
    (matchingFinset x y).Nonempty := by
  rw [← Finset.card_pos, card_matchingFinset hx hy]
  exact Nat.factorial_pos _

/-- Exact uniform pair-matching probability for $x, y \in \Omega_{k,E}$ with $e \ne f$ and
$d(x, y) > 0$: the fraction of $\sigma \in \mathrm{matchingFinset}(x, y)$ satisfying
$\sigma(e) = f$ equals $2 / d(x, y)$ when $e, f$ are opposite-type disagreement points, and $0$
otherwise. -/
theorem uniformMatching_pair_prob_eq {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k)
    {e f : E} (hef : e ≠ f) (hm : 0 < disagreeDist x y) :
    (((matchingFinset x y).filter fun σ : E → E ↦ σ e = f).card : ℝ) /
        ((matchingFinset x y).card : ℝ) =
      if x e ≠ y e ∧ x f ≠ y f ∧ x e ≠ x f then 2 / (disagreeDist x y : ℝ) else 0 := by
  have hr_eq : disagreeDist x y = 2 * (disagree10 x y).card :=
    disagreeDist_eq_two_mul_card_disagree10 hx hy
  let r := (disagree10 x y).card
  have hr_pos : 0 < r := by omega
  by_cases hcond : x e ≠ y e ∧ x f ≠ y f ∧ x e ≠ x f
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    rcases hcond with ⟨he_ne, hf_ne, hexf⟩
    have hcase : (e ∈ disagree10 x y ∧ f ∈ disagree01 x y) ∨
        (f ∈ disagree10 x y ∧ e ∈ disagree01 x y) := by
      cases hxe : x e <;> cases hye : y e <;> cases hxf : x f <;> cases hyf : y f <;> simp_all
    suffices hcard_flt : ((matchingFinset x y).filter fun σ : E → E ↦ σ e = f).card = (r - 1)! by
      rw [hcard_flt, card_matchingFinset hx hy, hr_eq]
      have hfac : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred hr_pos.ne').symm
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      have hfac0 : ((r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      change (((r - 1)! : ℕ) : ℝ) / ((r ! : ℕ) : ℝ) = 2 / ((2 * r : ℕ) : ℝ)
      rw [hfac]; push_cast; field_simp
    have count_bij : ∀ (a b : E) (ha : a ∈ disagree10 x y) (hb : b ∈ disagree01 x y),
        ((matchingFinset x y).filter fun σ : E → E ↦ σ a = b).card = (r - 1)! := by
      intro a b ha hb
      let s10 := (disagree10 x y).erase a
      let s01 := (disagree01 x y).erase b
      have hs10_card : s10.card = r - 1 := Finset.card_erase_of_mem ha
      have hs01_card : s01.card = r - 1 := by
        rw [Finset.card_erase_of_mem hb, ← card_disagree10_eq_card_disagree01 hx hy]
      have hsub_eq : Fintype.card s10 = Fintype.card s01 := by
        rw [Fintype.card_coe, Fintype.card_coe, hs10_card, hs01_card]
      let eqv0 := Fintype.equivOfCardEq hsub_eq
      rw [← Fintype.card_coe]
      let subBij : {bij : disagree10 x y ≃ disagree01 x y // (bij ⟨a, ha⟩).1 = b} ≃ (s10 ≃ s01) :=
        { toFun := fun ⟨bij, hab⟩ ↦
            { toFun := fun u ↦ ⟨(bij ⟨u.1, Finset.erase_subset _ _ u.2⟩).1,
                Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp u.2).1
                  (congrArg Subtype.val (bij.injective (Subtype.ext (h.trans hab.symm)))),
                  (bij ⟨u.1, Finset.erase_subset _ _ u.2⟩).2⟩⟩
              invFun := fun v ↦ ⟨(bij.symm ⟨v.1, Finset.erase_subset _ _ v.2⟩).1,
                Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp v.2).1
                  (by
                    have h' : bij.symm ⟨v.1, Finset.erase_subset _ _ v.2⟩ = ⟨a, ha⟩ :=
                      Subtype.ext h
                    have h'' := congrArg (fun z ↦ (bij z).1) h'
                    simpa [hab] using h''),
                  (bij.symm ⟨v.1, Finset.erase_subset _ _ v.2⟩).2⟩⟩
              left_inv := fun u ↦ Subtype.ext (by simp)
              right_inv := fun v ↦ Subtype.ext (by simp) }
          invFun := fun g ↦
            ⟨{ toFun := fun u ↦ if hu : u.1 = a then ⟨b, hb⟩ else
                  ⟨(g ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).1,
                   Finset.erase_subset _ _ (g ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).2⟩
               invFun := fun v ↦ if hv : v.1 = b then ⟨a, ha⟩ else
                  ⟨(g.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).1,
                   Finset.erase_subset _ _ (g.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).2⟩
               left_inv := fun u ↦ by
                 apply Subtype.ext
                 by_cases hu : u.1 = a
                 · simp [hu]
                 · have hne : (g ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).1 ≠ b :=
                     (Finset.mem_erase.mp (g ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).2).1
                   simp only [hu, ↓reduceDIte, hne]
                   exact congrArg Subtype.val (g.symm_apply_apply _)
               right_inv := fun v ↦ by
                 apply Subtype.ext
                 by_cases hv : v.1 = b
                 · simp [hv]
                 · have hne : (g.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).1 ≠ a :=
                     (Finset.mem_erase.mp (g.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).2).1
                   simp only [hv, ↓reduceDIte, hne]
                   exact congrArg Subtype.val (g.apply_symm_apply _) },
             by simp⟩
          left_inv := fun ⟨bij, hab⟩ ↦ by
            apply Subtype.ext; ext ⟨u, hu⟩
            by_cases hua : u = a
            · subst hua; simp [hab]
            · simp [hua]
          right_inv := fun g ↦ by
            ext ⟨u, hu⟩
            have hua : u ≠ a := (Finset.mem_erase.mp hu).1
            simp [hua] }
      let fltEquiv : {σ // σ ∈ (matchingFinset x y).filter fun σ : E → E ↦ σ a = b} ≃
          {bij : disagree10 x y ≃ disagree01 x y // (bij ⟨a, ha⟩).1 = b} :=
        { toFun := fun ⟨σ, hσf⟩ ↦
            ⟨matchingEquivBij hx hy ⟨σ, (Finset.mem_filter.mp hσf).1⟩,
             (Finset.mem_filter.mp hσf).2⟩
          invFun := fun ⟨bij, hab⟩ ↦
            let σ_full := (matchingEquivBij hx hy).symm bij
            ⟨σ_full.1, Finset.mem_filter.mpr ⟨σ_full.2, by
              have happ : matchingEquivBij hx hy σ_full = bij :=
                (matchingEquivBij hx hy).apply_symm_apply bij
              have hval : (matchingEquivBij hx hy σ_full ⟨a, ha⟩).1 = (bij ⟨a, ha⟩).1 :=
                congrArg (fun q : disagree10 x y ≃ disagree01 x y ↦ (q ⟨a, ha⟩).1) happ
              exact hval.trans hab⟩⟩
          left_inv := fun ⟨σ, hσf⟩ ↦ Subtype.ext (congrArg
            (fun z : {σ // σ ∈ matchingFinset x y} ↦ z.1)
            ((matchingEquivBij hx hy).symm_apply_apply ⟨σ, (Finset.mem_filter.mp hσf).1⟩))
          right_inv := fun ⟨bij, _⟩ ↦ Subtype.ext
            ((matchingEquivBij hx hy).apply_symm_apply bij) }
      rw [Fintype.card_congr (fltEquiv.trans subBij), Fintype.card_equiv eqv0, Fintype.card_coe,
        hs10_card]
    rcases hcase with ⟨he10, hf01⟩ | ⟨hf10, he01⟩
    · exact count_bij e f he10 hf01
    · have hflt_eq : ((matchingFinset x y).filter fun σ : E → E ↦ σ e = f) =
          (matchingFinset x y).filter fun σ : E → E ↦ σ f = e := by
        ext σ; simp only [Finset.mem_filter, mem_matchingFinset_iff]
        exact ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, by rw [← h, hσ.1 e]⟩,
          fun ⟨hσ, h⟩ ↦ ⟨hσ, by rw [← h, hσ.1 f]⟩⟩
      rw [hflt_eq]
      exact count_bij f e hf10 he01
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    have hemp : ((matchingFinset x y).filter fun σ : E → E ↦ σ e = f) = ∅ := by
      ext σ; simp only [Finset.mem_filter, mem_matchingFinset_iff, Finset.notMem_empty, iff_false,
        not_and]
      intro hσ hsef
      apply hcond
      have he_ne : x e ≠ y e := fun heq ↦ hef ((hσ.2.1 e heq).symm.trans hsef)
      have hf_ne : x f ≠ y f := fun heq ↦ by
        have hfe : σ f = e := by rw [← hsef, hσ.1 e]
        exact hef.symm ((hσ.2.1 f heq).symm.trans hfe)
      have hexf : x e ≠ x f := by
        rcases hσ.val_apply_of_ne hx hy he_ne with ⟨hxs, _⟩
        rw [hsef] at hxs
        exact fun hxx ↦ he_ne (hxx.trans hxs)
      exact ⟨he_ne, hf_ne, hexf⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Upper bound `≤ 2 / d(x, y)` on the uniform pair-matching fraction for any $e \ne f$ and
$x, y \in \Omega_{k,E}$ with $d(x, y) > 0$. -/
theorem uniformMatching_pair_prob_le {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    {x y : E → Bool} (hx : x ∈ sliceSet E k) (hy : y ∈ sliceSet E k)
    {e f : E} (hef : e ≠ f) (hm : 0 < disagreeDist x y) :
    (((matchingFinset x y).filter fun σ : E → E ↦ σ e = f).card : ℝ) /
        ((matchingFinset x y).card : ℝ) ≤
      2 / (disagreeDist x y : ℝ) := by
  rw [uniformMatching_pair_prob_eq hx hy hef hm]
  split_ifs
  · exact le_rfl
  · positivity

end DisagreementMatchings

/-! ### Joint coupling space and finite probability measure -/

section JointCoupling

/-- Joint coupling sample space `(X, Y, σ)` over finite ground set `E`. -/
abbrev CouplingSpace (E : Type*) : Type _ := (E → Bool) × (E → Bool) × (E → E)

/-- Local discrete measurable space on `E`. -/
local instance instMeasurableSpaceDiscrete (E : Type*) : MeasurableSpace E := ⊤

/-- Point weight of `ω = (x, y, σ)` under the uniform disagreement-matching coupling on
$\Omega_{k,E}$. -/
noncomputable def couplingWeight {E : Type*} [Fintype E] (k : ℕ) (ω : CouplingSpace E) : ℝ≥0∞ :=
  @ite _ (ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ ω.2.2 ∈ matchingFinset ω.1 ω.2.1)
    (Classical.propDecidable _)
    ((((Fintype.card E).choose k : ℝ≥0∞)⁻¹ * ((Fintype.card E).choose k : ℝ≥0∞)⁻¹) *
      ((matchingFinset ω.1 ω.2.1).card : ℝ≥0∞)⁻¹)
    0

/-- Definitional expansion of `couplingWeight`. -/
theorem couplingWeight_def {E : Type*} [Fintype E] (k : ℕ) (ω : CouplingSpace E) :
    couplingWeight k ω =
      @ite _ (ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ ω.2.2 ∈ matchingFinset ω.1 ω.2.1)
        (Classical.propDecidable _)
        ((((Fintype.card E).choose k : ℝ≥0∞)⁻¹ * ((Fintype.card E).choose k : ℝ≥0∞)⁻¹) *
          ((matchingFinset ω.1 ω.2.1).card : ℝ≥0∞)⁻¹)
        0 := rfl

/-- Point weight of a valid triple `(x, y, σ)` in $\Omega_{k,E}^2 \times \mathcal{M}(x, y)$. -/
theorem couplingWeight_of_mem {E : Type*} [Fintype E] {k : ℕ} {ω : CouplingSpace E}
    (h : ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ ω.2.2 ∈ matchingFinset ω.1 ω.2.1) :
    couplingWeight k ω =
      (((Fintype.card E).choose k : ℝ≥0∞)⁻¹ * ((Fintype.card E).choose k : ℝ≥0∞)⁻¹) *
        ((matchingFinset ω.1 ω.2.1).card : ℝ≥0∞)⁻¹ := by
  rw [couplingWeight_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hc ↦ absurd h hc

/-- Point weight outside $\Omega_{k,E}^2 \times \mathcal{M}(x, y)$ is $0$. -/
theorem couplingWeight_of_not_mem {E : Type*} [Fintype E] {k : ℕ} {ω : CouplingSpace E}
    (h : ¬(ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ ω.2.2 ∈ matchingFinset ω.1 ω.2.1)) :
    couplingWeight k ω = 0 := by
  rw [couplingWeight_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hc ↦ absurd hc h

/-- Joint coupling measure on `(X, Y, σ)` where `X, Y ~ P_{k,E}` independently and `σ` is uniform
on `matchingFinset X Y`. -/
noncomputable def couplingMeasure (E : Type*) [Fintype E] (k : ℕ) : Measure (CouplingSpace E) :=
  Measure.sum fun ω : CouplingSpace E ↦ couplingWeight k ω • Measure.dirac ω

/-- Definitional expansion of `couplingMeasure`. -/
theorem couplingMeasure_def (E : Type*) [Fintype E] (k : ℕ) :
    couplingMeasure E k =
      Measure.sum fun ω : CouplingSpace E ↦ couplingWeight k ω • Measure.dirac ω := rfl

/-- Real-valued probability of an event `S` under `couplingMeasure E k`. -/
noncomputable def couplingProb (E : Type*) [Fintype E] (k : ℕ) (S : Set (CouplingSpace E)) : ℝ :=
  (couplingMeasure E k).real S

/-- Definitional expansion of `couplingProb`. -/
theorem couplingProb_def (E : Type*) [Fintype E] (k : ℕ) (S : Set (CouplingSpace E)) :
    couplingProb E k S = (couplingMeasure E k).real S := rfl

private lemma sum_couplingSpace_eq {E : Type*} [Fintype E] [Fintype (CouplingSpace E)]
    {M : Type*} [AddCommMonoid M] (k : ℕ) (f : CouplingSpace E → M)
    (hf : ∀ ω : CouplingSpace E,
      ¬(ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ ω.2.2 ∈ matchingFinset ω.1 ω.2.1) →
      f ω = 0) :
    ∑ ω : CouplingSpace E, f ω =
      ∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k, ∑ σ ∈ matchingFinset x y, f (x, y, σ) := by
  classical
  have h1 : (∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k, ∑ σ ∈ matchingFinset x y, f (x, y, σ)) =
      ∑ s ∈ (sliceFinset E k ×ˢ sliceFinset E k).sigma (fun p ↦ matchingFinset p.1 p.2),
        f (s.1.1, s.1.2, s.2) := by
    rw [Finset.sum_sigma]
    dsimp only
    rw [← Finset.sum_product']
  rw [h1]
  let valid : Finset (CouplingSpace E) :=
    Finset.univ.filter fun ω : CouplingSpace E ↦
      ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ ω.2.2 ∈ matchingFinset ω.1 ω.2.1
  have hsub : ∑ ω : CouplingSpace E, f ω = ∑ ω ∈ valid, f ω :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hnot ↦
      hf ω fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).symm
  rw [hsub]
  refine Finset.sum_bij (fun ω _ ↦ ⟨(ω.1, ω.2.1), ω.2.2⟩)
    (fun ω hω ↦ by
      rcases (Finset.mem_filter.mp hω).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨mem_sliceFinset_iff.mpr h1, mem_sliceFinset_iff.mpr h2⟩, h3⟩)
    (fun a _ b _ h ↦ by
      rcases a with ⟨a1, a21, a22⟩
      rcases b with ⟨b1, b21, b22⟩
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl)
    (fun s hs ↦ by
      rcases Finset.mem_sigma.mp hs with ⟨hp, h3⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact ⟨(s.1.1, s.1.2, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_sliceFinset_iff.mp h1, mem_sliceFinset_iff.mp h2, h3⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Whenever $k \le |E|$, `couplingMeasure E k` is a probability measure. -/
theorem isProbabilityMeasure_couplingMeasure {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) : IsProbabilityMeasure (couplingMeasure E k) := by
  classical
  let _ : Fintype (CouplingSpace E) := Fintype.ofFinite (CouplingSpace E)
  refine ⟨?_⟩
  rw [couplingMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, tsum_fintype]
  rw [sum_couplingSpace_eq k _ fun _ hnot ↦ couplingWeight_of_not_mem hnot]
  have hc_ne : ((Fintype.card E).choose k : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hc_top : ((Fintype.card E).choose k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hinner : ∀ x ∈ sliceFinset E k, ∀ y ∈ sliceFinset E k,
      ∑ σ ∈ matchingFinset x y, couplingWeight k (x, y, σ) =
        ((Fintype.card E).choose k : ℝ≥0∞)⁻¹ * ((Fintype.card E).choose k : ℝ≥0∞)⁻¹ := by
    intro x hx y hy
    have hxs : x ∈ sliceSet E k := mem_sliceFinset_iff.mp hx
    have hys : y ∈ sliceSet E k := mem_sliceFinset_iff.mp hy
    have hm_ne : ((matchingFinset x y).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (matchingFinset_nonempty hxs hys)).ne'
    have hm_top : ((matchingFinset x y).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [Finset.sum_congr rfl fun σ hσ ↦ couplingWeight_of_mem ⟨hxs, hys, hσ⟩]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, ENNReal.mul_inv_cancel hm_ne hm_top, mul_one]
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hinner x hx y hy]
  rw [Finset.sum_const, card_sliceFinset, nsmul_eq_mul,
    Finset.sum_const, card_sliceFinset, nsmul_eq_mul]
  set c : ℝ≥0∞ := ((Fintype.card E).choose k : ℝ≥0∞)
  rw [← mul_assoc c c⁻¹ c⁻¹, ENNReal.mul_inv_cancel hc_ne hc_top, one_mul,
    ENNReal.mul_inv_cancel hc_ne hc_top]

/-- For every $k$, `couplingMeasure E k` is a finite measure. -/
instance instIsFiniteMeasureCouplingMeasure (E : Type*) [Fintype E] (k : ℕ) :
    IsFiniteMeasure (couplingMeasure E k) := by
  classical
  let _ : Fintype (CouplingSpace E) := Fintype.ofFinite (CouplingSpace E)
  refine ⟨?_⟩
  rw [couplingMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun ω _ ↦ ?_
  by_cases h : ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ ω.2.2 ∈ matchingFinset ω.1 ω.2.1
  · rw [couplingWeight_of_mem h]
    have hm_ne : ((matchingFinset ω.1 ω.2.1).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨ω.2.2, h.2.2⟩).ne'
    have hk_le : k ≤ Fintype.card E := h.1 ▸ hammingWeight_le_card ω.1
    have hc_ne : ((Fintype.card E).choose k : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc_ne))
        (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc_ne)))
      (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm_ne))
  · rw [couplingWeight_of_not_mem h]; simp

/-- Nonnegativity of `couplingProb`. -/
theorem couplingProb_nonneg {E : Type*} [Fintype E] (k : ℕ) (S : Set (CouplingSpace E)) :
    0 ≤ couplingProb E k S := by rw [couplingProb_def]; exact measureReal_nonneg

/-- Finite subadditivity of `couplingProb`. -/
theorem couplingProb_union_le {E : Type*} [Fintype E] (k : ℕ) (S₁ S₂ : Set (CouplingSpace E)) :
    couplingProb E k (S₁ ∪ S₂) ≤ couplingProb E k S₁ + couplingProb E k S₂ :=
  measureReal_union_le S₁ S₂

/-- Monotonicity of `couplingProb`. -/
theorem couplingProb_mono {E : Type*} [Fintype E] (k : ℕ) {S₁ S₂ : Set (CouplingSpace E)}
    (hS : S₁ ⊆ S₂) : couplingProb E k S₁ ≤ couplingProb E k S₂ :=
  measureReal_mono hS (measure_ne_top _ _)

/-- Finite-sum formula for `couplingProb E k S` over `(x, y, σ)`. -/
theorem couplingProb_eq_sum_pairs {E : Type*} [Fintype E] (k : ℕ) (S : Set (CouplingSpace E)) :
    couplingProb E k S =
      ∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k, ∑ σ ∈ matchingFinset x y,
        @ite _ ((x, y, σ) ∈ S) (Classical.propDecidable _)
          ((((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
            ((matchingFinset x y).card : ℝ)⁻¹)
          0 := by
  classical
  let _ : Fintype (CouplingSpace E) := Fintype.ofFinite (CouplingSpace E)
  rw [couplingProb_def, measureReal_def, couplingMeasure_def,
    Measure.sum_apply _ (Set.toFinite S).measurableSet]
  simp only [smul_apply, Measure.dirac_apply' _ (Set.toFinite S).measurableSet,
    Set.indicator_apply, smul_eq_mul, tsum_fintype]
  rw [ENNReal.toReal_sum (fun ω _ ↦ by
    by_cases h : ω ∈ S
    · by_cases hw : ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧
          ω.2.2 ∈ matchingFinset ω.1 ω.2.1
      · rw [couplingWeight_of_mem hw]
        have hm_ne : (matchingFinset ω.1 ω.2.1).Nonempty := ⟨ω.2.2, hw.2.2⟩
        have hk_le : k ≤ Fintype.card E := hw.1 ▸ hammingWeight_le_card ω.1
        have hc_ne : (Fintype.card E).choose k ≠ 0 := (Nat.choose_pos hk_le).ne'
        simp [h, ENNReal.mul_eq_top, hm_ne.ne_empty, hc_ne]
      · rw [couplingWeight_of_not_mem hw]; simp
    · simp [h]),
    sum_couplingSpace_eq k _ fun ω hnot ↦ by rw [couplingWeight_of_not_mem hnot]; simp]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
    Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hxs : x ∈ sliceSet E k := mem_sliceFinset_iff.mp hx
  have hys : y ∈ sliceSet E k := mem_sliceFinset_iff.mp hy
  rw [couplingWeight_of_mem ⟨hxs, hys, hσ⟩]
  by_cases hS : (x, y, σ) ∈ S <;> simp [hS]

/-- Counting formula for `(X, Y)` events under `couplingProb E k`. -/
theorem couplingProb_xy_mem_card {E : Type*} [Fintype E] (k : ℕ)
    (S : Set ((E → Bool) × (E → Bool))) :
    couplingProb E k {ω | (ω.1, ω.2.1) ∈ S} =
      ((@Finset.filter _ (· ∈ S) (fun _ ↦ Classical.propDecidable _)
        (sliceFinset E k ×ˢ sliceFinset E k)).card : ℝ) /
        (((Fintype.card E).choose k : ℝ) ^ 2) := by
  classical
  rw [couplingProb_eq_sum_pairs]
  have hinner : ∀ x ∈ sliceFinset E k, ∀ y ∈ sliceFinset E k,
      (∑ σ ∈ matchingFinset x y,
        if (x, y, σ) ∈ {ω : CouplingSpace E | (ω.1, ω.2.1) ∈ S} then
          (((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
            ((matchingFinset x y).card : ℝ)⁻¹
        else 0) =
        if (x, y) ∈ S then
          ((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹
        else 0 := by
    intro x hx y hy
    have hxs : x ∈ sliceSet E k := mem_sliceFinset_iff.mp hx
    have hys : y ∈ sliceSet E k := mem_sliceFinset_iff.mp hy
    have hm_ne : ((matchingFinset x y).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (matchingFinset_nonempty hxs hys)).ne'
    by_cases hxy : (x, y) ∈ S
    · simp only [Set.mem_ofPred_eq, hxy, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      rw [mul_left_comm, mul_inv_cancel₀ hm_ne, mul_one]
    · simp only [Set.mem_ofPred_eq, hxy, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hinner x hx y hy]
  rw [← Finset.sum_product']
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ S <;> simp [hp, div_eq_mul_inv, sq]

/-- Product-event factorization `P(X ∈ B₁, Y ∈ B₂) = P_{k,E}(B₁) P_{k,E}(B₂)`. -/
theorem couplingProb_xy_mem_prod {E : Type*} [Fintype E] {k : ℕ} (_hk : k ≤ Fintype.card E)
    (B₁ B₂ : Set (E → Bool)) :
    couplingProb E k {ω | ω.1 ∈ B₁ ∧ ω.2.1 ∈ B₂} = kOutOfEProb E k B₁ * kOutOfEProb E k B₂ := by
  classical
  have heq : {ω : CouplingSpace E | ω.1 ∈ B₁ ∧ ω.2.1 ∈ B₂} =
      {ω | (ω.1, ω.2.1) ∈ B₁ ×ˢ B₂} := rfl
  rw [heq, couplingProb_xy_mem_card, kOutOfEProb_eq_card_filter_div,
    kOutOfEProb_eq_card_filter_div, div_mul_div_comm, ← sq, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Set.mem_prod]
  tauto

/-- Joint law of `(X, Y)` under `couplingMeasure E k` equals `P_{k,E} ⊗ P_{k,E}`. -/
theorem map_xy_couplingMeasure (E : Type*) [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E) :
    (couplingMeasure E k).map (fun ω : CouplingSpace E ↦ (ω.1, ω.2.1)) =
      (kOutOfEMeasure E k).prod (kOutOfEMeasure E k) := by
  classical
  let _ := isProbabilityMeasure_couplingMeasure hk
  let _ := isProbabilityMeasure_kOutOfEMeasure hk
  let _ : Fintype ((E → Bool) × (E → Bool)) := Fintype.ofFinite _
  ext S hs
  rw [Measure.map_apply (measurable_of_finite _) hs]
  have hunion : S = ⋃ p ∈ (S.toFinset : Set ((E → Bool) × (E → Bool))), {p} := by ext p; simp
  rw [hunion, Set.preimage_iUnion₂, measure_biUnion S.toFinset.countable_toSet
    (fun a _ b _ hab ↦ (Set.disjoint_singleton.mpr hab).preimage _)
    (fun _ _ ↦ (Set.toFinite _).measurableSet), measure_biUnion S.toFinset.countable_toSet
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ measurableSet_singleton _)]
  refine tsum_congr fun ⟨p, _⟩ ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  have hpre : (fun ω : CouplingSpace E ↦ (ω.1, ω.2.1)) ⁻¹' {p} =
      {ω : CouplingSpace E | ω.1 ∈ ({p.1} : Set (E → Bool)) ∧
        ω.2.1 ∈ ({p.2} : Set (E → Bool))} := by ext ω; simp [Prod.ext_iff]
  have hsing : ({p} : Set ((E → Bool) × (E → Bool))) = {p.1} ×ˢ {p.2} := by
    ext q; simp [Prod.ext_iff]
  change (couplingMeasure E k).real ((fun ω : CouplingSpace E ↦ (ω.1, ω.2.1)) ⁻¹' {p}) =
    ((kOutOfEMeasure E k).prod (kOutOfEMeasure E k)).real {p}
  rw [hpre, ← couplingProb_def, couplingProb_xy_mem_prod hk, hsing, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul]; rfl

/-- Marginal probability `P(X ∈ B) = P_{k,E}(B)` under `couplingProb E k`. -/
theorem couplingProb_fst_mem {E : Type*} [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E)
    (B : Set (E → Bool)) : couplingProb E k {ω | ω.1 ∈ B} = kOutOfEProb E k B := by
  simpa [kOutOfEProb_univ hk] using couplingProb_xy_mem_prod hk B Set.univ

/-- Marginal probability `P(Y ∈ B) = P_{k,E}(B)` under `couplingProb E k`. -/
theorem couplingProb_snd_fst_mem {E : Type*} [Fintype E] {k : ℕ} (hk : k ≤ Fintype.card E)
    (B : Set (E → Bool)) : couplingProb E k {ω | ω.2.1 ∈ B} = kOutOfEProb E k B := by
  simpa [kOutOfEProb_univ hk] using couplingProb_xy_mem_prod hk Set.univ B

/-- Exchangeability of `(X, Y)` under `couplingProb E k`. -/
theorem couplingProb_xy_swap {E : Type*} [Fintype E] {k : ℕ} (_hk : k ≤ Fintype.card E)
    (S : Set ((E → Bool) × (E → Bool))) :
    couplingProb E k {ω | (ω.2.1, ω.1) ∈ S} = couplingProb E k {ω | (ω.1, ω.2.1) ∈ S} := by
  classical
  have h1 : {ω : CouplingSpace E | (ω.2.1, ω.1) ∈ S} =
      {ω | (ω.1, ω.2.1) ∈ Prod.swap ⁻¹' S} := rfl
  rw [h1, couplingProb_xy_mem_card, couplingProb_xy_mem_card]
  congr 1
  exact congrArg Nat.cast (Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨hpx, hpy⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpy, hpx⟩, hp2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    fun q hq ↦ ⟨q.swap, by
      rcases Finset.mem_filter.mp hq with ⟨hq1, hq2⟩
      rcases Finset.mem_product.mp hq1 with ⟨hqx, hqy⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqy, hqx⟩, by simpa using hq2⟩,
      Prod.swap_swap q⟩)

/-- Uniform matching pair bound: conditioning on any `(X, Y)` event with $d(X, Y) \ge c > 0$,
the conditional probability that $\sigma(e) = f$ ($e \ne f$) is at most $2 / c$. -/
theorem couplingProb_pair_match_le {E : Type*} [Fintype E] {k : ℕ}
    (S : Set ((E → Bool) × (E → Bool))) {c : ℝ} (hc : 0 < c) {e f : E} (hef : e ≠ f) :
    couplingProb E k
        {ω | (ω.1, ω.2.1) ∈ S ∧ c ≤ (disagreeDist ω.1 ω.2.1 : ℝ) ∧ ω.2.2 e = f} ≤
      (2 / c) *
        couplingProb E k {ω | (ω.1, ω.2.1) ∈ S ∧ c ≤ (disagreeDist ω.1 ω.2.1 : ℝ)} := by
  classical
  rw [couplingProb_eq_sum_pairs, couplingProb_eq_sum_pairs, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hxs : x ∈ sliceSet E k := mem_sliceFinset_iff.mp hx
  have hys : y ∈ sliceSet E k := mem_sliceFinset_iff.mp hy
  by_cases hxy : (x, y) ∈ S ∧ c ≤ (disagreeDist x y : ℝ)
  · have hd_pos : 0 < disagreeDist x y := Nat.cast_pos.mp (lt_of_lt_of_le hc hxy.2)
    have hm_ne : ((matchingFinset x y).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (matchingFinset_nonempty hxs hys)).ne'
    let w : ℝ := (((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
      ((matchingFinset x y).card : ℝ)⁻¹
    have hprob := (uniformMatching_pair_prob_le hxs hys hef hd_pos).trans
      (div_le_div_of_nonneg_left (by norm_num) hc hxy.2)
    have hstep := mul_le_mul_of_nonneg_right hprob
      (show 0 ≤ ((matchingFinset x y).card : ℝ) * w by positivity)
    dsimp only [w] at hstep
    rw [← mul_assoc, div_mul_cancel₀ _ hm_ne] at hstep
    calc
      (∑ σ ∈ matchingFinset x y,
          @ite ℝ ((x, y, σ) ∈ {ω | (ω.1, ω.2.1) ∈ S ∧ c ≤ (disagreeDist ω.1 ω.2.1 : ℝ) ∧
            ω.2.2 e = f}) (Classical.propDecidable _) w 0)
        = (((matchingFinset x y).filter fun σ : E → E ↦ σ e = f).card : ℝ) * w := by
            have hf : ∀ σ ∈ matchingFinset x y,
                (@ite ℝ ((x, y, σ) ∈ {ω | (ω.1, ω.2.1) ∈ S ∧ c ≤ (disagreeDist ω.1 ω.2.1 : ℝ) ∧
                  ω.2.2 e = f}) (Classical.propDecidable _) w 0) =
                (if σ e = f then (1 : ℝ) else 0) * w := fun σ _ ↦ by
              simp only [Set.mem_ofPred_eq, hxy, true_and]; split_ifs <;> ring
            rw [Finset.sum_congr rfl hf, ← Finset.sum_mul, Finset.sum_boole]
      _ ≤ (2 / c) * (((matchingFinset x y).card : ℝ) * w) := by
            dsimp only [w]; linarith
      _ = (2 / c) * (∑ σ ∈ matchingFinset x y,
          @ite ℝ ((x, y, σ) ∈ {ω | (ω.1, ω.2.1) ∈ S ∧ c ≤ (disagreeDist ω.1 ω.2.1 : ℝ)})
            (Classical.propDecidable _) w 0) := by
            congr 1
            simp only [Set.mem_ofPred_eq, hxy, and_self, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
  · have h1 : ∀ σ : E → E, ¬((x, y) ∈ S ∧ c ≤ (disagreeDist x y : ℝ) ∧ σ e = f) := fun σ h ↦
      hxy ⟨h.1, h.2.1⟩
    simp only [Set.mem_ofPred_eq, hxy, h1, ↓reduceIte, Finset.sum_const_zero, mul_zero, le_rfl]

end JointCoupling

/-! ### Interpolating configuration sequence ${\bf Z}^{(j)}$ and Observation 2.1 -/

section CoupledProcess

/-- Adaptive interpolating sequence ${\bf Z}^{(j)}$ from Eq. (437)–(445). -/
noncomputable def coupledZ {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : CouplingSpace E) : ℕ → (E → Bool)
  | 0 => ω.1
  | j + 1 =>
      @dite _ (j + 1 ≤ stoppingTime A T ω.1) (Classical.propDecidable _)
        (fun hj ↦
          let ej := querySeq T ω.1
            ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans (stoppingTime_le_card A T ω.1))⟩
          fun e ↦ @ite _ (e = ej ∨ e = ω.2.2 ej) (Classical.propDecidable _)
            (ω.2.1 e) (coupledZ A T ω j e))
        (fun _ ↦ coupledZ A T ω j)

/-- Base step ${\bf Z}^{(0)} = {\bf X}$. -/
@[simp, grind =]
theorem coupledZ_zero {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : CouplingSpace E) :
    coupledZ A T ω 0 = ω.1 := rfl

/-- Stepwise recurrence for `coupledZ` when $j + 1 \le \tau({\bf X})$. -/
theorem coupledZ_succ_of_le {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : CouplingSpace E) {j : ℕ}
    (hj : j + 1 ≤ stoppingTime A T ω.1) :
    coupledZ A T ω (j + 1) =
      let ej := querySeq T ω.1
        ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans (stoppingTime_le_card A T ω.1))⟩
      fun e ↦ @ite _ (e = ej ∨ e = ω.2.2 ej) (Classical.propDecidable _)
        (ω.2.1 e) (coupledZ A T ω j e) :=
  dite_eq_left hj

/-- Stepwise recurrence for `coupledZ` when $\tau({\bf X}) < j + 1$. -/
theorem coupledZ_succ_of_gt {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : CouplingSpace E) {j : ℕ}
    (hj : stoppingTime A T ω.1 < j + 1) :
    coupledZ A T ω (j + 1) = coupledZ A T ω j :=
  dite_eq_right (not_le_of_gt hj)

/-- Observation 2.1 (second part): for all $j \ge \tau({\bf X})$, ${\bf Z}^{(j)} =
{\bf Z}^{(\tau({\bf X}))}$. -/
theorem coupledZ_eq_of_ge_stoppingTime {E : Type*} [Fintype E] (A : Set (E → Bool))
    (T : DecisionTree E) (ω : CouplingSpace E) {j : ℕ}
    (hj : stoppingTime A T ω.1 ≤ j) :
    coupledZ A T ω j = coupledZ A T ω (stoppingTime A T ω.1) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hj]
  | succ m ih =>
      rcases eq_or_lt_of_le hj with heq | hlt
      · rw [heq]
      · rw [coupledZ_succ_of_gt A T ω hlt, ih (Nat.lt_succ_iff.mp hlt)]

/-- Observation 2.1 (first part): for $j \le \tau({\bf X})$, ${\bf Z}^{(j)}$ equals ${\bf Y}$ on
${\bf e}_{[j]} \cup \sigma({\bf e}_{[j]})$ and ${\bf X}$ elsewhere. -/
theorem coupledZ_apply_of_le_stoppingTime {E : Type*} [Fintype E]
    (A : Set (E → Bool)) (T : DecisionTree E) (ω : CouplingSpace E) {j : ℕ}
    (hj : j ≤ stoppingTime A T ω.1) (e : E) :
    coupledZ A T ω j e =
      @ite _ (e ∈ (queriedFinset T ω.1 j : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 j : Set E))
        (Classical.propDecidable _) (ω.2.1 e) (ω.1 e) := by
  classical
  induction j with
  | zero => simp
  | succ m ih =>
      have hm_le : m ≤ stoppingTime A T ω.1 := Nat.le_of_succ_le hj
      have hm_lt : m < Fintype.card E :=
        lt_of_lt_of_le (Nat.lt_succ_self m) (hj.trans (stoppingTime_le_card A T ω.1))
      rw [coupledZ_succ_of_le A T ω hj]
      dsimp only
      rw [ih hm_le, queriedFinset_succ T ω.1 hm_lt]
      set ej := querySeq T ω.1 ⟨m, hm_lt⟩
      set Q := queriedFinset T ω.1 m
      simp only [Finset.coe_insert, Set.insert_union, Set.image_insert_eq]
      by_cases h1 : e = ej <;> by_cases h2 : e = ω.2.2 ej <;>
        by_cases h3 : e ∈ (Q : Set E) ∪ ω.2.2 '' (Q : Set E) <;>
        simp [h1, h2, h3] at *

/-- At each step $j + 1 \le \tau({\bf X})$ with $x, y \in \Omega_{k,E}$ and involutive matching
$\sigma$, ${\bf Z}^{(j+1)}$ either equals ${\bf Z}^{(j)}$ or swaps ${\bf Z}^{(j)}$ at
$({\bf e}_{j+1}, \sigma({\bf e}_{j+1}))$. -/
theorem coupledZ_succ_eq_self_or_swapSites {E : Type*} [Fintype E] {k : ℕ}
    (A : Set (E → Bool)) (T : DecisionTree E) {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) {j : ℕ}
    (hj : j + 1 ≤ stoppingTime A T ω.1) :
    let ej := querySeq T ω.1
      ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans (stoppingTime_le_card A T ω.1))⟩
    coupledZ A T ω (j + 1) = coupledZ A T ω j ∨
      coupledZ A T ω (j + 1) = swapSites (coupledZ A T ω j) ej (ω.2.2 ej) := by
  classical
  dsimp only
  set ej := querySeq T ω.1
    ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans (stoppingTime_le_card A T ω.1))⟩
  let R : Set E := (queriedFinset T ω.1 j : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 j : Set E)
  have hm_le : j ≤ stoppingTime A T ω.1 := Nat.le_of_succ_le hj
  have hR_inv : ∀ g, g ∈ R ↔ ω.2.2 g ∈ R := fun g ↦ by
    simp only [R, Set.mem_union, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro (hg | ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨g, hg, rfl⟩
      · rw [hσ.1 u]; exact Or.inl hu
    · rintro (hsg | ⟨u, hu, hsu⟩)
      · exact Or.inr ⟨ω.2.2 g, hsg, hσ.1 g⟩
      · have hug : u = g := by
          have := congrArg ω.2.2 hsu
          rwa [hσ.1 u, hσ.1 g] at this
        exact Or.inl (hug ▸ hu)
  by_cases heR : ej ∈ R
  · left; ext g
    rw [coupledZ_succ_of_le A T ω hj]; dsimp only
    by_cases hge : g = ej ∨ g = ω.2.2 ej
    · have hgR : g ∈ R := by
        rcases hge with rfl | rfl
        · exact heR
        · exact (hR_inv ej).mp heR
      rw [ite_eq_left hge, coupledZ_apply_of_le_stoppingTime A T ω hm_le g, ite_eq_left hgR]
    · rw [ite_eq_right hge]
  · right; ext g
    rw [coupledZ_succ_of_le A T ω hj]; dsimp only
    rcases hσ.val_apply hx hy ej with ⟨hxse, hyse⟩
    by_cases hge : g = ej
    · subst hge
      rw [ite_eq_left (Or.inl rfl), swapSites_left,
        coupledZ_apply_of_le_stoppingTime A T ω hm_le (ω.2.2 ej),
        ite_eq_right (fun h ↦ heR ((hR_inv ej).mpr h)), hxse]
    · by_cases hgse : g = ω.2.2 ej
      · subst hgse
        rw [ite_eq_left (Or.inr rfl), swapSites_right,
          coupledZ_apply_of_le_stoppingTime A T ω hm_le ej,
          ite_eq_right heR, hyse]
      · have hnot : ¬(g = ej ∨ g = ω.2.2 ej) := by tauto
        rw [ite_eq_right hnot, swapSites_of_ne _ hge hgse]

/-- Every ${\bf Z}^{(j)}$ remains in the fixed-weight slice $\Omega_{k,E}$. -/
theorem coupledZ_mem_sliceSet {E : Type*} [Fintype E] {k : ℕ}
    (A : Set (E → Bool)) (T : DecisionTree E) {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) (j : ℕ) :
    coupledZ A T ω j ∈ sliceSet E k := by
  induction j with
  | zero => exact hx
  | succ m ih =>
      by_cases hm : m + 1 ≤ stoppingTime A T ω.1
      · rcases coupledZ_succ_eq_self_or_swapSites A T hx hy hσ hm with heq | hswap
        · rwa [heq]
        · rw [hswap]; exact swapSites_matching_mem_sliceSet ih _ _
      · rw [coupledZ_succ_of_gt A T ω (not_le.mp hm)]; exact ih

end CoupledProcess

end Papers.arxiv_2210_16100
