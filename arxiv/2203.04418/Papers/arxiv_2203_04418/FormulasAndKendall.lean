module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "A Class of
   Dissimilarity Semimetrics for Preference Relations", arXiv:2203.04418,
   https://arxiv.org/abs/2203.04418, DOI: https://doi.org/10.1287/moor.2022.0351. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2203_04418.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternative Formulas and Weighted Kendall Metrics

This module formalizes Sections 3.4, 3.5, and 3.6 of Nishimura and Ok (`arXiv:2203.04418`,
under standard Lean axioms):

1. **Polynomial-time local formula (`main.tex:1849-1968`, eq. (\ref{new}))**:
   counting menus of size $\ge 2$, decomposing $D^\mu(R_1, R_2)$ as $\sum_x \theta_x \mu(\{x\})$,
   deriving $\theta_x = 2^{\alpha_x}(2^{|B_x|} + 2^{|C_x|} - 2)$, and establishing eq. (\ref{new}).
2. **Distance between linear orders (`main.tex:1969-2011`)**:
   explicit formula $D(R_1, R_2) = 2(2^n - 1) - \sum_x 2^{|x^{\downarrow,\succ_1} \cap
   x^{\downarrow,\succ_2}| + 1}$.
3. **Weighted KSB / Kendall metrics and Proposition 3.5 (`main.tex:1757-1848`)**:
   adjacent-transposition representation `weightedKendallDist`, bridge to
   `Equiv.Perm.kendallDist`, equality $D|_{\mathbb{L}(X)} = d_{\omega_{\mathrm{top}}}$,
   non-uniformity counterexample, uniqueness counterexample $\mu = 2 \cdot \#$ on `Fin 3`, and
   sharp uniform-measure characterization.

## Main declarations

- `card_menus_ge_two`, `maximalsFinset_eq_of_card_le_one`
- `notStrictlyAboveBothFinset`, `strictlyAboveLeftOnlyFinset`, `strictlyAboveRightOnlyFinset`
- `alphaCount`, `thetaCount`, `topDiffSemimetric_eq_sum_theta`, `thetaCount_eq`
- `topDiffSemimetric_eq_local_sum`, `topDiffDist_linearOrder_eq`
- `adjTransp`, `adjTranspWord`, `linearOrderRankEquiv`, `rankPerm`, `weightedKendallDist`
- `weightedKendallDist_isLeast`, `weightedKendallDist_isMetric`,
  `weightedKendallDist_const_two_eq_kendallDist`, `topDiffDist_eq_weightedKendallDist`
- `prop_3_5_uniqueness_counterexample`, `prop_3_5_nonuniform_counterexample`,
  `prop_3_5_iff_uniform`, `prop_3_5_metric_iff_pos_uniform`

## Source correspondence

- Section 3.4 (`main.tex:1757-1848`): `weightedKendallDist`, `topDiffDist_eq_weightedKendallDist`,
  Proposition 3.5 (`prop_3_5_iff_uniform`, `prop_3_5_metric_iff_pos_uniform`)
- Section 3.5–3.6 (`main.tex:1849-2011`): eq. (`\ref{new}`) (`topDiffSemimetric_eq_local_sum`),
  `topDiffDist_linearOrder_eq`

## Formalization Notes

- **Section 3.4 (`main.tex:1773, 1799`)**: source prints $\sigma(k+1) = \sigma(k)$ instead of
  $\sigma(k+1) = k$ for adjacent transpositions; formalized with `Equiv.swap`.
- **Proposition 3.5 (`main.tex:1827-1832`)**: literal uniqueness of $D$ fails for any uniform
  multiple $\mu = c \cdot \#$ ($c > 0$, $c \ne 1$; e.g. $c = 2$ on `Fin 3`); sharp repair:
  $D^\mu|_{\mathbb{L}(X)}$ is a weighted Kendall metric iff $\mu$ is a constant multiple of
  counting measure.
-/

namespace Papers.arxiv_2203_04418

open MeasureTheory TauCeti

public section

/-! ### Section 3.5: Polynomial-Time Formula for `D^μ` -/

/-- The number of subsets `S ⊆ X` with `|S| ≥ 2` is `2 ^ |X| - |X| - 1`. -/
theorem card_menus_ge_two {X : Type*} [Fintype X] :
    (Finset.univ.filter fun S : Finset X => 2 ≤ S.card).card =
      2 ^ Fintype.card X - Fintype.card X - 1 := by
  classical
  let s0 := Finset.univ.filter fun S : Finset X => S.card = 0
  let s1 := Finset.univ.filter fun S : Finset X => S.card = 1
  let s2 := Finset.univ.filter fun S : Finset X => 2 ≤ S.card
  have h0 : s0.card = 1 := by
    rw [show s0 = {(∅ : Finset X)} from by ext S; simp [s0], Finset.card_singleton]
  have h1 : s1.card = Fintype.card X := by
    rw [show s1 = Finset.univ.image (fun x : X => ({x} : Finset X)) from by
      ext S; simp [s1, Finset.card_eq_one, eq_comm],
      Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ]
  have hsum : s2.card + (s0.card + s1.card) = 2 ^ Fintype.card X := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ a b => by omega),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ a b => by omega,
          Finset.disjoint_filter.mpr fun _ _ a b => by omega⟩),
      show s2 ∪ (s0 ∪ s1) = Finset.univ from by
        ext S; simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega,
      Finset.card_univ, Fintype.card_finset]
  change s2.card = _; omega

/-- On any menu `S` of size `≤ 1`, every element of `S` is `R`-maximal. -/
theorem maximalsFinset_eq_self_of_card_le_one {X : Type*} {S : Finset X} (hS : S.card ≤ 1)
    (R : AcyclicOrder X) : maximalsFinset S R.rel = S := by
  ext x; simp only [mem_maximalsFinset, and_iff_left_iff_imp]
  intro hx y hy hyx
  rw [Finset.card_le_one.mp hS x hx y hy, ← AcyclicOrder.asym_eq_asymPart R] at hyx
  exact R.asym_irrefl y hyx

/-- On any menu `S` of size `≤ 1`, the maximal sets for any two acyclic orders agree. -/
theorem maximalsFinset_eq_of_card_le_one {X : Type*} (S : Finset X) (hS : S.card ≤ 1)
    (R₁ R₂ : AcyclicOrder X) : maximalsFinset S R₁.rel = maximalsFinset S R₂.rel := by
  rw [maximalsFinset_eq_self_of_card_le_one hS R₁, maximalsFinset_eq_self_of_card_le_one hS R₂]

/-- Finite principal filter `{a ∈ X | R x a}`. -/
noncomputable def principalFilterFinset {X : Type*} [Fintype X]
    (x : X) (R : X → X → Prop) : Finset X :=
  @Finset.filter X (fun a => R x a) (Classical.decPred _) Finset.univ

@[simp] theorem mem_principalFilterFinset {X : Type*} [Fintype X] {x a : X} {R : X → X → Prop} :
    a ∈ principalFilterFinset x R ↔ R x a := by
  classical
  simp [principalFilterFinset]

/-- Finite principal ideal `{a ∈ X | R a x}`. -/
noncomputable def principalIdealFinset {X : Type*} [Fintype X]
    (x : X) (R : X → X → Prop) : Finset X :=
  @Finset.filter X (fun a => R a x) (Classical.decPred _) Finset.univ

@[simp] theorem mem_principalIdealFinset {X : Type*} [Fintype X] {x a : X} {R : X → X → Prop} :
    a ∈ principalIdealFinset x R ↔ R a x := by
  classical
  simp [principalIdealFinset]

/-- `A_x(R₁, R₂) = {a ∈ X \ {x} : ¬ (a ≻₁ x) ∧ ¬ (a ≻₂ x)}`. -/
noncomputable def notStrictlyAboveBothFinset {X : Type*} [Fintype X]
    (x : X) (R₁ R₂ : AcyclicOrder X) : Finset X :=
  @Finset.filter X (fun a => a ≠ x ∧ ¬ R₁.asym a x ∧ ¬ R₂.asym a x)
    (Classical.decPred _) Finset.univ

@[simp] theorem mem_notStrictlyAboveBothFinset {X : Type*} [Fintype X]
    {x a : X} {R₁ R₂ : AcyclicOrder X} :
    a ∈ notStrictlyAboveBothFinset x R₁ R₂ ↔ a ≠ x ∧ ¬ R₁.asym a x ∧ ¬ R₂.asym a x := by
  classical
  simp [notStrictlyAboveBothFinset]

/-- `B_x(R₁, R₂) = {a ∈ X \ {x} : a ≻₁ x ∧ ¬ (a ≻₂ x)}`. -/
noncomputable def strictlyAboveLeftOnlyFinset {X : Type*} [Fintype X]
    (x : X) (R₁ R₂ : AcyclicOrder X) : Finset X :=
  @Finset.filter X (fun a => a ≠ x ∧ R₁.asym a x ∧ ¬ R₂.asym a x)
    (Classical.decPred _) Finset.univ

@[simp] theorem mem_strictlyAboveLeftOnlyFinset {X : Type*} [Fintype X]
    {x a : X} {R₁ R₂ : AcyclicOrder X} :
    a ∈ strictlyAboveLeftOnlyFinset x R₁ R₂ ↔ a ≠ x ∧ R₁.asym a x ∧ ¬ R₂.asym a x := by
  classical
  simp [strictlyAboveLeftOnlyFinset]

/-- `C_x(R₁, R₂) = {a ∈ X \ {x} : a ≻₂ x ∧ ¬ (a ≻₁ x)}`. -/
noncomputable def strictlyAboveRightOnlyFinset {X : Type*} [Fintype X]
    (x : X) (R₁ R₂ : AcyclicOrder X) : Finset X :=
  @Finset.filter X (fun a => a ≠ x ∧ R₂.asym a x ∧ ¬ R₁.asym a x)
    (Classical.decPred _) Finset.univ

@[simp] theorem mem_strictlyAboveRightOnlyFinset {X : Type*} [Fintype X]
    {x a : X} {R₁ R₂ : AcyclicOrder X} :
    a ∈ strictlyAboveRightOnlyFinset x R₁ R₂ ↔ a ≠ x ∧ R₂.asym a x ∧ ¬ R₁.asym a x := by
  classical
  simp [strictlyAboveRightOnlyFinset]

/-- `α_x(R₁, R₂) := |A_x(R₁, R₂)|`. -/
noncomputable def alphaCount {X : Type*} [Fintype X]
    (x : X) (R₁ R₂ : AcyclicOrder X) : ℕ :=
  (notStrictlyAboveBothFinset x R₁ R₂).card

theorem alphaCount_def {X : Type*} [Fintype X] (x : X) (R₁ R₂ : AcyclicOrder X) :
    alphaCount x R₁ R₂ = (notStrictlyAboveBothFinset x R₁ R₂).card := by rfl

/-- `θ_x(R₁, R₂) := |{S ⊆ X : x ∈ M(S, R₁) ∆ M(S, R₂)}|`. -/
noncomputable def thetaCount {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (R₁ R₂ : AcyclicOrder X) : ℕ :=
  (@Finset.filter (Finset X)
    (fun S => x ∈ symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel))
    (Classical.decPred _) Finset.univ).card

theorem thetaCount_def {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (R₁ R₂ : AcyclicOrder X) :
    thetaCount x R₁ R₂ = (@Finset.filter (Finset X)
      (fun S => x ∈ symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel))
      (Classical.decPred _) Finset.univ).card := by rfl

/-- Element-sum decomposition `D^μ(R₁, R₂) = ∑ x, θ_x(R₁, R₂) * μ({x})`. -/
theorem topDiffSemimetric_eq_sum_theta {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (R₁ R₂ : AcyclicOrder X) :
    topDiffSemimetric μ R₁ R₂ = ∑ x : X, (thetaCount x R₁ R₂ : ℝ) * μ.real {x} := by
  classical
  rw [topDiffSemimetric_def]
  have hS : ∀ S : Finset X,
      μ.real ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) : Finset X) : Set X) =
        ∑ x : X, if x ∈ symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)
          then μ.real {x} else 0 := fun S => by
    rw [← sum_measureReal_singleton
      (symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel))]
    simp [Finset.sum_ite_mem]
  simp_rw [hS]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcard : (Finset.univ.filter fun S : Finset X =>
      x ∈ symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card =
      thetaCount x R₁ R₂ := by rw [thetaCount_def]; congr 1; ext S; simp
  rw [← hcard]; simp [Finset.sum_ite]

private noncomputable def maxDiffLeftFinset {X : Type*} [Fintype X]
    (x : X) (R₁ R₂ : AcyclicOrder X) : Finset (Finset X) :=
  @Finset.filter (Finset X)
    (fun S => x ∈ maximalsFinset S R₁.rel ∧ x ∉ maximalsFinset S R₂.rel)
    (Classical.decPred _) Finset.univ

private theorem mem_maxDiffLeftFinset {X : Type*} [Fintype X]
    {x : X} {R₁ R₂ : AcyclicOrder X} {S : Finset X} :
    S ∈ maxDiffLeftFinset x R₁ R₂ ↔
      x ∈ maximalsFinset S R₁.rel ∧ x ∉ maximalsFinset S R₂.rel := by
  classical
  simp [maxDiffLeftFinset]

private theorem card_maxDiffLeftFinset {X : Type*} [Fintype X]
    (x : X) (R₁ R₂ : AcyclicOrder X) :
    (maxDiffLeftFinset x R₁ R₂).card =
      2 ^ alphaCount x R₁ R₂ * (2 ^ (strictlyAboveRightOnlyFinset x R₁ R₂).card - 1) := by
  classical
  let A := notStrictlyAboveBothFinset x R₁ R₂; let C := strictlyAboveRightOnlyFinset x R₁ R₂
  have hcard : (maxDiffLeftFinset x R₁ R₂).card = (A.powerset ×ˢ (C.powerset.erase ∅)).card := by
    refine Finset.card_bij (fun S _ => (S ∩ A, S ∩ C)) (fun S hS => ?_)
      (fun S₁ h₁ S₂ h₂ heq => ?_) (fun p hp => ?_)
    · rcases mem_maxDiffLeftFinset.mp hS with ⟨hx1, hx2⟩; rw [mem_maximalsFinset] at hx1 hx2
      have hne : S ∩ C ≠ ∅ := fun hem => hx2 ⟨hx1.1, fun a ha ha2 => by
        rw [← AcyclicOrder.asym_eq_asymPart R₂] at ha2
        have ha1 : ¬ R₁.asym a x := by rw [AcyclicOrder.asym_eq_asymPart R₁]; exact hx1.2 a ha
        exact Finset.notMem_empty a (hem ▸ Finset.mem_inter.mpr
          ⟨ha, mem_strictlyAboveRightOnlyFinset.mpr ⟨R₂.asym_ne ha2, ha2, ha1⟩⟩)⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩
    · have hrec : ∀ S ∈ maxDiffLeftFinset x R₁ R₂, insert x ((S ∩ A) ∪ (S ∩ C)) = S := by
        intro S hS; have hx1 := (mem_maxDiffLeftFinset.mp hS).1; rw [mem_maximalsFinset] at hx1
        ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, A, C,
          mem_strictlyAboveRightOnlyFinset, mem_notStrictlyAboveBothFinset]
        refine ⟨fun h => h.elim (fun h1 => h1 ▸ hx1.1) (fun h1 => h1.elim And.left And.left),
          fun haS => ?_⟩
        have ha1 : ¬ R₁.asym a x := by rw [AcyclicOrder.asym_eq_asymPart R₁]; exact hx1.2 a haS
        by_cases hax : a = x <;> by_cases ha2 : R₂.asym a x <;> tauto
      have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq
      dsimp only at h1' h2'; rw [← hrec S₁ h₁, ← hrec S₂ h₂, h1', h2']
    · rcases p with ⟨K, L⟩
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_erase, Finset.mem_powerset] at hp
      rcases hp with ⟨hKA, hLne, hLC⟩
      refine ⟨insert x (K ∪ L), mem_maxDiffLeftFinset.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_maximalsFinset]; refine ⟨Finset.mem_insert_self _ _, fun a ha => ?_⟩
        rw [← AcyclicOrder.asym_eq_asymPart R₁]
        rcases Finset.mem_insert.mp ha with rfl | haKL
        · exact R₁.asym_irrefl _
        · exact (Finset.mem_union.mp haKL).elim
            (fun haK => (mem_notStrictlyAboveBothFinset.mp (hKA haK)).2.1)
            (fun haL => (mem_strictlyAboveRightOnlyFinset.mp (hLC haL)).2.2)
      · rw [mem_maximalsFinset]; intro hmem
        obtain ⟨a, haL⟩ := Finset.nonempty_iff_ne_empty.mpr hLne
        have ha2 := (mem_strictlyAboveRightOnlyFinset.mp (hLC haL)).2.1
        rw [AcyclicOrder.asym_eq_asymPart R₂] at ha2
        exact hmem.2 a (Finset.mem_insert_of_mem (Finset.mem_union_right _ haL)) ha2
      · ext1 <;> ext a <;> simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        · refine ⟨fun ⟨h, haA⟩ => ?_, fun haK => ⟨Or.inr (Or.inl haK), hKA haK⟩⟩
          have haA' := mem_notStrictlyAboveBothFinset.mp haA
          rcases h with rfl | (haK | haL)
          · exact absurd rfl haA'.1
          · exact haK
          · exact absurd (mem_strictlyAboveRightOnlyFinset.mp (hLC haL)).2.1 haA'.2.2
        · refine ⟨fun ⟨h, haC⟩ => ?_, fun haL => ⟨Or.inr (Or.inr haL), hLC haL⟩⟩
          have haC' := mem_strictlyAboveRightOnlyFinset.mp haC
          rcases h with rfl | (haK | haL)
          · exact absurd rfl haC'.1
          · exact absurd haC'.2.1 (mem_notStrictlyAboveBothFinset.mp (hKA haK)).2.2
          · exact haL
  rw [hcard, Finset.card_product, Finset.card_erase_of_mem (Finset.empty_mem_powerset C),
    Finset.card_powerset, Finset.card_powerset, alphaCount_def]

/-- Exact formula `θ_x(R₁, R₂) = 2 ^ α_x * (2 ^ |B_x| + 2 ^ |C_x| - 2)`. -/
theorem thetaCount_eq {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (R₁ R₂ : AcyclicOrder X) :
    thetaCount x R₁ R₂ =
      2 ^ alphaCount x R₁ R₂ *
        (2 ^ (strictlyAboveLeftOnlyFinset x R₁ R₂).card +
          2 ^ (strictlyAboveRightOnlyFinset x R₁ R₂).card - 2) := by
  classical
  have hdisj : Disjoint (maxDiffLeftFinset x R₁ R₂) (maxDiffLeftFinset x R₂ R₁) :=
    Finset.disjoint_left.mpr fun S h1 h2 =>
      (mem_maxDiffLeftFinset.mp h1).2 (mem_maxDiffLeftFinset.mp h2).1
  have hcard : thetaCount x R₁ R₂ =
      (maxDiffLeftFinset x R₁ R₂).card + (maxDiffLeftFinset x R₂ R₁).card := by
    rw [thetaCount_def, ← Finset.card_union_of_disjoint hdisj]; congr 1; ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_maxDiffLeftFinset, Finset.mem_symmDiff]
  have halpha : alphaCount x R₂ R₁ = alphaCount x R₁ R₂ := by
    simp only [alphaCount_def]; congr 1; ext a; simp [mem_notStrictlyAboveBothFinset]; tauto
  have hBC : strictlyAboveRightOnlyFinset x R₂ R₁ = strictlyAboveLeftOnlyFinset x R₁ R₂ := by
    ext a; simp only [mem_strictlyAboveRightOnlyFinset, mem_strictlyAboveLeftOnlyFinset]
  rw [hcard, card_maxDiffLeftFinset x R₁ R₂, card_maxDiffLeftFinset x R₂ R₁, halpha, hBC]
  have hB1 : 1 ≤ 2 ^ (strictlyAboveLeftOnlyFinset x R₁ R₂).card := Nat.one_le_two_pow
  have hC1 : 1 ≤ 2 ^ (strictlyAboveRightOnlyFinset x R₁ R₂).card := Nat.one_le_two_pow
  rw [← Nat.mul_add]; congr 1; omega

/-- For any acyclic order `R`, `|x^{↑, R^>}| ≤ |X| - 1`. -/
theorem card_principalIdealFinset_le_sub_one {X : Type*} [Fintype X]
    (x : X) (R : AcyclicOrder X) :
    (principalIdealFinset x R.asym).card ≤ Fintype.card X - 1 := by
  classical
  have hle := Finset.card_le_card (s := principalIdealFinset x R.asym) (t := Finset.univ.erase x)
    fun a ha => Finset.mem_erase.mpr ⟨R.asym_ne (mem_principalIdealFinset.mp ha), Finset.mem_univ a⟩
  rwa [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hle

/-- Sum identity `α_x(R₁, R₂) + |B_x(R₁, R₂)| = |X| - |x^{↑, R₂^>}| - 1`. -/
theorem alpha_add_card_B {X : Type*} [Fintype X] (x : X) (R₁ R₂ : AcyclicOrder X) :
    alphaCount x R₁ R₂ + (strictlyAboveLeftOnlyFinset x R₁ R₂).card =
      Fintype.card X - (principalIdealFinset x R₂.asym).card - 1 := by
  classical
  have hdAB : Disjoint (notStrictlyAboveBothFinset x R₁ R₂)
      (strictlyAboveLeftOnlyFinset x R₁ R₂) := Finset.disjoint_left.mpr fun a h1 h2 =>
    (mem_notStrictlyAboveBothFinset.mp h1).2.1 (mem_strictlyAboveLeftOnlyFinset.mp h2).2.1
  have hdABI : Disjoint (notStrictlyAboveBothFinset x R₁ R₂ ∪ strictlyAboveLeftOnlyFinset x R₁ R₂)
      (principalIdealFinset x R₂.asym) := Finset.disjoint_left.mpr fun a ha haI => by
    rw [mem_principalIdealFinset] at haI
    exact (Finset.mem_union.mp ha).elim (fun h => (mem_notStrictlyAboveBothFinset.mp h).2.2 haI)
      (fun h => (mem_strictlyAboveLeftOnlyFinset.mp h).2.2 haI)
  have hnotx : x ∉ (notStrictlyAboveBothFinset x R₁ R₂ ∪ strictlyAboveLeftOnlyFinset x R₁ R₂) ∪
      principalIdealFinset x R₂.asym := by simp
  have hunion :
      insert x ((notStrictlyAboveBothFinset x R₁ R₂ ∪ strictlyAboveLeftOnlyFinset x R₁ R₂) ∪
        principalIdealFinset x R₂.asym) = Finset.univ := by
    ext a; simp only [Finset.mem_insert, Finset.mem_union, mem_notStrictlyAboveBothFinset,
      mem_strictlyAboveLeftOnlyFinset, mem_principalIdealFinset, Finset.mem_univ, iff_true]
    by_cases hax : a = x <;> by_cases ha1 : R₁.asym a x <;> by_cases ha2 : R₂.asym a x <;> tauto
  have hcard : alphaCount x R₁ R₂ + (strictlyAboveLeftOnlyFinset x R₁ R₂).card +
      (principalIdealFinset x R₂.asym).card + 1 = Fintype.card X := by
    rw [alphaCount_def, ← Finset.card_union_of_disjoint hdAB,
      ← Finset.card_union_of_disjoint hdABI, ← Finset.card_insert_of_notMem hnotx,
      hunion, Finset.card_univ]
  omega

/-- Sum identity `α_x(R₁, R₂) + |C_x(R₁, R₂)| = |X| - |x^{↑, R₁^>}| - 1`. -/
theorem alpha_add_card_C {X : Type*} [Fintype X] (x : X) (R₁ R₂ : AcyclicOrder X) :
    alphaCount x R₁ R₂ + (strictlyAboveRightOnlyFinset x R₁ R₂).card =
      Fintype.card X - (principalIdealFinset x R₁.asym).card - 1 := by
  have h := alpha_add_card_B x R₂ R₁
  have halpha : alphaCount x R₂ R₁ = alphaCount x R₁ R₂ := by
    simp only [alphaCount_def]; congr 1; ext a; simp [mem_notStrictlyAboveBothFinset]; tauto
  have hBC : strictlyAboveLeftOnlyFinset x R₂ R₁ = strictlyAboveRightOnlyFinset x R₁ R₂ := by
    ext a; simp only [mem_strictlyAboveLeftOnlyFinset, mem_strictlyAboveRightOnlyFinset]
  rwa [halpha, hBC] at h

/-- Polynomial-time local summation formula for `D^μ(R₁, R₂)` over `X`. -/
theorem topDiffSemimetric_eq_local_sum {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (R₁ R₂ : AcyclicOrder X) :
    topDiffSemimetric μ R₁ R₂ =
      ∑ x : X,
        ((2 : ℝ) ^ (Fintype.card X - (principalIdealFinset x R₂.asym).card - 1) +
          (2 : ℝ) ^ (Fintype.card X - (principalIdealFinset x R₁.asym).card - 1) -
          (2 : ℝ) ^ (alphaCount x R₁ R₂ + 1)) * μ.real {x} := by
  rw [topDiffSemimetric_eq_sum_theta]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hB1 : 1 ≤ 2 ^ (strictlyAboveLeftOnlyFinset x R₁ R₂).card := Nat.one_le_two_pow
  have hC1 : 1 ≤ 2 ^ (strictlyAboveRightOnlyFinset x R₁ R₂).card := Nat.one_le_two_pow
  have hθ : (thetaCount x R₁ R₂ : ℝ) =
      (2 : ℝ) ^ (Fintype.card X - (principalIdealFinset x R₂.asym).card - 1) +
        (2 : ℝ) ^ (Fintype.card X - (principalIdealFinset x R₁.asym).card - 1) -
        (2 : ℝ) ^ (alphaCount x R₁ R₂ + 1) := by
    rw [thetaCount_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega),
      Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← alpha_add_card_B x R₁ R₂,
      ← alpha_add_card_C x R₁ R₂, pow_add, pow_add, pow_add]; ring
  rw [hθ]

/-! ### Section 3.6: Distance Between Linear Orders -/

private theorem isLinearOrder_unpack {X : Type*} {R : AcyclicOrder X} (hR : R.IsLinearOrder) :
    IsTransRel R.rel ∧ IsAntisymmRel R.rel ∧ IsTotalRel R.rel := by
  rw [AcyclicOrder.isLinearOrder_def, AcyclicOrder.isPartialOrder_def,
    AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def, AcyclicOrder.isTotal_def] at hR
  exact ⟨hR.1.1, hR.1.2, hR.2⟩

private theorem isAntisymm_of_isLinearOrder {X : Type*} {R : AcyclicOrder X}
    (hR : R.IsLinearOrder) : R.IsAntisymm :=
  (AcyclicOrder.isPartialOrder_def.mp (AcyclicOrder.isLinearOrder_def.mp hR).1).2

/-- Canonical rank bijection `v(R) : Fin |X| ≃ X` for `R ∈ 𝕃(X)` (`0` at the top). -/
noncomputable def linearOrderRankEquiv {X : Type*} [Fintype X]
    (R : AcyclicOrder X) (hR : R.IsLinearOrder) : Fin (Fintype.card X) ≃ X :=
  let h := isLinearOrder_unpack hR
  let _ : LinearOrder X :=
    { le := R.rel, le_refl := isReflRel_def.mp R.refl,
      le_trans := fun _ _ _ h1 h2 => isTransRel_def.mp h.1 h1 h2,
      le_antisymm := isAntisymmRel_def.mp h.2.1, le_total := isTotalRel_def.mp h.2.2,
      toDecidableLE := Classical.decRel R.rel }
  let emb : Fin (Fintype.card X) ↪o X := (Finset.univ : Finset X).orderEmbOfFin Finset.card_univ
  Equiv.ofBijective emb ((Fintype.bijective_iff_injective_and_card emb).mpr
    ⟨emb.injective, by rw [Fintype.card_fin]⟩)

/-- `v(R)(i) ≻ v(R)(j)` iff `i < j`. -/
theorem linearOrderRankEquiv_asym_iff {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) {i j : Fin (Fintype.card X)} :
    R.asym (linearOrderRankEquiv R hR i) (linearOrderRankEquiv R hR j) ↔ i < j := by
  rw [AcyclicOrder.asym_iff]
  let h := isLinearOrder_unpack hR
  let _ : LinearOrder X :=
    { le := R.rel, le_refl := isReflRel_def.mp R.refl,
      le_trans := fun _ _ _ h1 h2 => isTransRel_def.mp h.1 h1 h2,
      le_antisymm := isAntisymmRel_def.mp h.2.1, le_total := isTotalRel_def.mp h.2.2,
      toDecidableLE := Classical.decRel R.rel }
  let emb : Fin (Fintype.card X) ↪o X := (Finset.univ : Finset X).orderEmbOfFin Finset.card_univ
  change (emb i ≤ emb j ∧ ¬ emb j ≤ emb i) ↔ i < j; rw [← lt_iff_le_not_ge, emb.lt_iff_lt]

/-- Any bijection `e : Fin |X| ≃ X` respecting `R.asym` agrees with `linearOrderRankEquiv`. -/
theorem linearOrderRankEquiv_unique {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) {e : Fin (Fintype.card X) ≃ X}
    (he : ∀ i j : Fin (Fintype.card X), R.asym (e i) (e j) ↔ i < j) :
    e = linearOrderRankEquiv R hR := by
  let v := linearOrderRankEquiv R hR; let σ := e.trans v.symm
  have hσ_lt : ∀ i j, σ i < σ j ↔ i < j := fun i j => by
    rw [← linearOrderRankEquiv_asym_iff hR]
    change R.asym (v (v.symm (e i))) (v (v.symm (e j))) ↔ _
    rw [v.apply_symm_apply, v.apply_symm_apply]; exact he i j
  have hσ_id : σ = 1 := by
    ext i
    have hcard : (Finset.univ.filter fun j : Fin (Fintype.card X) => j.1 < i.1).card =
        (Finset.univ.filter fun k : Fin (Fintype.card X) => k.1 < (σ i).1).card :=
      Finset.card_bij (fun j _ => σ j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mp ((hσ_lt j i).mpr (Fin.lt_def.mpr (Finset.mem_filter.mp hj).2))⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun k hk => by
          refine ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp ?_⟩,
            σ.apply_symm_apply k⟩
          refine (hσ_lt (σ.symm k) i).mp ?_
          rw [σ.apply_symm_apply]; exact Fin.lt_def.mpr (Finset.mem_filter.mp hk).2)
    rw [Fin.card_filter_val_lt, Fin.card_filter_val_lt,
      Nat.min_eq_right i.isLt.le, Nat.min_eq_right (σ i).isLt.le] at hcard
    exact hcard.symm
  ext i; exact (Equiv.symm_apply_eq v).mp (Equiv.Perm.congr_fun hσ_id i)

private theorem card_principalIdealFinset_linearOrderRankEquiv {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) (i : Fin (Fintype.card X)) :
    (principalIdealFinset (linearOrderRankEquiv R hR i) R.asym).card = i.1 := by
  classical
  let v := linearOrderRankEquiv R hR
  have heq : principalIdealFinset (v i) R.asym =
      (Finset.univ.filter fun j : Fin (Fintype.card X) => j.1 < i.1).image v := by
    ext a; simp only [mem_principalIdealFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ha => ?_, fun ⟨j, hj, hja⟩ =>
      hja ▸ (linearOrderRankEquiv_asym_iff hR).mpr (Fin.lt_def.mpr hj)⟩
    refine ⟨v.symm a, ?_, v.apply_symm_apply a⟩
    rw [← Fin.lt_def, ← linearOrderRankEquiv_asym_iff hR, v.apply_symm_apply]; exact ha
  rw [heq, Finset.card_image_of_injective _ v.injective, Fin.card_filter_val_lt,
    Nat.min_eq_right i.isLt.le]

/-- For a linear order `R`, `|x^{↓, R^>}| + |x^{↑, R^>}| + 1 = |X|`. -/
theorem card_principalFilter_add_principalIdeal_of_isLinearOrder {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) (x : X) :
    (principalFilterFinset x R.asym).card + (principalIdealFinset x R.asym).card + 1 =
      Fintype.card X := by
  classical
  have h := isLinearOrder_unpack hR; have hanti := isAntisymm_of_isLinearOrder hR
  have hdisj : Disjoint (principalFilterFinset x R.asym) (principalIdealFinset x R.asym) :=
    Finset.disjoint_filter.mpr fun a _ h1 h2 => R.asym_asymm h1 h2
  have hnotx : x ∉ principalFilterFinset x R.asym ∪ principalIdealFinset x R.asym := by simp
  have hunion :
      insert x (principalFilterFinset x R.asym ∪ principalIdealFinset x R.asym) = Finset.univ := by
    ext a; simp only [Finset.mem_insert, Finset.mem_union, mem_principalFilterFinset,
      mem_principalIdealFinset, Finset.mem_univ, iff_true]
    by_cases hax : a = x
    · exact Or.inl hax
    · rcases isTotalRel_def.mp h.2.2 x a with hxa | hax'
      · exact Or.inr (Or.inl ((R.asym_eq_of_antisymm_iff hanti).mpr ⟨hxa, Ne.symm hax⟩))
      · exact Or.inr (Or.inr ((R.asym_eq_of_antisymm_iff hanti).mpr ⟨hax', hax⟩))
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_insert_of_notMem hnotx,
    hunion, Finset.card_univ]

private theorem sum_two_pow_fin (n : ℕ) :
    (∑ i : Fin n, (2 : ℝ) ^ i.1) = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, pow_succ]; ring

/-- For a linear order `R`, `∑ x, 2 ^ (|X| - |x^{↑, R^>}| - 1) = 2 ^ |X| - 1`. -/
theorem sum_pow_sub_principalIdeal_of_isLinearOrder {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) :
    (∑ x : X, (2 : ℝ) ^ (Fintype.card X - (principalIdealFinset x R.asym).card - 1)) =
      (2 : ℝ) ^ Fintype.card X - 1 := by
  let v := linearOrderRankEquiv R hR
  rw [← Equiv.sum_comp v (fun x =>
    (2 : ℝ) ^ (Fintype.card X - (principalIdealFinset x R.asym).card - 1))]
  have hterm : ∀ i : Fin (Fintype.card X),
      (2 : ℝ) ^ (Fintype.card X - (principalIdealFinset (v i) R.asym).card - 1) =
        (2 : ℝ) ^ (Fin.revPerm i).1 := fun i => by
    rw [card_principalIdealFinset_linearOrderRankEquiv hR i, Fin.revPerm_apply, Fin.val_rev]
    congr 1
  simp_rw [hterm]
  rw [Equiv.sum_comp Fin.revPerm (fun j : Fin (Fintype.card X) => (2 : ℝ) ^ j.1)]
  exact sum_two_pow_fin (Fintype.card X)

/-- For linear orders `R₁, R₂`, `α_x(R₁, R₂) = |x^{↓, R₁^>} ∩ x^{↓, R₂^>}|`. -/
theorem alphaCount_eq_card_inter_principalFilter_of_isLinearOrder {X : Type*} [Fintype X]
    [DecidableEq X] {R₁ R₂ : AcyclicOrder X} (h₁ : R₁.IsLinearOrder) (h₂ : R₂.IsLinearOrder)
    (x : X) :
    alphaCount x R₁ R₂ =
      (principalFilterFinset x R₁.asym ∩ principalFilterFinset x R₂.asym).card := by
  rw [alphaCount_def]; congr 1; ext a
  simp only [mem_notStrictlyAboveBothFinset, Finset.mem_inter, mem_principalFilterFinset]
  have hlin : ∀ {R : AcyclicOrder X}, R.IsLinearOrder → (a ≠ x ∧ ¬ R.asym a x ↔ R.asym x a) :=
    fun {R} hR => ⟨fun ⟨hax, hnot⟩ => by
      rcases isTotalRel_def.mp (isLinearOrder_unpack hR).2.2 x a with hxa | hax'
      · exact (R.asym_eq_of_antisymm_iff (isAntisymm_of_isLinearOrder hR)).mpr ⟨hxa, Ne.symm hax⟩
      · exact False.elim (hnot
          ((R.asym_eq_of_antisymm_iff (isAntisymm_of_isLinearOrder hR)).mpr ⟨hax', hax⟩)),
      fun hxa => ⟨(R.asym_ne hxa).symm, R.asym_asymm hxa⟩⟩
  exact ⟨fun ⟨hax, ha1, ha2⟩ => ⟨(hlin h₁).mp ⟨hax, ha1⟩, (hlin h₂).mp ⟨hax, ha2⟩⟩,
    fun ⟨h1, h2⟩ => ⟨(R₁.asym_ne h1).symm, ((hlin h₁).mpr h1).2, ((hlin h₂).mpr h2).2⟩⟩

/-- Explicit summation formula for `D(R₁, R₂)` on linear orders `R₁, R₂ ∈ 𝕃(X)`. -/
theorem topDiffDist_linearOrder_eq {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {R₁ R₂ : AcyclicOrder X} (h₁ : R₁ ∈ linearOrdersSet X) (h₂ : R₂ ∈ linearOrdersSet X) :
    topDiffDist R₁ R₂ =
      2 * ((2 : ℝ) ^ Fintype.card X - 1) -
        ∑ x : X, (2 : ℝ) ^
          ((principalFilterFinset x R₁.asym ∩ principalFilterFinset x R₂.asym).card + 1) := by
  rw [mem_linearOrdersSet] at h₁ h₂
  rw [topDiffDist_def, topDiffSemimetric_eq_local_sum]
  have hcount : ∀ x : X, (Measure.count : Measure X).real {x} = 1 := fun x => by simp [Measure.real]
  simp_rw [hcount, mul_one, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sum_pow_sub_principalIdeal_of_isLinearOrder h₂,
    sum_pow_sub_principalIdeal_of_isLinearOrder h₁]
  simp_rw [alphaCount_eq_card_inter_principalFilter_of_isLinearOrder h₁ h₂]; ring

/-! ### Section 3.4: Weighted KSB / Kendall Metrics -/

/-- Adjacent transposition swapping `k` and `k + 1` in `Fin n`. -/
def adjTransp (n : ℕ) (k : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩

theorem adjTransp_def (n : ℕ) (k : Fin (n - 1)) :
    adjTransp n k = Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by rfl

theorem adjTransp_eq_simple (n : ℕ) (k : Fin (n - 1)) :
    adjTransp n k = (permCoxeterSystem n).simple k := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap, adjTransp_def]
  have hs : BraidGroup.strand k = ⟨k.1, by omega⟩ := Fin.ext (BraidGroup.val_strand k)
  have hss : BraidGroup.strandSucc k = ⟨k.1 + 1, by omega⟩ :=
    Fin.ext (BraidGroup.val_strandSucc k)
  rw [hs, hss]

private theorem val_adjTransp_apply (n : ℕ) (k : Fin (n - 1)) (i : Fin n) :
    (adjTransp n k i : ℕ) =
      if i.1 = k.1 then k.1 + 1 else if i.1 = k.1 + 1 then k.1 else i.1 := by
  have h := adjTransp_eq_simple n k
  rw [permCoxeterSystem_simple] at h
  rw [h, BraidGroup.val_transposition_apply]

@[simp] theorem adjTransp_mul_self (n : ℕ) (k : Fin (n - 1)) :
    adjTransp n k * adjTransp n k = 1 := by rw [adjTransp_def, Equiv.swap_mul_self]

@[simp] theorem adjTransp_inv (n : ℕ) (k : Fin (n - 1)) :
    (adjTransp n k)⁻¹ = adjTransp n k := by rw [adjTransp_def, Equiv.swap_inv]

/-- Product of adjacent transpositions along a word `l : List (Fin (n - 1))`. -/
def adjTranspWord {n : ℕ} (l : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (l.map (adjTransp n)).prod

theorem adjTranspWord_def {n : ℕ} (l : List (Fin (n - 1))) :
    adjTranspWord l = (l.map (adjTransp n)).prod := by rfl

theorem adjTranspWord_eq_wordProd {n : ℕ} (l : List (Fin (n - 1))) :
    adjTranspWord l = (permCoxeterSystem n).wordProd l := by
  rw [adjTranspWord_def, permCoxeterSystem_wordProd]; congr 1
  exact List.map_congr_left fun k _ => by rw [adjTransp_eq_simple, permCoxeterSystem_simple]

@[simp] theorem adjTranspWord_nil (n : ℕ) : adjTranspWord ([] : List (Fin (n - 1))) = 1 := by
  simp [adjTranspWord_def]

@[simp] theorem adjTranspWord_cons {n : ℕ} (k : Fin (n - 1)) (l : List (Fin (n - 1))) :
    adjTranspWord (k :: l) = adjTransp n k * adjTranspWord l := by simp [adjTranspWord_def]

theorem adjTranspWord_append {n : ℕ} (l₁ l₂ : List (Fin (n - 1))) :
    adjTranspWord (l₁ ++ l₂) = adjTranspWord l₁ * adjTranspWord l₂ := by simp [adjTranspWord_def]

theorem adjTranspWord_reverse {n : ℕ} (l : List (Fin (n - 1))) :
    adjTranspWord l.reverse = (adjTranspWord l)⁻¹ := by
  induction l with
  | nil => simp
  | cons k l ih => rw [List.reverse_cons, adjTranspWord_append, adjTranspWord_cons,
      adjTranspWord_cons, adjTranspWord_nil, mul_one, ih, mul_inv_rev, adjTransp_inv]

/-- Rank permutation `rankPerm R ∈ S_n` encoding `R ∈ 𝕃(X)` relative to `Fintype.equivFin X`. -/
noncomputable def rankPerm {X : Type*} [Fintype X]
    (R : AcyclicOrder X) : Equiv.Perm (Fin (Fintype.card X)) :=
  @dite _ R.IsLinearOrder (Classical.dec _)
    (fun hR => (Fintype.equivFin X).symm.trans (linearOrderRankEquiv R hR).symm) (fun _ => 1)

theorem rankPerm_def {X : Type*} [Fintype X] (R : AcyclicOrder X) :
    rankPerm R = @dite _ R.IsLinearOrder (Classical.dec _)
      (fun hR => (Fintype.equivFin X).symm.trans (linearOrderRankEquiv R hR).symm)
      (fun _ => 1) := by rfl

theorem rankPerm_of_isLinearOrder {X : Type*} [Fintype X] {R : AcyclicOrder X}
    (hR : R.IsLinearOrder) :
    rankPerm R = (Fintype.equivFin X).symm.trans (linearOrderRankEquiv R hR).symm := by
  rw [rankPerm_def]; split_ifs; rfl

theorem rankPerm_injOn {X : Type*} [Fintype X] :
    Set.InjOn rankPerm (linearOrdersSet X) := by
  intro R₁ h₁ R₂ h₂ heq; rw [mem_linearOrdersSet] at h₁ h₂
  rw [rankPerm_of_isLinearOrder h₁, rankPerm_of_isLinearOrder h₂] at heq
  have hvv : linearOrderRankEquiv R₁ h₁ = linearOrderRankEquiv R₂ h₂ := by
    have hs : (linearOrderRankEquiv R₁ h₁).symm = (linearOrderRankEquiv R₂ h₂).symm := by
      ext x; simpa [Equiv.trans_apply] using congrArg Fin.val
        (Equiv.Perm.congr_fun heq (Fintype.equivFin X x))
    ext i; exact Equiv.congr_fun (congrArg Equiv.symm hs) i
  refine AcyclicOrder.eq_of_antisymm_of_asym_eq
    (isAntisymm_of_isLinearOrder h₁) (isAntisymm_of_isLinearOrder h₂) ?_
  funext x y; let v₁ := linearOrderRankEquiv R₁ h₁; let v₂ := linearOrderRankEquiv R₂ h₂
  have h2 : ∀ z, v₁ (v₁.symm z) = v₂ (v₁.symm z) := fun z => by
    change linearOrderRankEquiv R₁ h₁ _ = _; rw [hvv]
  exact propext (by
    rw [← v₁.apply_symm_apply x, ← v₁.apply_symm_apply y, linearOrderRankEquiv_asym_iff h₁,
      ← linearOrderRankEquiv_asym_iff h₂, ← h2 x, ← h2 y,
      v₁.apply_symm_apply x, v₁.apply_symm_apply y])

/-- Weighted Kendall distance `d_ω(R₁, R₂)` on linear orders `R₁, R₂ ∈ 𝕃(X)`. -/
noncomputable def weightedKendallDist {X : Type*} [Fintype X]
    (ω : Fin (Fintype.card X - 1) → ℝ) (R₁ R₂ : AcyclicOrder X) : ℝ :=
  @ite _ (R₁.IsLinearOrder ∧ R₂.IsLinearOrder) (Classical.dec _)
    (sInf { w : ℝ | ∃ l : List (Fin (Fintype.card X - 1)),
      adjTranspWord l * rankPerm R₁ = rankPerm R₂ ∧ w = ∑ i : Fin l.length, ω l[i] }) 0

theorem weightedKendallDist_def {X : Type*} [Fintype X]
    (ω : Fin (Fintype.card X - 1) → ℝ) (R₁ R₂ : AcyclicOrder X) :
    weightedKendallDist ω R₁ R₂ =
      @ite _ (R₁.IsLinearOrder ∧ R₂.IsLinearOrder) (Classical.dec _)
        (sInf { w : ℝ | ∃ l : List (Fin (Fintype.card X - 1)),
          adjTranspWord l * rankPerm R₁ = rankPerm R₂ ∧
            w = ∑ i : Fin l.length, ω l[i] }) 0 := by rfl

theorem weightedKendallDist_eq_sInf {X : Type*} [Fintype X]
    (ω : Fin (Fintype.card X - 1) → ℝ) {R₁ R₂ : AcyclicOrder X}
    (h₁ : R₁ ∈ linearOrdersSet X) (h₂ : R₂ ∈ linearOrdersSet X) :
    weightedKendallDist ω R₁ R₂ =
      sInf { w : ℝ | ∃ l : List (Fin (Fintype.card X - 1)),
        adjTranspWord l * rankPerm R₁ = rankPerm R₂ ∧ w = ∑ i : Fin l.length, ω l[i] } := by
  rw [weightedKendallDist_def]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨mem_linearOrdersSet.mp h₁, mem_linearOrdersSet.mp h₂⟩)

private theorem sum_fin_getElem_eq_map_sum {α : Type*} (l : List α) (ω : α → ℝ) :
    (∑ i : Fin l.length, ω l[i]) = (l.map ω).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsucc := Fin.sum_univ_succ (fun i : Fin (l.length + 1) => ω (a :: l)[i.1])
    change (∑ i : Fin (l.length + 1), ω (a :: l)[i.1]) = _
    rw [hsucc, List.map_cons, List.sum_cons, ← ih]; rfl

private theorem list_ofFn_getElem {α : Type*} (l : List α) {m : ℕ} (hm : m = l.length) :
    List.ofFn (fun i : Fin m => l[i.1]) = l :=
  List.ext_getElem (by simp [hm]) fun i _ _ => by simp

private theorem prune_adjTranspWord {n : ℕ} (ω : Fin (n - 1) → ℝ) (hω : ∀ k, 0 ≤ ω k) :
    ∀ k : ℕ, ∀ l : List (Fin (n - 1)), l.length = k →
      ∃ l' : List (Fin (n - 1)), l'.length < Fintype.card (Equiv.Perm (Fin n)) ∧
        adjTranspWord l' = adjTranspWord l ∧ (l'.map ω).sum ≤ (l.map ω).sum := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hlen
    by_cases hlt : l.length < Fintype.card (Equiv.Perm (Fin n))
    · exact ⟨l, hlt, rfl, le_rfl⟩
    · have hcard_lt : Fintype.card (Equiv.Perm (Fin n)) < Fintype.card (Fin (l.length + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun t : Fin (l.length + 1) => adjTranspWord (l.drop t.1)) hcard_lt
      wlog hij_lt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
      let l₁ := l.take i.1 ++ l.drop j.1
      have hl₁_len : l₁.length < l.length := by
        dsimp [l₁]; rw [List.length_append, List.length_take, List.length_drop]
        have := i.isLt; have := j.isLt; have : i.1 < j.1 := hij_lt; omega
      have hl₁_prod : adjTranspWord l₁ = adjTranspWord l := by
        dsimp [l₁]
        rw [adjTranspWord_append, heq.symm, ← adjTranspWord_append, List.take_append_drop]
      have hl₁_sum : (l₁.map ω).sum ≤ (l.map ω).sum := by
        have hdecomp : l = l.take i.1 ++ ((l.drop i.1).take (j.1 - i.1) ++ l.drop j.1) := by
          conv_lhs => rw [← List.take_append_drop i.1 l]
          congr 1; conv_lhs => rw [← List.take_append_drop (j.1 - i.1) (l.drop i.1),
            List.drop_drop, Nat.add_sub_of_le (Fin.lt_def.mp hij_lt).le]
        have hmid_nn : 0 ≤ (((l.drop i.1).take (j.1 - i.1)).map ω).sum :=
          List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨a, _, rfl⟩; exact hω a
        have hsum_eq : (l.map ω).sum = ((l.take i.1).map ω).sum +
            (((l.drop i.1).take (j.1 - i.1)).map ω).sum + ((l.drop j.1).map ω).sum := by
          conv_lhs =>
            rw [hdecomp, List.map_append, List.map_append, List.sum_append, List.sum_append]
          ring
        dsimp [l₁]; rw [List.map_append, List.sum_append]; linarith
      obtain ⟨l', h1, h2, h3⟩ := ih l₁.length (hlen ▸ hl₁_len) l₁ rfl
      exact ⟨l', h1, h2.trans hl₁_prod, h3.trans hl₁_sum⟩

/-- The minimum in `weightedKendallDist` is attained whenever `∀ k, 0 ≤ ω k`. -/
theorem weightedKendallDist_isLeast {X : Type*} [Fintype X]
    {ω : Fin (Fintype.card X - 1) → ℝ} (hω : ∀ k, 0 ≤ ω k)
    {R₁ R₂ : AcyclicOrder X} (h₁ : R₁ ∈ linearOrdersSet X) (h₂ : R₂ ∈ linearOrdersSet X) :
    IsLeast
      { w : ℝ | ∃ l : List (Fin (Fintype.card X - 1)),
        adjTranspWord l * rankPerm R₁ = rankPerm R₂ ∧ w = ∑ i : Fin l.length, ω l[i] }
      (weightedKendallDist ω R₁ R₂) := by
  classical
  let n := Fintype.card X; let N := Fintype.card (Equiv.Perm (Fin n))
  let short := Finset.univ.filter fun p : Σ m : Fin N, (Fin m.1 → Fin (n - 1)) =>
    adjTranspWord (List.ofFn p.2) * rankPerm R₁ = rankPerm R₂
  have hshort_ne : short.Nonempty := by
    obtain ⟨l, -, hprod⟩ := (permCoxeterSystem n).exists_isReduced (rankPerm R₂ * (rankPerm R₁)⁻¹)
    rw [← adjTranspWord_eq_wordProd] at hprod
    obtain ⟨l', hl'_len, hl'_prod, -⟩ := prune_adjTranspWord ω hω l.length l rfl
    exact ⟨⟨⟨l'.length, hl'_len⟩, fun i => l'[i.1]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; rw [list_ofFn_getElem l' rfl, hl'_prod, ← hprod, inv_mul_cancel_right]⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    Finset.exists_min_image short (fun p => ((List.ofFn p.2).map ω).sum) hshort_ne
  let l₀ := List.ofFn p₀.2
  have hleast : IsLeast { w : ℝ | ∃ l : List (Fin (n - 1)),
      adjTranspWord l * rankPerm R₁ = rankPerm R₂ ∧ w = ∑ i : Fin l.length, ω l[i] }
      ((l₀.map ω).sum) := by
    refine ⟨⟨l₀, (Finset.mem_filter.mp hp₀_mem).2, (sum_fin_getElem_eq_map_sum l₀ ω).symm⟩, ?_⟩
    rintro w ⟨l, hl_eq, rfl⟩; rw [sum_fin_getElem_eq_map_sum]
    obtain ⟨l', hl'_len, hl'_prod, hl'_sum⟩ := prune_adjTranspWord ω hω l.length l rfl
    let p' : Σ m : Fin N, (Fin m.1 → Fin (n - 1)) := ⟨⟨l'.length, hl'_len⟩, fun i => l'[i.1]⟩
    have hmin := hp₀_min p' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp [p']; rw [list_ofFn_getElem l' rfl, hl'_prod, hl_eq]⟩)
    dsimp [p'] at hmin; rw [list_ofFn_getElem l' rfl] at hmin; exact hmin.trans hl'_sum
  rw [weightedKendallDist_eq_sInf ω h₁ h₂, hleast.csInf_eq]; exact hleast

/-- Semimetric axioms on a subset `S ⊆ AcyclicOrder X`. -/
structure IsSemimetricOn {X : Type*} (S : Set (AcyclicOrder X))
    (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop where
  /-- Nonnegativity on `S`. -/
  nonneg : ∀ R₁ ∈ S, ∀ R₂ ∈ S, 0 ≤ d R₁ R₂
  /-- Zero self-distance on `S`. -/
  self : ∀ R ∈ S, d R R = 0
  /-- Symmetry on `S`. -/
  symm : ∀ R₁ ∈ S, ∀ R₂ ∈ S, d R₁ R₂ = d R₂ R₁
  /-- Triangle inequality on `S`. -/
  triangle : ∀ R₁ ∈ S, ∀ R₂ ∈ S, ∀ R₃ ∈ S, d R₁ R₃ ≤ d R₁ R₂ + d R₂ R₃

/-- Metric axioms on a subset `S ⊆ AcyclicOrder X`. -/
structure IsMetricOn {X : Type*} (S : Set (AcyclicOrder X))
    (d : AcyclicOrder X → AcyclicOrder X → ℝ) : Prop extends IsSemimetricOn S d where
  /-- Indiscernibility implies equality on `S`. -/
  eq_of_dist_eq_zero : ∀ R₁ ∈ S, ∀ R₂ ∈ S, d R₁ R₂ = 0 → R₁ = R₂

/-- `MetricSpace S` induced by `IsMetricOn S d`. -/
@[instance_reducible]
noncomputable def IsMetricOn.toMetricSpace {X : Type*} {S : Set (AcyclicOrder X)}
    {d : AcyclicOrder X → AcyclicOrder X → ℝ} (hd : IsMetricOn S d) :
    MetricSpace S where
  dist x y := d x.1 y.1
  dist_self x := hd.self x.1 x.2
  dist_comm x y := hd.symm x.1 x.2 y.1 y.2
  dist_triangle x y z := hd.triangle x.1 x.2 y.1 y.2 z.1 z.2
  eq_of_dist_eq_zero {x y} hxy := Subtype.ext (hd.eq_of_dist_eq_zero x.1 x.2 y.1 y.2 hxy)

/-- For nonnegative weights `ω`, `weightedKendallDist ω` is a semimetric on `𝕃(X)`. -/
theorem weightedKendallDist_isSemimetricOn {X : Type*} [Fintype X]
    {ω : Fin (Fintype.card X - 1) → ℝ} (hω : ∀ k, 0 ≤ ω k) :
    IsSemimetricOn (linearOrdersSet X) (weightedKendallDist ω) where
  nonneg R₁ h₁ R₂ h₂ := by
    obtain ⟨⟨l, _, hw⟩, -⟩ := weightedKendallDist_isLeast hω h₁ h₂
    rw [hw, sum_fin_getElem_eq_map_sum]
    exact List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨k, _, rfl⟩; exact hω k
  self R hR := by
    have hle : weightedKendallDist ω R R ≤ 0 :=
      (weightedKendallDist_isLeast hω hR hR).2 ⟨[], by simp, by simp⟩
    obtain ⟨⟨l, _, hw⟩, -⟩ := weightedKendallDist_isLeast hω hR hR
    have hge : 0 ≤ weightedKendallDist ω R R := by
      rw [hw, sum_fin_getElem_eq_map_sum]
      exact List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨k, _, rfl⟩; exact hω k
    linarith
  symm R₁ h₁ R₂ h₂ := by
    have hle : ∀ A ∈ linearOrdersSet X, ∀ B ∈ linearOrdersSet X,
        weightedKendallDist ω A B ≤ weightedKendallDist ω B A := fun A hA B hB => by
      obtain ⟨⟨l, hl, hw⟩, -⟩ := weightedKendallDist_isLeast hω hB hA
      have hwrev : (∑ i : Fin l.reverse.length, ω l.reverse[i]) = weightedKendallDist ω B A := by
        rw [sum_fin_getElem_eq_map_sum, List.map_reverse, List.sum_reverse,
          ← sum_fin_getElem_eq_map_sum, ← hw]
      exact (weightedKendallDist_isLeast hω hA hB).2
        ⟨l.reverse, by rw [adjTranspWord_reverse]; exact inv_mul_eq_of_eq_mul hl.symm, hwrev.symm⟩
    exact le_antisymm (hle R₁ h₁ R₂ h₂) (hle R₂ h₂ R₁ h₁)
  triangle R₁ h₁ R₂ h₂ R₃ h₃ := by
    obtain ⟨⟨l₁, hl₁, hw₁⟩, -⟩ := weightedKendallDist_isLeast hω h₁ h₂
    obtain ⟨⟨l₂, hl₂, hw₂⟩, -⟩ := weightedKendallDist_isLeast hω h₂ h₃
    have hsum : (∑ i : Fin (l₂ ++ l₁).length, ω (l₂ ++ l₁)[i]) =
        weightedKendallDist ω R₁ R₂ + weightedKendallDist ω R₂ R₃ := by
      rw [sum_fin_getElem_eq_map_sum, List.map_append, List.sum_append,
        ← sum_fin_getElem_eq_map_sum, ← sum_fin_getElem_eq_map_sum, ← hw₁, ← hw₂, add_comm]
    exact (weightedKendallDist_isLeast hω h₁ h₃).2
      ⟨l₂ ++ l₁, by rw [adjTranspWord_append, mul_assoc, hl₁, hl₂], hsum.symm⟩

/-- For strictly positive weights `ω`, `weightedKendallDist ω` is a metric on `𝕃(X)`. -/
theorem weightedKendallDist_isMetric {X : Type*} [Fintype X]
    {ω : Fin (Fintype.card X - 1) → ℝ} (hω : ∀ k, 0 < ω k) :
    IsMetricOn (linearOrdersSet X) (weightedKendallDist ω) where
  toIsSemimetricOn := weightedKendallDist_isSemimetricOn fun k => (hω k).le
  eq_of_dist_eq_zero R₁ h₁ R₂ h₂ hzero := by
    obtain ⟨⟨l, hl, hw⟩, -⟩ := weightedKendallDist_isLeast (fun k => (hω k).le) h₁ h₂
    rw [hzero, sum_fin_getElem_eq_map_sum] at hw
    cases l with
    | nil => rw [adjTranspWord_nil, one_mul] at hl; exact rankPerm_injOn h₁ h₂ hl
    | cons k l' =>
      rw [List.map_cons, List.sum_cons] at hw
      have hnn : 0 ≤ (l'.map ω).sum := List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨j, _, rfl⟩; exact (hω j).le
      linarith [hω k]

abbrev _root_.Equiv.Perm.kendallDist {n : ℕ} (σ π : Equiv.Perm (Fin n)) : ℕ :=
  PaperLib.Equiv.Perm.kendallDist σ π

/-- For constant weight `ω ≡ 2`, `weightedKendallDist` equals `2 * kendallDist` (KSB metric). -/
theorem weightedKendallDist_const_two_eq_kendallDist {X : Type*} [Fintype X]
    {R₁ R₂ : AcyclicOrder X} (h₁ : R₁ ∈ linearOrdersSet X) (h₂ : R₂ ∈ linearOrdersSet X) :
    weightedKendallDist (fun _ => (2 : ℝ)) R₁ R₂ =
      2 * ((rankPerm R₁).kendallDist (rankPerm R₂) : ℝ) := by
  obtain ⟨⟨l₀, hl₀, hlen₀⟩, hmin⟩ :=
    PaperLib.Equiv.Perm.isLeast_kendallDist_adjacentSwapWord (rankPerm R₁) (rankPerm R₂)
  refine (weightedKendallDist_isLeast (fun _ => by norm_num) h₁ h₂).unique
    ⟨⟨l₀, by rwa [adjTranspWord_eq_wordProd], by simp [hlen₀]; ring⟩, fun w ⟨l, hl, hw⟩ => ?_⟩
  rw [hw]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : ((rankPerm R₁).kendallDist (rankPerm R₂) : ℝ) ≤ (l.length : ℝ) := by
    exact_mod_cast hmin ⟨l, by rwa [← adjTranspWord_eq_wordProd], rfl⟩
  linarith

/-! ### Equivalence `D = d_{ω_top}` on `𝕃(X)` and Proposition 3.5 -/

/-- The top-difference weight function `ω_top(k) = 2 ^ (n - (k + 1))`. -/
def omegaTop (n : ℕ) (k : Fin (n - 1)) : ℝ := (2 : ℝ) ^ (n - (k.1 + 1))

theorem omegaTop_def (n : ℕ) (k : Fin (n - 1)) :
    omegaTop n k = (2 : ℝ) ^ (n - (k.1 + 1)) := by rfl

private theorem omegaTop_pos {n : ℕ} (k : Fin (n - 1)) : 0 < omegaTop n k := by
  rw [omegaTop_def]; positivity

private def orderOfEquiv {X : Type*} [Fintype X] (e : Fin (Fintype.card X) ≃ X) :
    AcyclicOrder X where
  rel u v := e.symm u ≤ e.symm v
  refl := isReflRel_def.mpr fun _ => le_rfl
  acyclic := isAcyclic_of_trans (isTransRel_def.mpr fun _ _ _ => le_trans)

private theorem orderOfEquiv_asym {X : Type*} [Fintype X] (e : Fin (Fintype.card X) ≃ X)
    {u v : X} : (orderOfEquiv e).asym u v ↔ e.symm u < e.symm v := by
  rw [AcyclicOrder.asym_iff]
  change (e.symm u ≤ e.symm v ∧ ¬ e.symm v ≤ e.symm u) ↔ e.symm u < e.symm v
  exact lt_iff_le_not_ge.symm

private theorem orderOfEquiv_isLinearOrder {X : Type*} [Fintype X]
    (e : Fin (Fintype.card X) ≃ X) : (orderOfEquiv e).IsLinearOrder := by
  rw [AcyclicOrder.isLinearOrder_def, AcyclicOrder.isPartialOrder_def,
    AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def, AcyclicOrder.isTotal_def,
    isTransRel_def, isAntisymmRel_def, isTotalRel_def]
  exact ⟨⟨fun _ _ _ => le_trans, fun _ _ h₁ h₂ => e.symm.injective (le_antisymm h₁ h₂)⟩,
    fun _ _ => le_total _ _⟩

private theorem linearOrderRankEquiv_orderOfEquiv {X : Type*} [Fintype X]
    (e : Fin (Fintype.card X) ≃ X) :
    linearOrderRankEquiv (orderOfEquiv e) (orderOfEquiv_isLinearOrder e) = e := by
  refine (linearOrderRankEquiv_unique (orderOfEquiv_isLinearOrder e) fun i j => ?_).symm
  rw [orderOfEquiv_asym]; simp

private theorem eq_orderOfEquiv_linearOrderRankEquiv {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) :
    orderOfEquiv (linearOrderRankEquiv R hR) = R := by
  refine AcyclicOrder.eq_of_antisymm_of_asym_eq
    (isAntisymm_of_isLinearOrder (orderOfEquiv_isLinearOrder _))
    (isAntisymm_of_isLinearOrder hR) ?_
  funext x y; let v := linearOrderRankEquiv R hR
  rw [orderOfEquiv_asym]
  conv_rhs => rw [← v.apply_symm_apply x, ← v.apply_symm_apply y]
  rw [linearOrderRankEquiv_asym_iff hR]

private noncomputable def adjSwapOrder {X : Type*} [Fintype X]
    (R : AcyclicOrder X) (hR : R.IsLinearOrder) (k : Fin (Fintype.card X - 1)) :
    AcyclicOrder X :=
  orderOfEquiv ((adjTransp (Fintype.card X) k).trans (linearOrderRankEquiv R hR))

private theorem adjSwapOrder_mem {X : Type*} [Fintype X]
    (R : AcyclicOrder X) (hR : R.IsLinearOrder) (k : Fin (Fintype.card X - 1)) :
    adjSwapOrder R hR k ∈ linearOrdersSet X :=
  mem_linearOrdersSet.mpr (orderOfEquiv_isLinearOrder _)

private theorem rankPerm_adjSwapOrder {X : Type*} [Fintype X]
    (R : AcyclicOrder X) (hR : R.IsLinearOrder) (k : Fin (Fintype.card X - 1)) :
    rankPerm (adjSwapOrder R hR k) = adjTransp (Fintype.card X) k * rankPerm R := by
  dsimp [adjSwapOrder]
  rw [rankPerm_of_isLinearOrder (orderOfEquiv_isLinearOrder _), rankPerm_of_isLinearOrder hR,
    linearOrderRankEquiv_orderOfEquiv]
  apply Equiv.ext; intro i
  simp only [Equiv.trans_apply, Equiv.symm_trans, Equiv.Perm.mul_apply]
  change ((adjTransp (Fintype.card X) k)⁻¹ _) = _; rw [adjTransp_inv]

private theorem adjSwapOrder_asym_iff {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) (k : Fin (Fintype.card X - 1)) (x y : X) :
    let v := linearOrderRankEquiv R hR
    let a := v ⟨k.1, by omega⟩
    let b := v ⟨k.1 + 1, by omega⟩
    ((adjSwapOrder R hR k).asym x y ↔ (x = b ∧ y = a) ∨ (¬ (x = a ∧ y = b) ∧ R.asym x y)) := by
  intro v a b
  obtain ⟨i, rfl⟩ := v.surjective x; obtain ⟨j, rfl⟩ := v.surjective y
  dsimp only [adjSwapOrder]
  rw [orderOfEquiv_asym, Equiv.symm_trans, Equiv.trans_apply, Equiv.trans_apply,
    v.symm_apply_apply, v.symm_apply_apply, linearOrderRankEquiv_asym_iff hR]
  change (adjTransp (Fintype.card X) k)⁻¹ i < (adjTransp (Fintype.card X) k)⁻¹ j ↔ _
  rw [adjTransp_inv, Fin.lt_def, val_adjTransp_apply, val_adjTransp_apply, Fin.lt_def]
  simp only [a, b, v.injective.eq_iff, Fin.ext_iff]
  have hk := k.isLt; have hi := i.isLt; have hj := j.isLt
  split_ifs <;> omega

private theorem card_principalFilterFinset_linearOrderRankEquiv {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) (i : Fin (Fintype.card X)) :
    (principalFilterFinset (linearOrderRankEquiv R hR i) R.asym).card =
      Fintype.card X - 1 - i.1 := by
  have h1 := card_principalFilter_add_principalIdeal_of_isLinearOrder hR
    (linearOrderRankEquiv R hR i)
  have h2 := card_principalIdealFinset_linearOrderRankEquiv hR i
  omega

private theorem sum_pow_principalFilter_of_isLinearOrder {X : Type*} [Fintype X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) :
    (∑ x : X, (2 : ℝ) ^ ((principalFilterFinset x R.asym).card + 1)) =
      2 * ((2 : ℝ) ^ Fintype.card X - 1) := by
  rw [← sum_pow_sub_principalIdeal_of_isLinearOrder hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := card_principalFilter_add_principalIdeal_of_isLinearOrder hR x
  have := card_principalIdealFinset_le_sub_one x R
  have hexp : (principalFilterFinset x R.asym).card + 1 =
      (Fintype.card X - (principalIdealFinset x R.asym).card - 1) + 1 := by omega
  rw [hexp, pow_succ]; ring

private theorem topDiffDist_adjSwapOrder {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {R : AcyclicOrder X} (hR : R.IsLinearOrder) (k : Fin (Fintype.card X - 1)) :
    topDiffDist R (adjSwapOrder R hR k) = omegaTop (Fintype.card X) k := by
  let v := linearOrderRankEquiv R hR; let a := v ⟨k.1, by omega⟩; let b := v ⟨k.1 + 1, by omega⟩
  let R' := adjSwapOrder R hR k
  have hab : a ≠ b := v.injective.ne (Fin.ne_of_val_ne (by simp))
  rw [topDiffDist_linearOrder_eq (mem_linearOrdersSet.mpr hR) (adjSwapOrder_mem R hR k),
    ← sum_pow_principalFilter_of_isLinearOrder hR, ← Finset.sum_sub_distrib]
  have hterm : ∀ x : X, x ≠ a → (2 : ℝ) ^ ((principalFilterFinset x R.asym).card + 1) -
      (2 : ℝ) ^ ((principalFilterFinset x R.asym ∩ principalFilterFinset x R'.asym).card + 1) =
      0 := fun x hxa => by
    rw [Finset.inter_eq_left.mpr fun z hz => by
      rw [mem_principalFilterFinset] at hz ⊢
      have hasym := adjSwapOrder_asym_iff hR k x z; dsimp only [v, a, b, R'] at hasym ⊢
      rw [hasym]; exact Or.inr ⟨fun h => hxa h.1, hz⟩, sub_self]
  rw [Finset.sum_eq_single a (fun x _ hxa => hterm x hxa) (fun ha => absurd (Finset.mem_univ a) ha)]
  have ha_inter : principalFilterFinset a R.asym ∩ principalFilterFinset a R'.asym =
      (principalFilterFinset a R.asym).erase b := by
    ext z; simp only [Finset.mem_inter, mem_principalFilterFinset, Finset.mem_erase]
    have hasym := adjSwapOrder_asym_iff hR k a z; dsimp only [v, a, b, R'] at hasym ⊢
    rw [hasym]
    exact ⟨fun ⟨haz, h⟩ => h.elim (fun h1 => absurd h1.1 hab) (fun ⟨hne, _⟩ =>
      ⟨fun hzb => hne ⟨rfl, hzb⟩, haz⟩), fun ⟨hzb, haz⟩ => ⟨haz, Or.inr ⟨fun h => hzb h.2, haz⟩⟩⟩
  have hba_mem : b ∈ principalFilterFinset a R.asym := mem_principalFilterFinset.mpr
    ((linearOrderRankEquiv_asym_iff hR).mpr (Fin.lt_def.mpr (by simp)))
  have hcard_a : (principalFilterFinset a R.asym).card = Fintype.card X - (k.1 + 1) := by
    have h := card_principalFilterFinset_linearOrderRankEquiv hR ⟨k.1, by omega⟩
    dsimp [v, a] at h ⊢; omega
  rw [ha_inter, Finset.card_erase_of_mem hba_mem, hcard_a,
    show Fintype.card X - (k.1 + 1) - 1 + 1 = Fintype.card X - (k.1 + 1) by omega,
    omegaTop_def, pow_succ]; ring

private theorem topDiffDist_le_of_adjTranspWord {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    ∀ l : List (Fin (Fintype.card X - 1)),
      ∀ R₁ R₂ : AcyclicOrder X, R₁ ∈ linearOrdersSet X → R₂ ∈ linearOrdersSet X →
        adjTranspWord l * rankPerm R₁ = rankPerm R₂ →
        topDiffDist R₁ R₂ ≤ (l.map (omegaTop (Fintype.card X))).sum := by
  intro l; induction l with
  | nil =>
    intro R₁ R₂ h₁ h₂ hl; rw [adjTranspWord_nil, one_mul] at hl
    rw [rankPerm_injOn h₁ h₂ hl, topDiffDist_def,
      (topDiffSemimetric_isSemimetric Measure.count).self]; simp
  | cons k l ih =>
    intro R₁ R₂ h₁ h₂ hl; rw [mem_linearOrdersSet] at h₂
    let R' := adjSwapOrder R₂ h₂ k
    have hl' : adjTranspWord l * rankPerm R₁ = rankPerm R' := by
      rw [rankPerm_adjSwapOrder R₂ h₂ k]; rw [adjTranspWord_cons, mul_assoc] at hl
      simpa [← mul_assoc] using congrArg (fun σ => adjTransp (Fintype.card X) k * σ) hl
    have htri := (topDiffSemimetric_isSemimetric (X := X) Measure.count).triangle R₁ R' R₂
    rw [← topDiffDist_def, ← topDiffDist_def, ← topDiffDist_def] at htri
    have hstep := topDiffDist_adjSwapOrder h₂ k
    rw [topDiffDist_def, (topDiffSemimetric_isSemimetric Measure.count).symm, ← topDiffDist_def]
      at hstep
    have hih := ih R₁ R' h₁ (adjSwapOrder_mem R₂ h₂ k) hl'
    rw [List.map_cons, List.sum_cons]; linarith

private noncomputable def discordantPairsFinset {X : Type*} [Fintype X]
    (R₁ R₂ : AcyclicOrder X) : Finset (X × X) :=
  @Finset.filter (X × X) (fun q => q.1 ≠ q.2 ∧ R₂.asym q.2 q.1 ∧ R₁.asym q.1 q.2)
    (Classical.decPred _) Finset.univ

private theorem mem_discordantPairsFinset {X : Type*} [Fintype X]
    {R₁ R₂ : AcyclicOrder X} {q : X × X} :
    q ∈ discordantPairsFinset R₁ R₂ ↔ q.1 ≠ q.2 ∧ R₂.asym q.2 q.1 ∧ R₁.asym q.1 q.2 := by
  classical
  simp [discordantPairsFinset]

private theorem kendallDist_rankPerm_eq_card_discordantPairs {X : Type*} [Fintype X]
    {R₁ R₂ : AcyclicOrder X} (h₁ : R₁.IsLinearOrder) (h₂ : R₂.IsLinearOrder) :
    PaperLib.Equiv.Perm.kendallDist (rankPerm R₁) (rankPerm R₂) =
      (discordantPairsFinset R₁ R₂).card := by
  classical
  rw [PaperLib.Equiv.Perm.kendallDist_eq_card_discordantPairs]
  let e := Fintype.equivFin X
  have hrk : ∀ {R : AcyclicOrder X} (hR : R.IsLinearOrder) {i j},
      rankPerm R i < rankPerm R j ↔ R.asym (e.symm i) (e.symm j) := fun {R} hR {i j} => by
    rw [rankPerm_of_isLinearOrder hR]
    change (linearOrderRankEquiv R hR).symm (e.symm i) <
      (linearOrderRankEquiv R hR).symm (e.symm j) ↔ _
    rw [← linearOrderRankEquiv_asym_iff hR, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2))
    (fun p hp => by rcases (Finset.mem_filter.mp hp).2 with ⟨hne, h2, h1⟩
                    exact mem_discordantPairsFinset.mpr ⟨e.symm.injective.ne hne,
                      (hrk h₂).mp h2, (hrk h₁).mp h1⟩)
    (fun _ _ _ _ h => Prod.ext (e.symm.injective (Prod.ext_iff.mp h).1)
      (e.symm.injective (Prod.ext_iff.mp h).2))
    (fun q hq => by
      rcases mem_discordantPairsFinset.mp hq with ⟨hne, h2, h1⟩
      refine ⟨(e q.1, e q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.ne hne,
        (hrk h₂).mpr (by simpa [e] using h2), (hrk h₁).mpr (by simpa [e] using h1)⟩, by simp⟩)

private theorem exists_adjTranspWord_weight_le_topDiffDist {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    ∀ d : ℕ, ∀ R₁ R₂ : AcyclicOrder X, R₁ ∈ linearOrdersSet X → R₂ ∈ linearOrdersSet X →
      PaperLib.Equiv.Perm.kendallDist (rankPerm R₁) (rankPerm R₂) = d →
      ∃ l : List (Fin (Fintype.card X - 1)),
        adjTranspWord l * rankPerm R₁ = rankPerm R₂ ∧
        (l.map (omegaTop (Fintype.card X))).sum ≤ topDiffDist R₁ R₂ := by
  intro d; induction d with
  | zero =>
    intro R₁ R₂ h₁ h₂ hd; rw [PaperLib.Equiv.Perm.kendallDist_eq_zero_iff] at hd
    rw [rankPerm_injOn h₁ h₂ hd]
    exact ⟨[], by simp,
      by simp [topDiffDist_def, (topDiffSemimetric_isSemimetric Measure.count).self]⟩
  | succ d ih =>
    intro R₁ R₂ h₁ h₂ hd
    have hne_R : R₁ ≠ R₂ := fun h => by
      rw [h, PaperLib.Equiv.Perm.kendallDist_self] at hd; omega
    rw [mem_linearOrdersSet] at h₁ h₂
    let n := Fintype.card X
    let v₁ := linearOrderRankEquiv R₁ h₁; let v₂ := linearOrderRankEquiv R₂ h₂
    have hv_ne : v₁ ≠ v₂ := fun heq => hne_R (by
      rw [← eq_orderOfEquiv_linearOrderRankEquiv h₁, ← eq_orderOfEquiv_linearOrderRankEquiv h₂]
      exact congrArg orderOfEquiv heq)
    let diffSet := Finset.univ.filter fun i : Fin n => v₁ i ≠ v₂ i
    have hdiff_ne : diffSet.Nonempty := by
      by_contra h_empty; apply hv_ne; ext i; by_contra hne
      exact h_empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    let r := diffSet.min' hdiff_ne
    have hr_ne : v₁ r ≠ v₂ r := (Finset.mem_filter.mp (Finset.min'_mem diffSet hdiff_ne)).2
    have hr_min : ∀ j : Fin n, j < r → v₁ j = v₂ j := fun j hj => by
      by_contra hne; exact lt_irrefl _ (lt_of_lt_of_le hj (Finset.min'_le diffSet j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)))
    let b := v₂ r; let m := v₁.symm b
    have hrm : r < m := lt_trichotomy r m |>.elim id fun h => h.elim
      (fun heq => absurd (congrArg v₁ heq |>.trans (v₁.apply_symm_apply b)) hr_ne)
      (fun hgt => absurd (v₂.injective (by rw [← hr_min m hgt, v₁.apply_symm_apply])) hgt.ne')
    have hm_pos : 0 < m.1 := Nat.lt_of_le_of_lt (Nat.zero_le r.1) (Fin.lt_def.mp hrm)
    let k : Fin (n - 1) := ⟨m.1 - 1, by omega⟩
    let a := v₁ ⟨k.1, by omega⟩; let R' := adjSwapOrder R₁ h₁ k
    have hR' : R'.IsLinearOrder := orderOfEquiv_isLinearOrder _
    have hm_succ : (⟨k.1 + 1, by omega⟩ : Fin n) = m := Fin.ext (by dsimp [k]; omega)
    have hb_eq : v₁ ⟨k.1 + 1, by omega⟩ = b := by rw [hm_succ]; exact v₁.apply_symm_apply b
    have hab : a ≠ b := by
      rw [← hb_eq]; exact v₁.injective.ne (Fin.ne_of_val_ne (by dsimp [k]; omega))
    have hR1_ab : R₁.asym a b := by
      rw [← hb_eq]; exact (linearOrderRankEquiv_asym_iff h₁).mpr (Fin.lt_def.mpr (by dsimp; omega))
    have hR2_ba : R₂.asym b a := by
      let ja := v₂.symm a
      have hlt : r < ja := lt_trichotomy r ja |>.elim id fun h => h.elim
        (fun heq => absurd (by rw [← v₂.apply_symm_apply a]; exact congrArg v₂ heq.symm) hab)
        (fun hgt => by
          have h2 := v₁.injective (by rw [hr_min ja hgt, v₂.apply_symm_apply] :
            v₁ ja = v₁ ⟨k.1, by omega⟩)
          have := Fin.lt_def.mp hgt; have := Fin.lt_def.mp hrm
          have := congrArg Fin.val h2; dsimp [k] at this; omega)
      dsimp [b]; rw [← v₂.apply_symm_apply a]; exact (linearOrderRankEquiv_asym_iff h₂).mpr hlt
    have hb_sub : principalFilterFinset b R₁.asym ⊆ principalFilterFinset b R₂.asym := by
      intro z hz; rw [mem_principalFilterFinset] at hz ⊢
      have hmz : m < v₁.symm z := (linearOrderRankEquiv_asym_iff h₁).mp (by
        change R₁.asym (v₁ m) (v₁ (v₁.symm z))
        rw [v₁.apply_symm_apply, v₁.apply_symm_apply]; exact hz)
      have hrz : r < v₂.symm z := lt_trichotomy r (v₂.symm z) |>.elim id fun h => h.elim
        (fun heq => absurd (by
            have hzb : z = b := by rw [← v₂.apply_symm_apply z]; exact congrArg v₂ heq.symm
            exact hzb ▸ hz) (R₁.asym_irrefl b))
        (fun hgt => by
          have h2 : v₂.symm z = v₁.symm z := v₁.injective (by
            rw [hr_min _ hgt, v₂.apply_symm_apply, v₁.apply_symm_apply])
          exact absurd (h2 ▸ hgt) (lt_asymm (lt_trans hrm hmz)))
      dsimp [b]; rw [← v₂.apply_symm_apply z]; exact (linearOrderRankEquiv_asym_iff h₂).mpr hrz
    have hasym' : ∀ u v : X, R'.asym u v ↔ (u = b ∧ v = a) ∨ (¬ (u = a ∧ v = b) ∧ R₁.asym u v) :=
      fun u v => by
        have h0 := adjSwapOrder_asym_iff h₁ k u v; dsimp only [v₁] at h0
        have ha_d : v₁ ⟨k.1, by omega⟩ = a := rfl; rw [ha_d, hb_eq] at h0; exact h0
    have hd' : PaperLib.Equiv.Perm.kendallDist (rankPerm R') (rankPerm R₂) = d := by
      rw [kendallDist_rankPerm_eq_card_discordantPairs hR' h₂]
      rw [kendallDist_rankPerm_eq_card_discordantPairs h₁ h₂] at hd
      have hs_eq : discordantPairsFinset R' R₂ = (discordantPairsFinset R₁ R₂).erase (a, b) := by
        ext ⟨u, v⟩
        simp only [mem_discordantPairsFinset, Finset.mem_erase, ne_eq, Prod.mk.injEq, hasym']
        exact ⟨fun ⟨hne, h2, h⟩ => h.elim (fun ⟨hu, hv⟩ => False.elim (R₂.asym_asymm hR2_ba
            (hu ▸ hv ▸ h2))) fun ⟨hnot, h1⟩ => ⟨hnot, hne, h2, h1⟩,
          fun ⟨hnot, hne, h2, h1⟩ => ⟨hne, h2, Or.inr ⟨hnot, h1⟩⟩⟩
      have hcard' :
          (discordantPairsFinset R' R₂).card + 1 = (discordantPairsFinset R₁ R₂).card := by
        rw [hs_eq, Finset.card_erase_add_one (mem_discordantPairsFinset.mpr ⟨hab, hR2_ba, hR1_ab⟩)]
      omega
    have hdist_eq : topDiffDist R₁ R₂ = topDiffDist R' R₂ + omegaTop n k := by
      rw [topDiffDist_linearOrder_eq (mem_linearOrdersSet.mpr h₁) (mem_linearOrdersSet.mpr h₂),
        topDiffDist_linearOrder_eq (adjSwapOrder_mem R₁ h₁ k) (mem_linearOrdersSet.mpr h₂)]
      have hdiff_other : ∀ x : X, x ≠ a → x ≠ b →
          principalFilterFinset x R'.asym = principalFilterFinset x R₁.asym := fun x hxa hxb => by
        ext z; simp only [mem_principalFilterFinset, hasym']
        exact ⟨fun h => h.elim (fun h1 => absurd h1.1 hxb) And.right,
          fun h => Or.inr ⟨fun h1 => hxa h1.1, h⟩⟩
      have hdiff_a : principalFilterFinset a R'.asym ∩ principalFilterFinset a R₂.asym =
          principalFilterFinset a R₁.asym ∩ principalFilterFinset a R₂.asym := by
        ext z; simp only [Finset.mem_inter, mem_principalFilterFinset, hasym']
        exact ⟨fun ⟨h, h2⟩ => ⟨h.elim (fun h1 => absurd h1.1 hab) And.right, h2⟩,
          fun ⟨h1, h2⟩ => ⟨Or.inr ⟨fun h => R₂.asym_asymm hR2_ba (h.2 ▸ h2), h1⟩, h2⟩⟩
      have hdiff_b : principalFilterFinset b R'.asym ∩ principalFilterFinset b R₂.asym =
          insert a (principalFilterFinset b R₁.asym ∩ principalFilterFinset b R₂.asym) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, mem_principalFilterFinset, hasym']
        exact ⟨fun ⟨h, h2⟩ => h.elim (fun h1 => Or.inl h1.2) (fun ⟨_, h1⟩ => Or.inr ⟨h1, h2⟩),
          fun h => h.elim (fun hz => ⟨Or.inl (by simp [hz]), hz ▸ hR2_ba⟩)
            fun ⟨h1, h2⟩ => ⟨Or.inr ⟨fun h => hab h.1.symm, h1⟩, h2⟩⟩
      have hcard_b : (principalFilterFinset b R₁.asym ∩ principalFilterFinset b R₂.asym).card =
          n - (k.1 + 1) - 1 := by
        rw [Finset.inter_eq_left.mpr hb_sub]
        have h := card_principalFilterFinset_linearOrderRankEquiv h₁ m
        rw [v₁.apply_symm_apply] at h; dsimp [n, k] at h ⊢; omega
      have ha_notMem : a ∉ principalFilterFinset b R₁.asym ∩ principalFilterFinset b R₂.asym :=
        fun h => R₁.asym_asymm hR1_ab (mem_principalFilterFinset.mp (Finset.mem_inter.mp h).1)
      have hsum_eq : (∑ x : X, (2 : ℝ) ^ ((principalFilterFinset x R'.asym ∩
            principalFilterFinset x R₂.asym).card + 1)) - (∑ x : X, (2 : ℝ) ^
            ((principalFilterFinset x R₁.asym ∩ principalFilterFinset x R₂.asym).card + 1)) =
          omegaTop n k := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b (fun x _ hxb => by
          by_cases hxa : x = a
          · subst hxa; rw [hdiff_a, sub_self]
          · rw [hdiff_other x hxa hxb, sub_self]) (fun hb => absurd (Finset.mem_univ b) hb)]
        rw [hdiff_b, Finset.card_insert_of_notMem ha_notMem, hcard_b,
          show n - (k.1 + 1) - 1 + 1 = n - (k.1 + 1) by dsimp [k]; omega, omegaTop_def, pow_succ]
        ring
      linarith
    obtain ⟨l', hl'_eq, hl'_sum⟩ :=
      ih R' R₂ (adjSwapOrder_mem R₁ h₁ k) (mem_linearOrdersSet.mpr h₂) hd'
    exact ⟨l' ++ [k], by rw [adjTranspWord_append, adjTranspWord_cons, adjTranspWord_nil, mul_one,
      mul_assoc, ← rankPerm_adjSwapOrder R₁ h₁ k, hl'_eq],
      by rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; linarith⟩

/-- Identity `D(R₁, R₂) = d_{ω_top}(R₁, R₂)` on `𝕃(X)` for `ω_top(k) = 2 ^ (|X| - (k + 1))`. -/
theorem topDiffDist_eq_weightedKendallDist {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {R₁ R₂ : AcyclicOrder X} (h₁ : R₁ ∈ linearOrdersSet X) (h₂ : R₂ ∈ linearOrdersSet X) :
    topDiffDist R₁ R₂ = weightedKendallDist (omegaTop (Fintype.card X)) R₁ R₂ := by
  have hle₁ : topDiffDist R₁ R₂ ≤ weightedKendallDist (omegaTop (Fintype.card X)) R₁ R₂ := by
    obtain ⟨⟨l, hl, hw⟩, -⟩ := weightedKendallDist_isLeast (fun k => (omegaTop_pos k).le) h₁ h₂
    rw [hw, sum_fin_getElem_eq_map_sum]; exact topDiffDist_le_of_adjTranspWord l R₁ R₂ h₁ h₂ hl
  have hle₂ : weightedKendallDist (omegaTop (Fintype.card X)) R₁ R₂ ≤ topDiffDist R₁ R₂ := by
    obtain ⟨l, hl, hw⟩ := exists_adjTranspWord_weight_le_topDiffDist _ R₁ R₂ h₁ h₂ rfl
    have hmin := (weightedKendallDist_isLeast (fun k => (omegaTop_pos k).le) h₁ h₂).2
    have hmem : (l.map (omegaTop (Fintype.card X))).sum ∈
        { w : ℝ | ∃ l' : List (Fin (Fintype.card X - 1)),
          adjTranspWord l' * rankPerm R₁ = rankPerm R₂ ∧
            w = ∑ i : Fin l'.length, omegaTop (Fintype.card X) l'[i] } :=
      ⟨l, hl, (sum_fin_getElem_eq_map_sum l (omegaTop (Fintype.card X))).symm⟩
    exact (hmin hmem).trans hw
  exact le_antisymm hle₁ hle₂

/-! ### Uniform-Measure Characterization and Counterexamples -/

/-- Scaling the counting measure by `c` scales `topDiffDist` by `c.toReal`. -/
theorem topDiffSemimetric_smul_count {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (c : ENNReal) (R₁ R₂ : AcyclicOrder X) :
    topDiffSemimetric (c • Measure.count) R₁ R₂ = c.toReal * topDiffDist R₁ R₂ := by
  rw [topDiffDist_def, topDiffSemimetric_def, topDiffSemimetric_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => measureReal_ennreal_smul_apply c

/-- Scaling nonnegative weights `ω` by `c ≥ 0` scales `weightedKendallDist` by `c`. -/
theorem weightedKendallDist_const_mul {X : Type*} [Fintype X]
    {c : ℝ} (hc : 0 ≤ c) {ω : Fin (Fintype.card X - 1) → ℝ} (hω : ∀ k, 0 ≤ ω k)
    {R₁ R₂ : AcyclicOrder X} (h₁ : R₁ ∈ linearOrdersSet X) (h₂ : R₂ ∈ linearOrdersSet X) :
    weightedKendallDist (fun k => c * ω k) R₁ R₂ = c * weightedKendallDist ω R₁ R₂ := by
  obtain ⟨⟨l₀, hl₀, hw₀⟩, hmin⟩ := weightedKendallDist_isLeast hω h₁ h₂
  have hleast : IsLeast
      { w : ℝ | ∃ l : List (Fin (Fintype.card X - 1)),
        adjTranspWord l * rankPerm R₁ = rankPerm R₂ ∧ w = ∑ i : Fin l.length, c * ω l[i] }
      (c * weightedKendallDist ω R₁ R₂) :=
    ⟨⟨l₀, hl₀, by rw [hw₀, Finset.mul_sum]⟩, fun _ ⟨l, hl, hfl⟩ => by
      rw [hfl, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hmin ⟨l, hl, rfl⟩) hc⟩
  exact (weightedKendallDist_isLeast (fun k => mul_nonneg hc (hω k)) h₁ h₂).unique hleast

/-- Any full-support finite measure induces a metric on `𝕃(X)` via `D^μ`. -/
theorem topDiffSemimetric_isMetricOn_linearOrders {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (hpos : ∀ x : X, 0 < μ.real {x}) :
    IsMetricOn (linearOrdersSet X) (topDiffSemimetric μ) where
  nonneg R₁ _ R₂ _ := (topDiffSemimetric_isSemimetric μ).nonneg R₁ R₂
  self R _ := (topDiffSemimetric_isSemimetric μ).self R
  symm R₁ _ R₂ _ := (topDiffSemimetric_isSemimetric μ).symm R₁ R₂
  triangle R₁ _ R₂ _ R₃ _ := (topDiffSemimetric_isSemimetric μ).triangle R₁ R₂ R₃
  eq_of_dist_eq_zero R₁ h₁ R₂ h₂ hzero := by
    by_contra hne
    have hpair : ∃ x y : X, (R₁.asym x y ∧ ¬ R₂.asym x y) ∨ (R₂.asym x y ∧ ¬ R₁.asym x y) := by
      rw [mem_linearOrdersSet] at h₁ h₂
      by_contra hall; apply hne; refine AcyclicOrder.eq_of_antisymm_of_asym_eq
        (isAntisymm_of_isLinearOrder h₁) (isAntisymm_of_isLinearOrder h₂) ?_
      funext x y; apply propext; by_contra hiff; apply hall; refine ⟨x, y, ?_⟩
      by_cases h1 : R₁.asym x y <;> by_cases h2 : R₂.asym x y <;> tauto
    obtain ⟨x, y, hxy⟩ := hpair
    wlog hxy1 : R₁.asym x y ∧ ¬ R₂.asym x y generalizing R₁ R₂
    · exact this R₂ h₂ R₁ h₁ (by rwa [(topDiffSemimetric_isSemimetric μ).symm])
        (Ne.symm hne) (by tauto) (hxy.resolve_left hxy1)
    rw [mem_linearOrdersSet] at h₂
    have hyx2 : R₂.asym y x := by
      rcases isTotalRel_def.mp (isLinearOrder_unpack h₂).2.2 x y with h2 | h2
      · exact False.elim (hxy1.2 ((R₂.asym_eq_of_antisymm_iff
          (isAntisymm_of_isLinearOrder h₂)).mpr ⟨h2, R₁.asym_ne hxy1.1⟩))
      · exact (R₂.asym_eq_of_antisymm_iff
          (isAntisymm_of_isLinearOrder h₂)).mpr ⟨h2, (R₁.asym_ne hxy1.1).symm⟩
    have hx_mem : x ∈ symmDiff (maximalsFinset ({x, y} : Finset X) R₁.rel)
        (maximalsFinset ({x, y} : Finset X) R₂.rel) := by
      rw [Finset.mem_symmDiff]; left
      refine ⟨mem_maximalsFinset.mpr ⟨Finset.mem_insert_self _ _, fun z hz => ?_⟩, fun hm => ?_⟩
      · rw [← AcyclicOrder.asym_eq_asymPart R₁]
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact R₁.asym_irrefl _
        · rw [Finset.mem_singleton.mp hz]; exact R₁.asym_asymm hxy1.1
      · rw [mem_maximalsFinset] at hm
        exact hm.2 y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          (by rwa [← AcyclicOrder.asym_eq_asymPart R₂])
    have hterm_le : μ.real ({x} : Set X) ≤ topDiffSemimetric μ R₁ R₂ :=
      (measureReal_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hx_mem))).trans (by
        rw [topDiffSemimetric_def]
        exact Finset.single_le_sum (s := (Finset.univ : Finset (Finset X)))
          (f := fun S => μ.real ((symmDiff (maximalsFinset S R₁.rel)
            (maximalsFinset S R₂.rel) : Finset X) : Set X))
          (fun _ _ => measureReal_nonneg) (Finset.mem_univ _))
    linarith [hpos x]

/-- On `Fin 3`, `μ = 2 • Measure.count` is a finite measure whose `D^μ` is a metric on
`𝕃(Fin 3)` agreeing with `d_{2 ω_top}` on `𝕃(Fin 3)`, yet `D^μ ≠ D`. -/
theorem prop_3_5_uniqueness_counterexample :
    let μ : Measure (Fin 3) := (2 : ENNReal) • Measure.count
    IsFiniteMeasure μ ∧
      IsMetricOn (linearOrdersSet (Fin 3)) (topDiffSemimetric μ) ∧
      (∀ R₁ ∈ linearOrdersSet (Fin 3), ∀ R₂ ∈ linearOrdersSet (Fin 3),
        topDiffSemimetric μ R₁ R₂ =
          weightedKendallDist (fun k => 2 * (2 : ℝ) ^ (3 - (k.1 + 1))) R₁ R₂) ∧
      topDiffSemimetric μ ≠ topDiffDist := by
  let μ : Measure (Fin 3) := (2 : ENNReal) • Measure.count
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Measure.count_apply_finite, ENNReal.mul_lt_top]⟩
  refine ⟨hfin, topDiffSemimetric_isMetricOn_linearOrders μ (fun x => by
    simp [μ, Measure.real]), fun R₁ h₁ R₂ h₂ => ?_, fun heq => ?_⟩
  · rw [topDiffSemimetric_smul_count (2 : ENNReal), ENNReal.toReal_ofNat,
      topDiffDist_eq_weightedKendallDist h₁ h₂,
      ← weightedKendallDist_const_mul (by norm_num) (fun k => (omegaTop_pos k).le) h₁ h₂]
    simp [omegaTop_def]
  · let R₁ := orderOfEquiv ((Fintype.equivFin (Fin 3)).symm : Fin (Fintype.card (Fin 3)) ≃ Fin 3)
    let k : Fin (Fintype.card (Fin 3) - 1) := ⟨1, by simp⟩
    let R₂ := adjSwapOrder R₁ (orderOfEquiv_isLinearOrder _) k
    have hval := congrFun (congrFun heq R₁) R₂
    rw [topDiffSemimetric_smul_count (2 : ENNReal), ENNReal.toReal_ofNat,
      topDiffDist_adjSwapOrder (orderOfEquiv_isLinearOrder _) k, omegaTop_def] at hval
    have hexp : Fintype.card (Fin 3) - (k.1 + 1) = 1 := by simp [k]
    rw [hexp] at hval; norm_num at hval

private theorem topDiffSemimetric_adjSwapOrder_last {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hn : 2 ≤ Fintype.card X) (b : Fin (Fintype.card X) ≃ X) :
    let n := Fintype.card X; let k : Fin (n - 1) := ⟨n - 2, by omega⟩
    let R₁ := orderOfEquiv b; let R₂ := adjSwapOrder R₁ (orderOfEquiv_isLinearOrder b) k
    topDiffSemimetric μ R₁ R₂ = μ.real {b ⟨n - 2, by omega⟩} + μ.real {b ⟨n - 1, by omega⟩} := by
  intro n k R₁ R₂
  let u := b ⟨n - 2, by omega⟩; let v := b ⟨n - 1, by omega⟩
  have huv : u ≠ v := b.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
  have hb_eq : linearOrderRankEquiv R₁ (orderOfEquiv_isLinearOrder b) = b :=
    linearOrderRankEquiv_orderOfEquiv b
  have hasym : ∀ z w : X,
      R₂.asym z w ↔ (z = v ∧ w = u) ∨ (¬ (z = u ∧ w = v) ∧ R₁.asym z w) := fun z w => by
    have h0 := adjSwapOrder_asym_iff (orderOfEquiv_isLinearOrder b) k z w
    dsimp only at h0; rw [hb_eq] at h0
    have hk_val : k.1 = n - 2 := rfl
    rw [show (⟨k.1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext hk_val,
      show (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
        Fin.ext (by change k.1 + 1 = n - 1; rw [hk_val]; omega)] at h0
    exact h0
  have huv1 : R₁.asym u v := (orderOfEquiv_asym b).mpr
    (Fin.lt_def.mpr (by simp only [u, v, b.symm_apply_apply, Fin.val_mk]; omega))
  have hrank : ∀ w : X, w ≠ u → w ≠ v → (b.symm w).1 < n - 2 := fun w hwu hwv => by
    have h1 : (b.symm w).1 ≠ n - 2 := fun h => hwu (b.symm.injective (by simp [u, Fin.ext_iff, h]))
    have h2 : (b.symm w).1 ≠ n - 1 := fun h => hwv (b.symm.injective (by simp [v, Fin.ext_iff, h]))
    have := (b.symm w).isLt; omega
  have hθ_other : ∀ w : X, w ≠ u → w ≠ v → thetaCount w R₁ R₂ = 0 := fun w hwu hwv => by
    have hB : strictlyAboveLeftOnlyFinset w R₁ R₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => by
        rcases mem_strictlyAboveLeftOnlyFinset.mp hz with ⟨_, h1, h2⟩
        exact h2 ((hasym z w).mpr (Or.inr ⟨fun h => hwv h.2, h1⟩))
    have hC : strictlyAboveRightOnlyFinset w R₁ R₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => by
        rcases mem_strictlyAboveRightOnlyFinset.mp hz with ⟨_, h2, h1⟩
        rcases (hasym z w).mp h2 with ⟨_, rfl⟩ | ⟨_, h1'⟩
        · exact hwu rfl
        · exact h1 h1'
    rw [thetaCount_eq, hB, hC]; simp
  have hθ_u : thetaCount u R₁ R₂ = 1 := by
    have hA : notStrictlyAboveBothFinset u R₁ R₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => by
        rcases mem_notStrictlyAboveBothFinset.mp hz with ⟨hzu, h1, h2⟩
        by_cases hzv : z = v
        · exact h2 (hzv ▸ (hasym v u).mpr (Or.inl ⟨rfl, rfl⟩))
        · exact h1 ((orderOfEquiv_asym b).mpr (Fin.lt_def.mpr
            (by simpa [u] using hrank z hzu hzv)))
    have hB : strictlyAboveLeftOnlyFinset u R₁ R₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => by
        rcases mem_strictlyAboveLeftOnlyFinset.mp hz with ⟨_, h1, h2⟩
        exact h2 ((hasym z u).mpr (Or.inr ⟨fun h => huv h.2, h1⟩))
    have hC : strictlyAboveRightOnlyFinset u R₁ R₂ = {v} := by
      ext z; simp only [mem_strictlyAboveRightOnlyFinset, Finset.mem_singleton, hasym]
      exact ⟨fun ⟨_, h, hnot⟩ => h.elim (fun h1 => h1.1) (fun ⟨_, h1⟩ => False.elim (hnot h1)),
        by rintro rfl; exact ⟨huv.symm, Or.inl ⟨rfl, trivial⟩, R₁.asym_asymm huv1⟩⟩
    rw [thetaCount_eq, alphaCount_def, hA, hB, hC]; simp
  have hθ_v : thetaCount v R₁ R₂ = 1 := by
    have hA : notStrictlyAboveBothFinset v R₁ R₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => by
        rcases mem_notStrictlyAboveBothFinset.mp hz with ⟨hzv, h1, _⟩
        by_cases hzu : z = u
        · exact h1 (hzu ▸ huv1)
        · exact h1 ((orderOfEquiv_asym b).mpr (Fin.lt_def.mpr
            (by simpa [v] using lt_trans (hrank z hzu hzv) (by omega))))
    have hC : strictlyAboveRightOnlyFinset v R₁ R₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => by
        rcases mem_strictlyAboveRightOnlyFinset.mp hz with ⟨_, h2, h1⟩
        rcases (hasym z v).mp h2 with ⟨rfl, hvu⟩ | ⟨_, h1'⟩
        · exact huv hvu.symm
        · exact h1 h1'
    have hB : strictlyAboveLeftOnlyFinset v R₁ R₂ = {u} := by
      ext z; simp only [mem_strictlyAboveLeftOnlyFinset, Finset.mem_singleton, hasym]
      exact ⟨fun ⟨_, h1, hnot⟩ => by by_contra hzu; exact hnot (Or.inr ⟨fun h => hzu h.1, h1⟩),
        by rintro rfl; exact ⟨huv, huv1, fun h2 => h2.elim (fun h1 => huv h1.1)
          (fun ⟨hnot, _⟩ => hnot ⟨rfl, trivial⟩)⟩⟩
    rw [thetaCount_eq, alphaCount_def, hA, hB, hC]; simp
  rw [topDiffSemimetric_eq_sum_theta,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (thetaCount w R₁ R₂ : ℝ) * μ.real {w} = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rw [hθ_other w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1]
      simp
  rw [hθ_u, hθ_v, hrest]; simp; rfl

/-- For `|X| ≥ 3` and any non-uniform finite measure `μ`, `D^μ` cannot agree with any
nonnegatively weighted Kendall distance `d_ω` on `𝕃(X)`. -/
theorem prop_3_5_nonuniform_counterexample {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hn : 3 ≤ Fintype.card X)
    (μ : Measure X) [IsFiniteMeasure μ] (hxy : ∃ x y : X, μ.real {x} ≠ μ.real {y}) :
    ∀ ω : Fin (Fintype.card X - 1) → ℝ, (∀ k, 0 ≤ ω k) →
      ¬ (∀ R₁ ∈ linearOrdersSet X, ∀ R₂ ∈ linearOrdersSet X,
          topDiffSemimetric μ R₁ R₂ = weightedKendallDist ω R₁ R₂) := by
  classical
  obtain ⟨x, y, hμ_ne⟩ := hxy; have hxy_ne : x ≠ y := fun h => hμ_ne (by rw [h])
  have ha_ex : ((Finset.univ.erase x).erase y).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr
      ⟨hxy_ne.symm, Finset.mem_univ y⟩), Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]; omega
  obtain ⟨a, ha_mem⟩ := ha_ex
  have hay_ne : a ≠ y := (Finset.mem_erase.mp ha_mem).1
  have hax_ne : a ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).1
  let n := Fintype.card X; let b₀ : Fin n ≃ X := (Fintype.equivFin X).symm
  let b' := b₀.trans (Equiv.swap (b₀ ⟨n - 2, by omega⟩) a)
  let b₁ := b'.trans (Equiv.swap (b' ⟨n - 1, by omega⟩) y)
  have hb'_n2 : b' ⟨n - 2, by omega⟩ = a := Equiv.swap_apply_left _ _
  have hne_n12 : b' ⟨n - 1, by omega⟩ ≠ a :=
    hb'_n2 ▸ b'.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
  have hb1_n2 : b₁ ⟨n - 2, by omega⟩ = a := by
    change Equiv.swap (b' ⟨n - 1, by omega⟩) y (b' ⟨n - 2, by omega⟩) = a
    rw [hb'_n2]; exact Equiv.swap_apply_of_ne_of_ne hne_n12.symm hay_ne
  have hb1_n1 : b₁ ⟨n - 1, by omega⟩ = y := Equiv.swap_apply_left _ _
  let τ : Equiv.Perm X := (Equiv.swap x y).trans (Equiv.swap a x)
  let b₃ : Fin n ≃ X := b₁.trans τ
  have hb3_n2 : b₃ ⟨n - 2, by omega⟩ = x := by
    change τ (b₁ ⟨n - 2, by omega⟩) = x
    rw [hb1_n2]; dsimp [τ]; rw [Equiv.swap_apply_of_ne_of_ne hax_ne hay_ne, Equiv.swap_apply_left]
  have hb3_n1 : b₃ ⟨n - 1, by omega⟩ = a := by
    change τ (b₁ ⟨n - 1, by omega⟩) = a
    rw [hb1_n1]; dsimp [τ]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  let k_last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let R₁ := orderOfEquiv b₁; let R₂ := adjSwapOrder R₁ (orderOfEquiv_isLinearOrder b₁) k_last
  let R₃ := orderOfEquiv b₃; let R₄ := adjSwapOrder R₃ (orderOfEquiv_isLinearOrder b₃) k_last
  have hR1 : R₁ ∈ linearOrdersSet X := mem_linearOrdersSet.mpr (orderOfEquiv_isLinearOrder b₁)
  have hR2 : R₂ ∈ linearOrdersSet X := adjSwapOrder_mem R₁ (orderOfEquiv_isLinearOrder b₁) k_last
  have hR3 : R₃ ∈ linearOrdersSet X := mem_linearOrdersSet.mpr (orderOfEquiv_isLinearOrder b₃)
  have hR4 : R₄ ∈ linearOrdersSet X := adjSwapOrder_mem R₃ (orderOfEquiv_isLinearOrder b₃) k_last
  intro ω _ hagree
  have hw_eq : weightedKendallDist ω R₁ R₂ = weightedKendallDist ω R₃ R₄ := by
    rw [weightedKendallDist_eq_sInf ω hR1 hR2, weightedKendallDist_eq_sInf ω hR3 hR4]
    have hr12 : rankPerm R₂ = adjTransp (Fintype.card X) k_last * rankPerm R₁ :=
      rankPerm_adjSwapOrder R₁ (orderOfEquiv_isLinearOrder b₁) k_last
    have hr34 : rankPerm R₄ = adjTransp (Fintype.card X) k_last * rankPerm R₃ :=
      rankPerm_adjSwapOrder R₃ (orderOfEquiv_isLinearOrder b₃) k_last
    congr 1; ext w; simp only [Set.mem_ofPred_eq]
    simp_rw [hr12, hr34, mul_right_cancel_iff]
  have hD12 := topDiffSemimetric_adjSwapOrder_last μ (by omega) b₁
  have hD34 := topDiffSemimetric_adjSwapOrder_last μ (by omega) b₃
  have hD_eq : topDiffSemimetric μ R₁ R₂ = topDiffSemimetric μ R₃ R₄ := by
    rw [hagree R₁ hR1 R₂ hR2, hagree R₃ hR3 R₄ hR4, hw_eq]
  dsimp only at hD12 hD34; rw [hb1_n2, hb1_n1] at hD12; rw [hb3_n2, hb3_n1] at hD34
  rw [hD12, hD34] at hD_eq; apply hμ_ne; linarith

/-- For `|X| ≥ 3` and finite `μ`, `D^μ` agrees with `d_ω` on `𝕃(X)` for some `ω ≥ 0` if and
only if `μ` is uniform (`μ({x}) = c` for some `c ≥ 0`). -/
theorem prop_3_5_iff_uniform {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hn : 3 ≤ Fintype.card X)
    (μ : Measure X) [IsFiniteMeasure μ] :
    (∃ ω : Fin (Fintype.card X - 1) → ℝ, (∀ k, 0 ≤ ω k) ∧
      ∀ R₁ ∈ linearOrdersSet X, ∀ R₂ ∈ linearOrdersSet X,
        topDiffSemimetric μ R₁ R₂ = weightedKendallDist ω R₁ R₂) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x : X, μ.real {x} = c := by
  refine ⟨fun ⟨ω, hω, hagree⟩ => ?_, fun ⟨c, hc, hμ⟩ => ?_⟩
  · have hunif : ∀ x y : X, μ.real {x} = μ.real {y} := fun x y => by
      by_contra hne; exact prop_3_5_nonuniform_counterexample hn μ ⟨x, y, hne⟩ ω hω hagree
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
    exact ⟨μ.real {x₀}, measureReal_nonneg, fun x => hunif x x₀⟩
  · refine ⟨fun k => c * omegaTop (Fintype.card X) k,
      fun k => mul_nonneg hc (omegaTop_pos k).le, fun R₁ h₁ R₂ h₂ => ?_⟩
    have hscale : topDiffSemimetric μ R₁ R₂ = c * topDiffDist R₁ R₂ := by
      rw [topDiffSemimetric_eq_sum_theta, topDiffDist_def, topDiffSemimetric_eq_sum_theta,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hμ x]; simp [Measure.real]; ring
    rw [hscale, topDiffDist_eq_weightedKendallDist h₁ h₂,
      weightedKendallDist_const_mul hc (fun k => (omegaTop_pos k).le) h₁ h₂]

/-- For `|X| ≥ 3` and finite `μ`, `D^μ` is a metric on `𝕃(X)` agreeing with `d_ω` (`ω ≥ 0`)
on `𝕃(X)` if and only if `μ` is a strictly positive constant multiple of counting measure. -/
theorem prop_3_5_metric_iff_pos_uniform {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (hn : 3 ≤ Fintype.card X)
    (μ : Measure X) [IsFiniteMeasure μ] :
    (IsMetricOn (linearOrdersSet X) (topDiffSemimetric μ) ∧
      ∃ ω : Fin (Fintype.card X - 1) → ℝ, (∀ k, 0 ≤ ω k) ∧
        ∀ R₁ ∈ linearOrdersSet X, ∀ R₂ ∈ linearOrdersSet X,
          topDiffSemimetric μ R₁ R₂ = weightedKendallDist ω R₁ R₂) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : X, μ.real {x} = c := by
  refine ⟨fun ⟨hmet, hrep⟩ => ?_, fun ⟨c, hc_pos, hc_eq⟩ =>
    ⟨topDiffSemimetric_isMetricOn_linearOrders μ (fun x => by rw [hc_eq x]; exact hc_pos),
      (prop_3_5_iff_uniform hn μ).mpr ⟨c, hc_pos.le, hc_eq⟩⟩⟩
  obtain ⟨c, hc_nn, hc_eq⟩ := (prop_3_5_iff_uniform hn μ).mp hrep
  refine ⟨c, lt_of_le_of_ne hc_nn (fun hc0 => ?_), hc_eq⟩
  let b := (Fintype.equivFin X).symm; let R₁ := orderOfEquiv b
  let R₂ := adjSwapOrder R₁ (orderOfEquiv_isLinearOrder b) ⟨0, by omega⟩
  have hne : R₁ ≠ R₂ := fun heq => by
    have hrp := congrArg rankPerm heq; rw [rankPerm_adjSwapOrder] at hrp
    have h1 : (1 : Equiv.Perm (Fin (Fintype.card X))) =
        adjTransp (Fintype.card X) ⟨0, by omega⟩ :=
      mul_right_cancel (b := rankPerm R₁) (by simpa using hrp)
    have h0 := Equiv.Perm.congr_fun h1 ⟨0, by omega⟩
    rw [Equiv.Perm.one_apply, adjTransp_def, Equiv.swap_apply_left] at h0
    have hv := congrArg Fin.val h0; dsimp at hv; omega
  have hzero : topDiffSemimetric μ R₁ R₂ = 0 := by
    rw [topDiffSemimetric_eq_sum_theta]
    exact Finset.sum_eq_zero fun x _ => by rw [hc_eq x, ← hc0, mul_zero]
  exact hne (hmet.eq_of_dist_eq_zero R₁ (mem_linearOrdersSet.mpr (orderOfEquiv_isLinearOrder b))
    R₂ (adjSwapOrder_mem R₁ (orderOfEquiv_isLinearOrder b) ⟨0, by omega⟩) hzero)

end

end Papers.arxiv_2203_04418
