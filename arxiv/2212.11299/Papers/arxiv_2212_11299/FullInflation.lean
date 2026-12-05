module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurens T. Ligthart, David Gross, "The
   inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
   scenario", arXiv:2212.11299 (v2), https://arxiv.org/abs/2212.11299, DOI:
   https://doi.org/10.1063/5.0143792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11299.InflationHierarchy

import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Full Two-Index Quantum Inflation Hierarchy and Sandwich Bounds

This module constructs the full two-index quantum inflation universal $C^*$-algebra
`FullInflationCStar` with independent source-copy permutations `fullPermAut`, establishes the
sandwich bounds `inflationOptVal p n ≤ fullInflationOptVal p n`,
`polarizationOptVal p n ≤ fullInflationOptVal p n`, and
`saPolarizationOptVal p n ≤ fullInflationOptVal p n`, under standard Lean axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. IV.C & Fig. 3 (lines 1157–1160):
  `FullInflationGen`, `FullInflationRel`, `FullInflationCStar`, `fullGenA`, `fullGenB`,
  `fullGenC`, `liftFullInflation`, `fullPermAut`, `diagToFullInflation`,
  `IsFullInflationFeasibleState`, `fullInflationOptVal`,
  `inflationOptVal_le_fullInflationOptVal`, `polarizationOptVal_le_fullInflationOptVal`,
  `saPolarizationOptVal_le_fullInflationOptVal`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace MeasureTheory CStarAlgebra
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace Topology

universe u

/-! ### 2. Full Two-Index Quantum Inflation Hierarchy and Sandwich Bounds -/

section FullQuantumInflation

/-- Formal generator indices for the level-`n` full two-index quantum inflation algebra (Fig. 3,
`wolfe2021quantum`): Alice has 1-index copies `i : Fin n`, Charlie has 1-index copies `j : Fin n`,
and Bob has 2-index copies `(i, j) : Fin n × Fin n` coupling the `i`-th $\sigma_{AB_A}$ source and
the `j`-th $\sigma_{B_C C}$ source. -/
inductive FullInflationGen (X Y Z A B C : Type u) (n : ℕ) : Type u
  | alice (i : Fin n) (x : X) (a : A)
  | bob (i j : Fin n) (y : Y) (b : B)
  | charlie (j : Fin n) (z : Z) (c : C)

section Relations
local notation "FX" => TauCeti.StarPolynomial.X

/-- Defining algebraic $*$-relations for the level-`n` full two-index quantum inflation algebra.
-/
inductive FullInflationRel (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] (n : ℕ) :
    TauCeti.StarPolynomial ℂ (FullInflationGen X Y Z A B C n) →
      TauCeti.StarPolynomial ℂ (FullInflationGen X Y Z A B C n) → Prop
  | star_gen (g : FullInflationGen X Y Z A B C n) :
      FullInflationRel X Y Z A B C n (star (FX g)) (FX g)
  | sum_alice (i : Fin n) (x : X) :
      FullInflationRel X Y Z A B C n (∑ a : A, FX (.alice i x a)) 1
  | sum_bob (i j : Fin n) (y : Y) :
      FullInflationRel X Y Z A B C n (∑ b : B, FX (.bob i j y b)) 1
  | sum_charlie (j : Fin n) (z : Z) :
      FullInflationRel X Y Z A B C n (∑ c : C, FX (.charlie j z c)) 1
  | comm_ab (i : Fin n) (x : X) (a : A) (i' j' : Fin n) (y : Y) (b : B) :
      FullInflationRel X Y Z A B C n
        (FX (.alice i x a) * FX (.bob i' j' y b)) (FX (.bob i' j' y b) * FX (.alice i x a))
  | comm_bc (i j : Fin n) (y : Y) (b : B) (j' : Fin n) (z : Z) (c : C) :
      FullInflationRel X Y Z A B C n
        (FX (.bob i j y b) * FX (.charlie j' z c)) (FX (.charlie j' z c) * FX (.bob i j y b))
  | comm_ca (j : Fin n) (z : Z) (c : C) (i : Fin n) (x : X) (a : A) :
      FullInflationRel X Y Z A B C n
        (FX (.charlie j z c) * FX (.alice i x a)) (FX (.alice i x a) * FX (.charlie j z c))
  | comm_aa {i i' : Fin n} (hii' : i ≠ i') (x₁ x₂ : X) (a₁ a₂ : A) :
      FullInflationRel X Y Z A B C n
        (FX (.alice i x₁ a₁) * FX (.alice i' x₂ a₂))
        (FX (.alice i' x₂ a₂) * FX (.alice i x₁ a₁))
  | comm_cc {j j' : Fin n} (hjj' : j ≠ j') (z₁ z₂ : Z) (c₁ c₂ : C) :
      FullInflationRel X Y Z A B C n
        (FX (.charlie j z₁ c₁) * FX (.charlie j' z₂ c₂))
        (FX (.charlie j' z₂ c₂) * FX (.charlie j z₁ c₁))
  | comm_bb {i i' j j' : Fin n} (hii' : i ≠ i') (hjj' : j ≠ j') (y₁ y₂ : Y) (b₁ b₂ : B) :
      FullInflationRel X Y Z A B C n
        (FX (.bob i j y₁ b₁) * FX (.bob i' j' y₂ b₂))
        (FX (.bob i' j' y₂ b₂) * FX (.bob i j y₁ b₁))

end Relations

/-- Universal unital complex $*$-algebra presented by `FullInflationGen` and `FullInflationRel`.
-/
abbrev AlgFullInflation (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] (n : ℕ) :
    Type u :=
  UniversalStarQuot ℂ (FullInflationGen X Y Z A B C n) (FullInflationRel X Y Z A B C n)

/-- Admissibility condition on a $C^*$-seminorm `p` on `AlgFullInflation`, enforcing `p(g) ≤ 1`
and `p(1 - g) ≤ 1` on every generator `g`. -/
def IsAdmissibleFullInflationSeminorm {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {n : ℕ} (p : CStarSeminorm (AlgFullInflation X Y Z A B C n)) : Prop :=
  ∀ g : FullInflationGen X Y Z A B C n,
    p (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g) ≤ 1 ∧
      p (1 - UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g) ≤ 1

/-- Pointwise characterization of `IsAdmissibleFullInflationSeminorm`. -/
@[simp] theorem isAdmissibleFullInflationSeminorm_iff {X Y Z A B C : Type u} [Fintype A]
    [Fintype B] [Fintype C] {n : ℕ} {p : CStarSeminorm (AlgFullInflation X Y Z A B C n)} :
    IsAdmissibleFullInflationSeminorm p ↔ ∀ g : FullInflationGen X Y Z A B C n,
      p (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g) ≤ 1 ∧
        p (1 - UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g) ≤ 1 := by
  rfl

/-- The family of admissible $C^*$-seminorms on `AlgFullInflation` is pointwise bounded above. -/
theorem bddAbove_admissibleFullInflationSeminorms (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] (n : ℕ) :
    BddAbove {p : CStarSeminorm (AlgFullInflation X Y Z A B C n) |
      IsAdmissibleFullInflationSeminorm p} := by
  rw [CStarSeminorm.bddAbove_iff]; intro z
  obtain ⟨q, rfl⟩ := UniversalStarQuot.mk_surjective (FullInflationRel X Y Z A B C n) z
  suffices ∃ M : ℝ, ∀ p : CStarSeminorm (AlgFullInflation X Y Z A B C n),
      IsAdmissibleFullInflationSeminorm p →
      p (UniversalStarQuot.mk (FullInflationRel X Y Z A B C n) q) ≤ M from
    let ⟨M, hM⟩ := this; ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact hM p hp⟩
  induction q using TauCeti.StarPolynomial.induction with
  | algebraMap r =>
    refine ⟨‖r‖, fun p _ ↦ ?_⟩; rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      p.map_smul_eq_mul]; exact mul_le_of_le_one_right (norm_nonneg r) p.map_one_le_one
  | X g => exact ⟨1, fun p hp ↦ by rw [UniversalStarQuot.mk_X]; exact (hp g).1⟩
  | star_X g =>
    exact ⟨1, fun p hp ↦ by rw [map_star, p.map_star, UniversalStarQuot.mk_X]; exact (hp g).1⟩
  | mul q₁ q₂ ih₁ ih₂ =>
    obtain ⟨M₁, h₁⟩ := ih₁; obtain ⟨M₂, h₂⟩ := ih₂
    exact ⟨max M₁ 0 * max M₂ 0, fun p hp ↦ by
      rw [map_mul]; exact (p.map_mul_le_mul _ _).trans
        (mul_le_mul ((h₁ p hp).trans (le_max_left _ _)) ((h₂ p hp).trans (le_max_left _ _))
          (p.apply_nonneg _) (le_max_right _ _))⟩
  | add q₁ q₂ ih₁ ih₂ =>
    obtain ⟨M₁, h₁⟩ := ih₁; obtain ⟨M₂, h₂⟩ := ih₂
    exact ⟨M₁ + M₂, fun p hp ↦ by
      rw [map_add]; exact (p.map_add_le_add _ _).trans (add_le_add (h₁ p hp) (h₂ p hp))⟩

/-- Maximal admissible $C^*$-seminorm on `AlgFullInflation`. -/
def fullInflationMaxSeminorm (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) : CStarSeminorm (AlgFullInflation X Y Z A B C n) :=
  sSup {p | IsAdmissibleFullInflationSeminorm p}

/-- Definitional formula for `fullInflationMaxSeminorm`. -/
theorem fullInflationMaxSeminorm_def (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) :
    fullInflationMaxSeminorm X Y Z A B C n = sSup {p | IsAdmissibleFullInflationSeminorm p} := by
  rfl

private lemma le_fullInflationMaxSeminorm {X Y Z A B C : Type u} [Fintype A] [Fintype B]
    [Fintype C] {n : ℕ} {p : CStarSeminorm (AlgFullInflation X Y Z A B C n)}
    (hp : IsAdmissibleFullInflationSeminorm p) : p ≤ fullInflationMaxSeminorm X Y Z A B C n :=
  CStarSeminorm.le_csSup (bddAbove_admissibleFullInflationSeminorms X Y Z A B C n) hp

private lemma isAdmissible_fullInflationMaxSeminorm (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] (n : ℕ) :
    IsAdmissibleFullInflationSeminorm (fullInflationMaxSeminorm X Y Z A B C n) := by
  have hs := bddAbove_admissibleFullInflationSeminorms X Y Z A B C n
  have hne : {p : CStarSeminorm (AlgFullInflation X Y Z A B C n) |
      IsAdmissibleFullInflationSeminorm p}.Nonempty :=
    ⟨0, fun _ ↦ ⟨by simp, by simp⟩⟩
  intro g; refine ⟨?_, ?_⟩ <;>
    rw [fullInflationMaxSeminorm_def, CStarSeminorm.sSup_apply_of_nonempty hs hne]
  · exact csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact (hp g).1)
  · exact csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact (hp g).2)

/-- Full two-index level-`n` quantum inflation universal $C^*$-algebra. -/
def FullInflationCStar (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] (n : ℕ) :
    Type u :=
  (fullInflationMaxSeminorm X Y Z A B C n).Completion

/-- Unital complex $C^*$-algebra structure on `FullInflationCStar`. -/
instance instCStarAlgebraFullInflation (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) : CStarAlgebra (FullInflationCStar X Y Z A B C n) :=
  inferInstanceAs (CStarAlgebra (fullInflationMaxSeminorm X Y Z A B C n).Completion)

/-- Spectral partial order on `FullInflationCStar`. -/
instance instPartialOrderFullInflation (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C]
    (n : ℕ) : PartialOrder (FullInflationCStar X Y Z A B C n) :=
  spectralOrder (FullInflationCStar X Y Z A B C n)

/-- Spectral `StarOrderedRing` structure on `FullInflationCStar`. -/
instance instStarOrderedRingFullInflation (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] (n : ℕ) : StarOrderedRing (FullInflationCStar X Y Z A B C n) :=
  spectralOrderedRing (FullInflationCStar X Y Z A B C n)

section FullGeneratorsAndLift
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}

/-- Canonical dense unital $*$-homomorphism from `AlgFullInflation` into `FullInflationCStar`. -/
def toFullInflation : AlgFullInflation X Y Z A B C n →⋆ₐ[ℂ] FullInflationCStar X Y Z A B C n :=
  (fullInflationMaxSeminorm X Y Z A B C n).toCompletionAlgHom

/-- Alice's copy-`i` generator $A_{a|x}^{(i)}$ in `FullInflationCStar`. -/
def fullGenA (i : Fin n) (x : X) (a : A) : FullInflationCStar X Y Z A B C n :=
  toFullInflation (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) (.alice i x a))

/-- Bob's two-index generator $B_{b|y}^{(i, j)}$ in `FullInflationCStar`. -/
def fullGenB (i j : Fin n) (y : Y) (b : B) : FullInflationCStar X Y Z A B C n :=
  toFullInflation (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) (.bob i j y b))

/-- Charlie's copy-`j` generator $C_{c|z}^{(j)}$ in `FullInflationCStar`. -/
def fullGenC (j : Fin n) (z : Z) (c : C) : FullInflationCStar X Y Z A B C n :=
  toFullInflation (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) (.charlie j z c))

private lemma nonneg_of_sa_norm_one_sub {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {u : E} (hu : IsSelfAdjoint u) (h : ‖1 - u‖ ≤ 1) : 0 ≤ u := by
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) u hu]; intro r hr
  have hcfc : cfc (fun t : ℝ ↦ (1 : ℝ) - t) u = 1 - u := by
    rw [cfc_sub .., cfc_const .., cfc_id' ℝ u]; simp
  have hle := (norm_apply_le_norm_cfc (fun t : ℝ ↦ (1 : ℝ) - t) u hr).trans (hcfc.symm ▸ h)
  rw [Real.norm_eq_abs, abs_le] at hle; linarith

private lemma norm_bounds_of_Icc {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    {e : E} (he₀ : 0 ≤ e) (he₁ : e ≤ 1) : ‖e‖ ≤ 1 ∧ ‖1 - e‖ ≤ 1 :=
  ⟨(mem_Icc_iff_norm_le_one.mp ⟨he₀, he₁⟩).2,
    (mem_Icc_iff_norm_le_one.mp ⟨sub_nonneg.mpr he₁, sub_le_self 1 he₀⟩).2⟩

private lemma star_and_bounds_fullGen (g : FullInflationGen X Y Z A B C n) :
    IsSelfAdjoint (toFullInflation (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g)) ∧
      0 ≤ toFullInflation (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g) ∧
      toFullInflation (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g) ≤ 1 := by
  let u := toFullInflation (UniversalStarQuot.gen (FullInflationRel X Y Z A B C n) g)
  have hu : IsSelfAdjoint u := by
    simpa [IsSelfAdjoint, u, map_star] using
      congrArg toFullInflation
        (UniversalStarQuot.mk_rel (R := ℂ) (FullInflationRel.star_gen g))
  have hadm := isAdmissible_fullInflationMaxSeminorm X Y Z A B C n g
  have h₀ : ‖u‖ ≤ 1 := by
    change ‖(fullInflationMaxSeminorm X Y Z A B C n).toCompletionAlgHom _‖ ≤ 1
    rw [CStarSeminorm.norm_toCompletionAlgHom]; exact hadm.1
  have h₁ : ‖1 - u‖ ≤ 1 := by
    change ‖1 - (fullInflationMaxSeminorm X Y Z A B C n).toCompletionAlgHom _‖ ≤ 1
    rw [← map_one (fullInflationMaxSeminorm X Y Z A B C n).toCompletionAlgHom, ← map_sub,
      CStarSeminorm.norm_toCompletionAlgHom]; exact hadm.2
  exact ⟨hu, nonneg_of_sa_norm_one_sub hu h₁, sub_nonneg.mp <|
    nonneg_of_sa_norm_one_sub ((IsSelfAdjoint.one _).sub hu) (by simpa using h₀)⟩

/-- Positivity `0 ≤ fullGenA i x a`. -/
theorem fullGenA_nonneg (i : Fin n) (x : X) (a : A) :
    0 ≤ (fullGenA i x a : FullInflationCStar X Y Z A B C n) :=
  (star_and_bounds_fullGen (.alice i x a)).2.1

/-- Positivity `0 ≤ fullGenB i j y b`. -/
theorem fullGenB_nonneg (i j : Fin n) (y : Y) (b : B) :
    0 ≤ (fullGenB i j y b : FullInflationCStar X Y Z A B C n) :=
  (star_and_bounds_fullGen (.bob i j y b)).2.1

/-- Positivity `0 ≤ fullGenC j z c`. -/
theorem fullGenC_nonneg (j : Fin n) (z : Z) (c : C) :
    0 ≤ (fullGenC j z c : FullInflationCStar X Y Z A B C n) :=
  (star_and_bounds_fullGen (.charlie j z c)).2.1

/-- POVM normalization of `fullGenA i x`. -/
@[simp] theorem sum_fullGenA (i : Fin n) (x : X) :
    (∑ a : A, (fullGenA i x a : FullInflationCStar X Y Z A B C n)) = 1 := by
  simpa [fullGenA, map_sum] using congrArg toFullInflation
    (UniversalStarQuot.mk_rel (R := ℂ) (FullInflationRel.sum_alice i x))

/-- POVM normalization of `fullGenB i j y`. -/
@[simp] theorem sum_fullGenB (i j : Fin n) (y : Y) :
    (∑ b : B, (fullGenB i j y b : FullInflationCStar X Y Z A B C n)) = 1 := by
  simpa [fullGenB, map_sum] using congrArg toFullInflation
    (UniversalStarQuot.mk_rel (R := ℂ) (FullInflationRel.sum_bob i j y))

/-- POVM normalization of `fullGenC j z`. -/
@[simp] theorem sum_fullGenC (j : Fin n) (z : Z) :
    (∑ c : C, (fullGenC j z c : FullInflationCStar X Y Z A B C n)) = 1 := by
  simpa [fullGenC, map_sum] using congrArg toFullInflation
    (UniversalStarQuot.mk_rel (R := ℂ) (FullInflationRel.sum_charlie j z))

/-- Inter-party commutation `fullGenA` with `fullGenB`. -/
theorem commute_fullGenA_fullGenB (i : Fin n) (x : X) (a : A) (i' j' : Fin n) (y : Y) (b : B) :
    Commute (fullGenA i x a : FullInflationCStar X Y Z A B C n) (fullGenB i' j' y b) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ)
    (FullInflationRel.comm_ab (Z := Z) (C := C) i x a i' j' y b)
  rw [Commute, SemiconjBy, fullGenA, fullGenB, ← map_mul, ← map_mul]
  exact congrArg toFullInflation (by simpa [map_mul] using h)

/-- Inter-party commutation `fullGenB` with `fullGenC`. -/
theorem commute_fullGenB_fullGenC (i j : Fin n) (y : Y) (b : B) (j' : Fin n) (z : Z) (c : C) :
    Commute (fullGenB i j y b : FullInflationCStar X Y Z A B C n) (fullGenC j' z c) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ)
    (FullInflationRel.comm_bc (X := X) (A := A) i j y b j' z c)
  rw [Commute, SemiconjBy, fullGenB, fullGenC, ← map_mul, ← map_mul]
  exact congrArg toFullInflation (by simpa [map_mul] using h)

/-- Inter-party commutation `fullGenC` with `fullGenA`. -/
theorem commute_fullGenC_fullGenA (j : Fin n) (z : Z) (c : C) (i : Fin n) (x : X) (a : A) :
    Commute (fullGenC j z c : FullInflationCStar X Y Z A B C n) (fullGenA i x a) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ)
    (FullInflationRel.comm_ca (Y := Y) (B := B) j z c i x a)
  rw [Commute, SemiconjBy, fullGenC, fullGenA, ← map_mul, ← map_mul]
  exact congrArg toFullInflation (by simpa [map_mul] using h)

/-- Intra-party commutation of distinct copies of `fullGenA`. -/
theorem commute_fullGenA_fullGenA {i i' : Fin n} (hii' : i ≠ i') (x₁ x₂ : X) (a₁ a₂ : A) :
    Commute (fullGenA i x₁ a₁ : FullInflationCStar X Y Z A B C n) (fullGenA i' x₂ a₂) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ)
    (FullInflationRel.comm_aa (Y := Y) (Z := Z) (B := B) (C := C) hii' x₁ x₂ a₁ a₂)
  rw [Commute, SemiconjBy, fullGenA, fullGenA, ← map_mul, ← map_mul]
  exact congrArg toFullInflation (by simpa [map_mul] using h)

/-- Intra-party commutation of distinct copies of `fullGenC`. -/
theorem commute_fullGenC_fullGenC {j j' : Fin n} (hjj' : j ≠ j') (z₁ z₂ : Z) (c₁ c₂ : C) :
    Commute (fullGenC j z₁ c₁ : FullInflationCStar X Y Z A B C n) (fullGenC j' z₂ c₂) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ)
    (FullInflationRel.comm_cc (X := X) (Y := Y) (A := A) (B := B) hjj' z₁ z₂ c₁ c₂)
  rw [Commute, SemiconjBy, fullGenC, fullGenC, ← map_mul, ← map_mul]
  exact congrArg toFullInflation (by simpa [map_mul] using h)

/-- Intra-party commutation of disjoint-index copies of `fullGenB`. -/
theorem commute_fullGenB_fullGenB {i i' j j' : Fin n} (hii' : i ≠ i') (hjj' : j ≠ j')
    (y₁ y₂ : Y) (b₁ b₂ : B) :
    Commute (fullGenB i j y₁ b₁ : FullInflationCStar X Y Z A B C n) (fullGenB i' j' y₂ b₂) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ)
    (FullInflationRel.comm_bb (X := X) (Z := Z) (A := A) (C := C) hii' hjj' y₁ y₂ b₁ b₂)
  rw [Commute, SemiconjBy, fullGenB, fullGenB, ← map_mul, ← map_mul]
  exact congrArg toFullInflation (by simpa [map_mul] using h)

/-- Unital $*$-homomorphisms out of `FullInflationCStar` are uniquely determined by their values
on `fullGenA`, `fullGenB`, and `fullGenC`. -/
theorem fullInflation_hom_ext {E : Type*} [CStarAlgebra E]
    {φ ψ : FullInflationCStar X Y Z A B C n →⋆ₐ[ℂ] E}
    (hA : ∀ i x a, φ (fullGenA i x a) = ψ (fullGenA i x a))
    (hB : ∀ i j y b, φ (fullGenB i j y b) = ψ (fullGenB i j y b))
    (hC : ∀ j z c, φ (fullGenC j z c) = ψ (fullGenC j z c)) : φ = ψ :=
  CStarSeminorm.unitalStarAlgHom_ext (p := fullInflationMaxSeminorm X Y Z A B C n) <|
    UniversalStarQuot.hom_ext fun g ↦ by
      cases g with
      | alice i x a => exact hA i x a
      | bob i j y b => exact hB i j y b
      | charlie j z c => exact hC j z c

section LiftAPI
variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
  (EA : Fin n → X → A → E) (EB : Fin n → Fin n → Y → B → E) (EC : Fin n → Z → C → E)
  (hEA_nn : ∀ i x a, 0 ≤ EA i x a) (hEA_sum : ∀ i x, ∑ a : A, EA i x a = 1)
  (hEB_nn : ∀ i j y b, 0 ≤ EB i j y b) (hEB_sum : ∀ i j y, ∑ b : B, EB i j y b = 1)
  (hEC_nn : ∀ j z c, 0 ≤ EC j z c) (hEC_sum : ∀ j z, ∑ c : C, EC j z c = 1)
  (hAB : ∀ i x a i' j' y b, Commute (EA i x a) (EB i' j' y b))
  (hBC : ∀ i j y b j' z c, Commute (EB i j y b) (EC j' z c))
  (hCA : ∀ j z c i x a, Commute (EC j z c) (EA i x a))
  (hAA : ∀ (i i' : Fin n), i ≠ i' → ∀ x₁ x₂ a₁ a₂, Commute (EA i x₁ a₁) (EA i' x₂ a₂))
  (hCC : ∀ (j j' : Fin n), j ≠ j' → ∀ z₁ z₂ c₁ c₂, Commute (EC j z₁ c₁) (EC j' z₂ c₂))
  (hBB : ∀ (i i' j j' : Fin n), i ≠ i' → j ≠ j' →
    ∀ y₁ y₂ b₁ b₂, Commute (EB i j y₁ b₁) (EB i' j' y₂ b₂))

private def algLiftFullInflation : AlgFullInflation X Y Z A B C n →⋆ₐ[ℂ] E :=
  UniversalStarQuot.liftEquiv ⟨fun g ↦ match g with
    | .alice i x a => EA i x a
    | .bob i j y b => EB i j y b
    | .charlie j z c => EC j z c, fun _ _ hrel ↦ by
    cases hrel with
    | star_gen g => cases g with
      | alice i x a => simpa using (IsSelfAdjoint.of_nonneg (hEA_nn i x a)).star_eq
      | bob i j y b => simpa using (IsSelfAdjoint.of_nonneg (hEB_nn i j y b)).star_eq
      | charlie j z c => simpa using (IsSelfAdjoint.of_nonneg (hEC_nn j z c)).star_eq
    | sum_alice i x => simpa [map_sum] using hEA_sum i x
    | sum_bob i j y => simpa [map_sum] using hEB_sum i j y
    | sum_charlie j z => simpa [map_sum] using hEC_sum j z
    | comm_ab i x a i' j' y b => simpa using (hAB i x a i' j' y b).eq
    | comm_bc i j y b j' z c => simpa using (hBC i j y b j' z c).eq
    | comm_ca j z c i x a => simpa using (hCA j z c i x a).eq
    | comm_aa hii' x₁ x₂ a₁ a₂ => simpa using (hAA _ _ hii' x₁ x₂ a₁ a₂).eq
    | comm_cc hjj' z₁ z₂ c₁ c₂ => simpa using (hCC _ _ hjj' z₁ z₂ c₁ c₂).eq
    | comm_bb hii' hjj' y₁ y₂ b₁ b₂ => simpa using (hBB _ _ _ _ hii' hjj' y₁ y₂ b₁ b₂).eq⟩

private lemma norm_algLiftFullInflation_le (z : AlgFullInflation X Y Z A B C n) :
    ‖algLiftFullInflation EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum
        hAB hBC hCA hAA hCC hBB z‖ ≤
      fullInflationMaxSeminorm X Y Z A B C n z := by
  let f := algLiftFullInflation EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum
    hAB hBC hCA hAA hCC hBB
  refine le_fullInflationMaxSeminorm (p := CStarSeminorm.ofStarHom f) (fun g ↦ ?_) z
  simp only [CStarSeminorm.ofStarHom_apply, map_sub, map_one]; cases g with
  | alice i x a =>
    simpa [f, algLiftFullInflation] using norm_bounds_of_Icc (hEA_nn i x a)
      (hEA_sum i x ▸ Finset.single_le_sum (fun a' _ ↦ hEA_nn i x a') (Finset.mem_univ a))
  | bob i j y b =>
    simpa [f, algLiftFullInflation] using norm_bounds_of_Icc (hEB_nn i j y b)
      (hEB_sum i j y ▸ Finset.single_le_sum (fun b' _ ↦ hEB_nn i j y b') (Finset.mem_univ b))
  | charlie j z c =>
    simpa [f, algLiftFullInflation] using norm_bounds_of_Icc (hEC_nn j z c)
      (hEC_sum j z ▸ Finset.single_le_sum (fun c' _ ↦ hEC_nn j z c') (Finset.mem_univ c))

/-- Universal $C^*$-algebra lifting homomorphism out of `FullInflationCStar`. -/
def liftFullInflation : FullInflationCStar X Y Z A B C n →⋆ₐ[ℂ] E :=
  (fullInflationMaxSeminorm X Y Z A B C n).lift
    (algLiftFullInflation EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum
      hAB hBC hCA hAA hCC hBB)
    (norm_algLiftFullInflation_le EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum
      hAB hBC hCA hAA hCC hBB)

/-- `liftFullInflation` maps `fullGenA i x a` to `EA i x a`. -/
@[simp] theorem liftFullInflation_fullGenA (i : Fin n) (x : X) (a : A) :
    liftFullInflation EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum
        hAB hBC hCA hAA hCC hBB (fullGenA i x a) = EA i x a :=
  ((fullInflationMaxSeminorm X Y Z A B C n).lift_toCompletionAlgHom ..).trans
    (UniversalStarQuot.liftEquiv_gen _ (FullInflationGen.alice i x a))

/-- `liftFullInflation` maps `fullGenB i j y b` to `EB i j y b`. -/
@[simp] theorem liftFullInflation_fullGenB (i j : Fin n) (y : Y) (b : B) :
    liftFullInflation EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum
        hAB hBC hCA hAA hCC hBB (fullGenB i j y b) = EB i j y b :=
  ((fullInflationMaxSeminorm X Y Z A B C n).lift_toCompletionAlgHom ..).trans
    (UniversalStarQuot.liftEquiv_gen _ (FullInflationGen.bob i j y b))

/-- `liftFullInflation` maps `fullGenC j z c` to `EC j z c`. -/
@[simp] theorem liftFullInflation_fullGenC (j : Fin n) (z : Z) (c : C) :
    liftFullInflation EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum
        hAB hBC hCA hAA hCC hBB (fullGenC j z c) = EC j z c :=
  ((fullInflationMaxSeminorm X Y Z A B C n).lift_toCompletionAlgHom ..).trans
    (UniversalStarQuot.liftEquiv_gen _ (FullInflationGen.charlie j z c))

end LiftAPI

private def fullPermHom (π₁ π₂ : Equiv.Perm (Fin n)) :
    FullInflationCStar X Y Z A B C n →⋆ₐ[ℂ] FullInflationCStar X Y Z A B C n :=
  liftFullInflation
    (fun i x a ↦ fullGenA (π₁ i) x a)
    (fun i j y b ↦ fullGenB (π₁ i) (π₂ j) y b)
    (fun j z c ↦ fullGenC (π₂ j) z c)
    (fun i x a ↦ fullGenA_nonneg (π₁ i) x a)
    (fun i x ↦ sum_fullGenA (π₁ i) x)
    (fun i j y b ↦ fullGenB_nonneg (π₁ i) (π₂ j) y b)
    (fun i j y ↦ sum_fullGenB (π₁ i) (π₂ j) y)
    (fun j z c ↦ fullGenC_nonneg (π₂ j) z c)
    (fun j z ↦ sum_fullGenC (π₂ j) z)
    (fun i x a i' j' y b ↦ commute_fullGenA_fullGenB (π₁ i) x a (π₁ i') (π₂ j') y b)
    (fun i j y b j' z c ↦ commute_fullGenB_fullGenC (π₁ i) (π₂ j) y b (π₂ j') z c)
    (fun j z c i x a ↦ commute_fullGenC_fullGenA (π₂ j) z c (π₁ i) x a)
    (fun _ _ hii' ↦ commute_fullGenA_fullGenA (π₁.injective.ne hii'))
    (fun _ _ hjj' ↦ commute_fullGenC_fullGenC (π₂.injective.ne hjj'))
    (fun _ _ _ _ hii' hjj' ↦
      commute_fullGenB_fullGenB (π₁.injective.ne hii') (π₂.injective.ne hjj'))

/-- Independent source-copy permutation $*$-automorphism on `FullInflationCStar`: `π₁` permutes
the $\sigma_{AB_A}$ copies (affecting `fullGenA i` and the first index of `fullGenB i j`) while
`π₂` independently permutes the $\sigma_{B_C C}$ copies (affecting `fullGenC j` and the second
index of `fullGenB i j`). -/
def fullPermAut (π₁ π₂ : Equiv.Perm (Fin n)) :
    FullInflationCStar X Y Z A B C n ≃⋆ₐ[ℂ] FullInflationCStar X Y Z A B C n :=
  StarAlgEquiv.ofStarAlgHom (fullPermHom π₁ π₂) (fullPermHom π₁⁻¹ π₂⁻¹)
    (fullInflation_hom_ext (fun _ _ _ ↦ by simp [fullPermHom])
      (fun _ _ _ _ ↦ by simp [fullPermHom]) (fun _ _ _ ↦ by simp [fullPermHom]))
    (fullInflation_hom_ext (fun _ _ _ ↦ by simp [fullPermHom])
      (fun _ _ _ _ ↦ by simp [fullPermHom]) (fun _ _ _ ↦ by simp [fullPermHom]))

/-- Action of `fullPermAut` on `fullGenA`. -/
@[simp] theorem fullPermAut_fullGenA (π₁ π₂ : Equiv.Perm (Fin n)) (i : Fin n) (x : X) (a : A) :
    fullPermAut (Y := Y) (Z := Z) (B := B) (C := C) π₁ π₂ (fullGenA i x a) =
      fullGenA (π₁ i) x a := by
  change fullPermHom π₁ π₂ (fullGenA i x a) = _; simp [fullPermHom]

/-- Action of `fullPermAut` on `fullGenB`. -/
@[simp] theorem fullPermAut_fullGenB (π₁ π₂ : Equiv.Perm (Fin n)) (i j : Fin n) (y : Y) (b : B) :
    fullPermAut (X := X) (Z := Z) (A := A) (C := C) π₁ π₂ (fullGenB i j y b) =
      fullGenB (π₁ i) (π₂ j) y b := by
  change fullPermHom π₁ π₂ (fullGenB i j y b) = _; simp [fullPermHom]

/-- Action of `fullPermAut` on `fullGenC`. -/
@[simp] theorem fullPermAut_fullGenC (π₁ π₂ : Equiv.Perm (Fin n)) (j : Fin n) (z : Z) (c : C) :
    fullPermAut (X := X) (Y := Y) (A := A) (B := B) π₁ π₂ (fullGenC j z c) =
      fullGenC (π₂ j) z c := by
  change fullPermHom π₁ π₂ (fullGenC j z c) = _; simp [fullPermHom]

/-- Embedding of the `i`-th diagonal copy of `UniversalBilocalCStar` into `FullInflationCStar`. -/
def copyToFullInflation (n : ℕ) (i : Fin n) :
    UniversalBilocalCStar X Y Z A B C →⋆ₐ[ℂ] FullInflationCStar X Y Z A B C n :=
  liftUniversalBilocal (fullGenA i) (fullGenB i i) (fullGenC i)
    (fullGenA_nonneg i) (sum_fullGenA i)
    (fullGenB_nonneg i i) (sum_fullGenB i i)
    (fullGenC_nonneg i) (sum_fullGenC i)
    (fun x a y b ↦ commute_fullGenA_fullGenB i x a i i y b)
    (fun y b z c ↦ commute_fullGenB_fullGenC i i y b i z c)
    (fun z c x a ↦ commute_fullGenC_fullGenA i z c i x a)

/-- Image of `genA x a` under `copyToFullInflation`. -/
@[simp] theorem copyToFullInflation_genA (n : ℕ) (i : Fin n) (x : X) (a : A) :
    copyToFullInflation n i (genA (Y := Y) (Z := Z) (B := B) (C := C) x a) =
      fullGenA i x a := by simp [copyToFullInflation]

/-- Image of `genB y b` under `copyToFullInflation`. -/
@[simp] theorem copyToFullInflation_genB (n : ℕ) (i : Fin n) (y : Y) (b : B) :
    copyToFullInflation n i (genB (X := X) (Z := Z) (A := A) (C := C) y b) =
      fullGenB i i y b := by simp [copyToFullInflation]

/-- Image of `genC z c` under `copyToFullInflation`. -/
@[simp] theorem copyToFullInflation_genC (n : ℕ) (i : Fin n) (z : Z) (c : C) :
    copyToFullInflation n i (genC (X := X) (Y := Y) (A := A) (B := B) z c) =
      fullGenC i z c := by simp [copyToFullInflation]

private lemma commute_list_prod_map {E ι : Type*} [Monoid E] {u : E} (g : ι → E)
    (hg : ∀ p, Commute u (g p)) (l : List ι) : Commute u (l.map g).prod := by
  induction l with
  | nil => simp [Commute.one_right]
  | cons p l ih => simp only [List.map_cons, List.prod_cons]; exact (hg p).mul_right ih

private lemma commute_copyToFullInflation_of_gens {n : ℕ} (j : Fin n)
    (u₀ : FullInflationCStar X Y Z A B C n)
    (hA : ∀ x a, Commute u₀ (fullGenA j x a))
    (hB : ∀ y b, Commute u₀ (fullGenB j j y b))
    (hC : ∀ z c, Commute u₀ (fullGenC j z c))
    (v : UniversalBilocalCStar X Y Z A B C) :
    Commute u₀ (copyToFullInflation n j v) := by
  let D := UniversalBilocalCStar X Y Z A B C
  let f := copyToFullInflation (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n j
  have hcl : IsClosed {w : D | u₀ * f w = f w * u₀} :=
    isClosed_eq (continuous_const.mul (StarAlgebra.continuous_starHom f))
      ((StarAlgebra.continuous_starHom f).mul continuous_const)
  let M : Submodule ℂ D :=
    { carrier := {w : D | Commute u₀ (f w)}
      zero_mem' := by simp [Commute.zero_right]
      add_mem' h₁ h₂ := by rw [Set.mem_ofPred_eq, map_add]; exact h₁.add_right h₂
      smul_mem' c {w} hw := by rw [Set.mem_ofPred_eq, map_smul]; exact hw.smul_right c }
  have hsub : (Submodule.span ℂ {u : D |
      ∃ (lA : List (X × A)) (lB : List (Y × B)) (lC : List (Z × C)),
        u = aliceWord lA * bobWord lB * charlieWord lC} : Set D) ⊆ (M : Set D) := by
    refine Submodule.span_le (p := M).mpr ?_
    rintro _ ⟨lA, lB, lC, rfl⟩
    change Commute u₀ (f (aliceWord lA * bobWord lB * charlieWord lC))
    rw [map_mul, map_mul]
    have hcA : Commute u₀ (f (aliceWord lA)) := by
      rw [aliceWord_apply, map_list_prod, List.map_map]
      exact commute_list_prod_map _ (fun p ↦ by simpa [f] using hA p.1 p.2) lA
    have hcB : Commute u₀ (f (bobWord lB)) := by
      rw [bobWord_apply, map_list_prod, List.map_map]
      exact commute_list_prod_map _ (fun p ↦ by simpa [f] using hB p.1 p.2) lB
    have hcC : Commute u₀ (f (charlieWord lC)) := by
      rw [charlieWord_apply, map_list_prod, List.map_map]
      exact commute_list_prod_map _ (fun p ↦ by simpa [f] using hC p.1 p.2) lC
    exact (hcA.mul_right hcB).mul_right hcC
  exact closure_minimal hsub hcl (dense_span_word_triples v)

private lemma commute_copyToFullInflation {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u v : UniversalBilocalCStar X Y Z A B C) :
    Commute (copyToFullInflation n i u) (copyToFullInflation n j v) := by
  have hgenA (x : X) (a : A) : Commute (fullGenA i x a) (copyToFullInflation n j v) :=
    commute_copyToFullInflation_of_gens j (fullGenA i x a)
      (fun x' a' ↦ commute_fullGenA_fullGenA hij x x' a a')
      (fun y' b' ↦ commute_fullGenA_fullGenB i x a j j y' b')
      (fun z' c' ↦ (commute_fullGenC_fullGenA j z' c' i x a).symm) v
  have hgenB (y : Y) (b : B) : Commute (fullGenB i i y b) (copyToFullInflation n j v) :=
    commute_copyToFullInflation_of_gens j (fullGenB i i y b)
      (fun x' a' ↦ (commute_fullGenA_fullGenB j x' a' i i y b).symm)
      (fun y' b' ↦ commute_fullGenB_fullGenB hij hij y y' b b')
      (fun z' c' ↦ commute_fullGenB_fullGenC i i y b j z' c') v
  have hgenC (z : Z) (c : C) : Commute (fullGenC i z c) (copyToFullInflation n j v) :=
    commute_copyToFullInflation_of_gens j (fullGenC i z c)
      (fun x' a' ↦ commute_fullGenC_fullGenA i z c j x' a')
      (fun y' b' ↦ (commute_fullGenB_fullGenC j j y' b' i z c).symm)
      (fun z' c' ↦ commute_fullGenC_fullGenC hij z z' c c') v
  exact (commute_copyToFullInflation_of_gens i (copyToFullInflation n j v)
    (fun x a ↦ (hgenA x a).symm) (fun y b ↦ (hgenB y b).symm)
    (fun z c ↦ (hgenC z c).symm) u).symm

/-- Canonical diagonal $*$-homomorphism `MaxTensorPow (UniversalBilocalCStar ...) n →⋆ₐ[ℂ]
FullInflationCStar ... n`, embedding each single-index copy `i` into `fullGenA i`, `fullGenB i i`,
and `fullGenC i`. -/
def diagToFullInflation (n : ℕ) :
    MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n →⋆ₐ[ℂ]
      FullInflationCStar X Y Z A B C n :=
  liftMaxTensor (copyToFullInflation n) fun _ _ hij ↦ commute_copyToFullInflation hij

/-- Action of `diagToFullInflation` on `includeCopy i u`. -/
@[simp] theorem diagToFullInflation_includeCopy (n : ℕ) (i : Fin n)
    (u : UniversalBilocalCStar X Y Z A B C) :
    diagToFullInflation n (includeCopy i u) = copyToFullInflation n i u :=
  liftMaxTensor_includeCopy _ _ i u

/-- Diagonal copy-permutation intertwining: `diagToFullInflation` intertwines `permAut π` with
`fullPermAut π π`. -/
theorem diagToFullInflation_permAut (n : ℕ) (π : Equiv.Perm (Fin n))
    (x : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n) :
    diagToFullInflation n (permAut π x) = fullPermAut π π (diagToFullInflation n x) := by
  refine DFunLike.congr_fun (maxTensor_hom_ext
    (φ := (diagToFullInflation (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)
      n).comp (permAut π).toStarAlgHom)
    (ψ := (fullPermAut π π).toStarAlgHom.comp (diagToFullInflation n)) fun i d ↦ ?_) x
  change diagToFullInflation n (permAut π (includeCopy i d)) =
    fullPermAut π π (diagToFullInflation n (includeCopy i d))
  rw [permAut_includeCopy, diagToFullInflation_includeCopy, diagToFullInflation_includeCopy]
  refine DFunLike.congr_fun (universalBilocal_hom_ext
    (φ := copyToFullInflation (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n (π i))
    (ψ := (fullPermAut π π).toStarAlgHom.comp (copyToFullInflation n i))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)) d

private lemma eq_on_closure_span_starHom {E₁ E₂ : Type*} [CStarAlgebra E₁] [CStarAlgebra E₂]
    (Φ Ψ : E₁ →⋆ₐ[ℂ] E₂) {W : Set E₁} (hW : ∀ w ∈ W, Φ w = Ψ w) {x : E₁}
    (hx : x ∈ closure (Submodule.span ℂ W : Set E₁)) : Φ x = Ψ x :=
  closure_minimal (Submodule.span_le (p := LinearMap.eqLocus Φ.toLinearMap Ψ.toLinearMap).mpr hW)
    (isClosed_eq (StarAlgebra.continuous_starHom Φ) (StarAlgebra.continuous_starHom Ψ)) hx

private lemma fullPermAut_one_left_aliceSubalgebraPow (n : ℕ) (π : Equiv.Perm (Fin n))
    {a : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n} (ha : a ∈ aliceSubalgebraPow n) :
    fullPermAut 1 π (diagToFullInflation n a) = diagToFullInflation n a := by
  let D := UniversalBilocalCStar X Y Z A B C
  have ha' : a ∈ closure (Submodule.span ℂ
      (Set.range (aliceWordPow n : List (Fin n × X × A) → MaxTensorPow D n)) :
        Set (MaxTensorPow D n)) := by
    change a ∈ (aliceSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
      Set (MaxTensorPow D n)) at ha
    rwa [closure_span_range_aliceWordPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n]
  refine eq_on_closure_span_starHom
    ((fullPermAut 1 π).toStarAlgHom.comp (diagToFullInflation n)) (diagToFullInflation n)
    (fun _ hw ↦ ?_) ha'
  rcases hw with ⟨l, rfl⟩
  induction l with
  | nil => simp [aliceWordPow_apply, map_one]
  | cons t l ih =>
    rw [aliceWordPow_apply, List.map_cons, List.prod_cons, ← aliceWordPow_apply, map_mul,
      map_mul, ih]
    change fullPermAut 1 π (diagToFullInflation n (includeCopy t.1 (genA t.2.1 t.2.2))) * _ =
      diagToFullInflation n (includeCopy t.1 (genA t.2.1 t.2.2)) * _
    simp

private lemma fullPermAut_one_left_charlieSubalgebraPow (n : ℕ) (π : Equiv.Perm (Fin n))
    {c : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n} (hc : c ∈ charlieSubalgebraPow n) :
    diagToFullInflation n (permAut π c) = fullPermAut 1 π (diagToFullInflation n c) := by
  let D := UniversalBilocalCStar X Y Z A B C
  have hc' : c ∈ closure (Submodule.span ℂ
      (Set.range (charlieWordPow n : List (Fin n × Z × C) → MaxTensorPow D n)) :
        Set (MaxTensorPow D n)) := by
    change c ∈ (charlieSubalgebraPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n :
      Set (MaxTensorPow D n)) at hc
    rwa [closure_span_range_charlieWordPow (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n]
  refine eq_on_closure_span_starHom
    ((diagToFullInflation n).comp (permAut π).toStarAlgHom)
    ((fullPermAut 1 π).toStarAlgHom.comp (diagToFullInflation n))
    (fun _ hw ↦ ?_) hc'
  rcases hw with ⟨l, rfl⟩
  induction l with
  | nil => simp [charlieWordPow_apply, map_one]
  | cons t l ih =>
    rw [charlieWordPow_apply, List.map_cons, List.prod_cons, ← charlieWordPow_apply, map_mul,
      map_mul, ih]
    change diagToFullInflation n (permAut π (includeCopy t.1 (genC t.2.1 t.2.2))) * _ =
      fullPermAut 1 π (diagToFullInflation n (includeCopy t.1 (genC t.2.1 t.2.2))) * _
    simp

/-- For `a ∈ aliceSubalgebraPow n` and `c ∈ charlieSubalgebraPow n`, `diagToFullInflation n`
intertwines `a * permAut π c` with `fullPermAut 1 π (diagToFullInflation n (a * c))`. -/
theorem diagToFullInflation_alice_mul_permAut_charlie (n : ℕ) (π : Equiv.Perm (Fin n))
    {a c : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n}
    (ha : a ∈ aliceSubalgebraPow n) (hc : c ∈ charlieSubalgebraPow n) :
    diagToFullInflation n (a * permAut π c) =
      fullPermAut 1 π (diagToFullInflation n (a * c)) := by
  rw [map_mul, map_mul, map_mul, fullPermAut_one_left_aliceSubalgebraPow n π ha,
    fullPermAut_one_left_charlieSubalgebraPow n π hc]

/-- Level-`n` feasible state for the full two-index quantum inflation hierarchy: a state on
`FullInflationCStar X Y Z A B C n` invariant under all independent source-copy permutations
`fullPermAut π₁ π₂`. -/
def IsFullInflationFeasibleState (n : ℕ)
    (ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n)) : Prop :=
  ρ ∈ TauCeti.stateSpace (FullInflationCStar X Y Z A B C n) ∧
    ∀ (π₁ π₂ : Equiv.Perm (Fin n)) (x : FullInflationCStar X Y Z A B C n),
      ρ (fullPermAut π₁ π₂ x) = ρ x

/-- Unfolding characterization of `IsFullInflationFeasibleState`. -/
@[simp] theorem isFullInflationFeasibleState_iff {n : ℕ}
    {ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n)} :
    IsFullInflationFeasibleState n ρ ↔
      ρ ∈ TauCeti.stateSpace (FullInflationCStar X Y Z A B C n) ∧
        ∀ (π₁ π₂ : Equiv.Perm (Fin n)) (x : FullInflationCStar X Y Z A B C n),
          ρ (fullPermAut π₁ π₂ x) = ρ x :=
  Iff.rfl

/-- Pulling back a full-inflation feasible state along `diagToFullInflation n` yields a
single-index inflation feasible state (`2 ≤ n`). -/
theorem isInflationFeasibleState_pullback_diag {n : ℕ} (hn : 2 ≤ n)
    {ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n)}
    (hρ : IsFullInflationFeasibleState n ρ) :
    IsInflationFeasibleState n hn
      (TauCeti.pullbackFunctional _ (diagToFullInflation n) ρ) := by
  refine isInflationFeasibleState_iff.mpr
    ⟨TauCeti.mapsTo_pullbackFunctional_stateSpace (diagToFullInflation n) hρ.1, ?_, ?_⟩
  · refine forall_permAut_eq_iff_wordPow.mpr fun π x ↦ ?_
    simp only [TauCeti.pullbackFunctional_apply, diagToFullInflation_permAut]
    exact hρ.2 π π (diagToFullInflation n x)
  · intro π a c ha hc
    simp only [TauCeti.pullbackFunctional_apply,
      diagToFullInflation_alice_mul_permAut_charlie n π ha hc]
    exact hρ.2 1 π (diagToFullInflation n (a * c))

/-- Deterministic feasible state on `FullInflationCStar` when `A, B, C` are nonempty. -/
theorem fullInflationFeasible_nonempty [Nonempty A] [Nonempty B] [Nonempty C] (n : ℕ) :
    {ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) |
      IsFullInflationFeasibleState n ρ}.Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›; obtain ⟨c₀⟩ := ‹Nonempty C›
  let χ : FullInflationCStar X Y Z A B C n →⋆ₐ[ℂ] ℂ :=
    liftFullInflation (fun _ _ a ↦ if a = a₀ then (1 : ℂ) else 0)
      (fun _ _ _ b ↦ if b = b₀ then (1 : ℂ) else 0)
      (fun _ _ c ↦ if c = c₀ then (1 : ℂ) else 0)
      (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ ↦ by simp)
      (fun _ _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ ↦ by simp)
      (fun _ _ _ _ _ _ _ ↦ Commute.all _ _) (fun _ _ _ _ _ _ _ ↦ Commute.all _ _)
      (fun _ _ _ _ _ _ ↦ Commute.all _ _)
      (fun _ _ _ _ _ _ _ ↦ Commute.all _ _) (fun _ _ _ _ _ _ _ ↦ Commute.all _ _)
      (fun _ _ _ _ _ _ _ _ _ _ ↦ Commute.all _ _)
  let ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) :=
    TauCeti.pullbackFunctional _ χ (StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ))
  have hχ : ∀ π₁ π₂ x, χ (fullPermAut π₁ π₂ x) = χ x := fun π₁ π₂ x ↦
    DFunLike.congr_fun (fullInflation_hom_ext
      (φ := χ.comp (fullPermAut π₁ π₂).toStarAlgHom) (ψ := χ)
      (fun _ _ _ ↦ by simp [χ]) (fun _ _ _ _ ↦ by simp [χ]) (fun _ _ _ ↦ by simp [χ])) x
  have hmem : ρ ∈ TauCeti.stateSpace (FullInflationCStar X Y Z A B C n) :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace χ (by simp [TauCeti.stateSpace_complex])
  exact ⟨ρ, hmem, fun π₁ π₂ x ↦ by simp [ρ, hχ π₁ π₂ x]⟩

private lemma isCompact_fullInflationFeasible (n : ℕ) :
    IsCompact {ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) |
      IsFullInflationFeasibleState n ρ} := by
  refine TauCeti.isCompact_stateSpace.of_isClosed_subset ?_ fun _ h ↦ h.1
  have heq : {ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) |
        IsFullInflationFeasibleState n ρ} =
      TauCeti.stateSpace (FullInflationCStar X Y Z A B C n) ∩
        ⋂ (π₁ : Equiv.Perm (Fin n)) (π₂ : Equiv.Perm (Fin n))
          (x : FullInflationCStar X Y Z A B C n),
          {ρ | ρ (fullPermAut π₁ π₂ x) = ρ x} := by
    ext ρ; simp only [IsFullInflationFeasibleState, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [heq]
  exact TauCeti.isClosed_stateSpace.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_eq (eval_continuous _) (eval_continuous _))

end FullGeneratorsAndLift

section FullSandwich
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

private lemma exists_perm_pair {α : Type*} (a b i j : α) (hab : a ≠ b)
    (hij : i ≠ j) : ∃ π : Equiv.Perm α, π a = i ∧ π b = j := by
  classical
  let p := Equiv.swap a i
  let j' := p⁻¹ j
  have hj' : j' ≠ a := fun h ↦ hij (by simpa [j', p] using (congrArg p h).symm)
  let q := Equiv.swap b j'
  refine ⟨p * q, ?_, ?_⟩
  · simp [p, q, Equiv.swap_apply_of_ne_of_ne hab hj'.symm]
  · simp [q, Equiv.swap_apply_left, j']

private lemma inflation_pair_eval_eq {n : ℕ} (hn : 4 ≤ n)
    {τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)}
    (hτ : IsInflationFeasibleState n (by omega : 2 ≤ n) τ)
    {a₁ a₂ c₁ c₂ : UniversalBilocalCStar X Y Z A B C} (ha₁ : a₁ ∈ aliceSubalgebra)
    (ha₂ : a₂ ∈ aliceSubalgebra) (hc₁ : c₁ ∈ charlieSubalgebra) (hc₂ : c₂ ∈ charlieSubalgebra)
    (i₀ i₁ j₀ j₁ : Fin 4) (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) :
    τ (includeCopy (Fin.castLE hn i₀) a₁ * includeCopy (Fin.castLE hn j₀) c₁ *
        (includeCopy (Fin.castLE hn i₁) a₂ * includeCopy (Fin.castLE hn j₁) c₂)) =
      τ (includeCopy (Fin.castLE hn 0) (a₁ * c₁) * includeCopy (Fin.castLE hn 1) (a₂ * c₂)) := by
  let D := UniversalBilocalCStar X Y Z A B C
  let A' : MaxTensorPow D n := includeCopy (Fin.castLE hn i₀) a₁ * includeCopy (Fin.castLE hn i₁) a₂
  let C' : MaxTensorPow D n := includeCopy (Fin.castLE hn j₀) c₁ * includeCopy (Fin.castLE hn j₁) c₂
  have hcomm₁ : Commute (includeCopy (Fin.castLE hn j₀) c₁) (includeCopy (Fin.castLE hn i₁) a₂) :=
    commute_of_mem_charlieSubalgebraPow_aliceSubalgebraPow
      (includeCopy_mem_charlieSubalgebraPow _ hc₁) (includeCopy_mem_aliceSubalgebraPow _ ha₂)
  have hlhs : includeCopy (Fin.castLE hn i₀) a₁ * includeCopy (Fin.castLE hn j₀) c₁ *
      (includeCopy (Fin.castLE hn i₁) a₂ * includeCopy (Fin.castLE hn j₁) c₂) = A' * C' := by
    dsimp only [A', C']
    calc includeCopy (Fin.castLE hn i₀) a₁ * includeCopy (Fin.castLE hn j₀) c₁ *
          (includeCopy (Fin.castLE hn i₁) a₂ * includeCopy (Fin.castLE hn j₁) c₂)
      _ = includeCopy (Fin.castLE hn i₀) a₁ *
          (includeCopy (Fin.castLE hn j₀) c₁ * includeCopy (Fin.castLE hn i₁) a₂) *
          includeCopy (Fin.castLE hn j₁) c₂ := by simp only [mul_assoc]
      _ = _ := by rw [hcomm₁.eq]; simp only [mul_assoc]
  have hcomm₂ : Commute (includeCopy (Fin.castLE hn 0) c₁) (includeCopy (Fin.castLE hn 1) a₂) :=
    commute_includeCopy ((Fin.castLE_injective hn).ne (by decide)) _ _
  have hrhs : includeCopy (Fin.castLE hn 0) (a₁ * c₁) * includeCopy (Fin.castLE hn 1) (a₂ * c₂) =
      (includeCopy (Fin.castLE hn 0) a₁ * includeCopy (Fin.castLE hn 1) a₂) *
        (includeCopy (Fin.castLE hn 0) c₁ * includeCopy (Fin.castLE hn 1) c₂) := by
    simp only [map_mul]
    calc includeCopy (Fin.castLE hn 0) a₁ * includeCopy (Fin.castLE hn 0) c₁ *
          (includeCopy (Fin.castLE hn 1) a₂ * includeCopy (Fin.castLE hn 1) c₂)
      _ = includeCopy (Fin.castLE hn 0) a₁ *
          (includeCopy (Fin.castLE hn 0) c₁ * includeCopy (Fin.castLE hn 1) a₂) *
          includeCopy (Fin.castLE hn 1) c₂ := by simp only [mul_assoc]
      _ = _ := by rw [hcomm₂.eq]; simp only [mul_assoc]
  obtain ⟨π_A, hπA0, hπA1⟩ := exists_perm_pair (0 : Fin 4) 1 i₀ i₁ (by decide) hi
  obtain ⟨π_C, hπC0, hπC1⟩ :=
    exists_perm_pair (π_A 0) (π_A 1) j₀ j₁ (π_A.injective.ne (by decide)) hj
  let piA : Equiv.Perm (Fin n) := finPermCastLE hn π_A
  let piC : Equiv.Perm (Fin n) := finPermCastLE hn π_C
  have hA_eq : A' =
      permAut piA (includeCopy (Fin.castLE hn 0) a₁ * includeCopy (Fin.castLE hn 1) a₂) := by
    simp [A', piA, map_mul, hπA0, hπA1]
  have hC_eq : C' = permAut (piC * piA)
      (includeCopy (Fin.castLE hn 0) c₁ * includeCopy (Fin.castLE hn 1) c₂) := by
    simp [C', piC, piA, Equiv.Perm.mul_apply, map_mul, hπC0, hπC1]
  have hA₀ : includeCopy (Fin.castLE hn 0) a₁ * includeCopy (Fin.castLE hn 1) a₂ ∈
      aliceSubalgebraPow n :=
    mul_mem (includeCopy_mem_aliceSubalgebraPow _ ha₁) (includeCopy_mem_aliceSubalgebraPow _ ha₂)
  have hC₀ : includeCopy (Fin.castLE hn 0) c₁ * includeCopy (Fin.castLE hn 1) c₂ ∈
      charlieSubalgebraPow n :=
    mul_mem (includeCopy_mem_charlieSubalgebraPow _ hc₁)
      (includeCopy_mem_charlieSubalgebraPow _ hc₂)
  have hperm := (forall_permAut_eq_iff_wordPow.mp (isInflationFeasibleState_iff.mp hτ).2.1) piA
    ((includeCopy (Fin.castLE hn 0) a₁ * includeCopy (Fin.castLE hn 1) a₂) *
      permAut (piA⁻¹ * (piC * piA))
        (includeCopy (Fin.castLE hn 0) c₁ * includeCopy (Fin.castLE hn 1) c₂))
  have hpiC : permAut piA (permAut (piA⁻¹ * (piC * piA))
      (includeCopy (Fin.castLE hn 0) c₁ * includeCopy (Fin.castLE hn 1) c₂)) =
      permAut (piC * piA)
        (includeCopy (Fin.castLE hn 0) c₁ * includeCopy (Fin.castLE hn 1) c₂) := by
    change ((permAut (piA⁻¹ * (piC * piA))).trans (permAut piA)) _ = _
    rw [← permAut_mul, mul_inv_cancel_left]
  rw [map_mul, hpiC] at hperm
  rw [hlhs, hrhs, hA_eq, hC_eq, hperm]
  exact (isInflationFeasibleState_iff.mp hτ).2.2 (piA⁻¹ * (piC * piA)) hA₀ hC₀

/-- Every level-`n` (`4 ≤ n`) single-index inflation feasible state evaluates
`factorizationElem a c` to `0` for all `a ∈ aliceSubalgebra` and `c ∈ charlieSubalgebra`. -/
theorem inflationFeasible_factorizationElem_eq_zero {n : ℕ} (hn : 4 ≤ n)
    {τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)}
    (hτ : IsInflationFeasibleState n (by omega : 2 ≤ n) τ)
    {a c : UniversalBilocalCStar X Y Z A B C} (ha : a ∈ aliceSubalgebra)
    (hc : c ∈ charlieSubalgebra) :
    τ (castLeHom hn (factorizationElem a c)) = 0 := by
  rw [factorizationElem_def]
  simp only [map_add, map_sub, map_smul, map_mul, castLeHom_includeCopy, smul_eq_mul]
  have t1 := inflation_pair_eval_eq hn hτ ha ha hc hc 0 1 0 1 (by decide) (by decide)
  have t2 := inflation_pair_eval_eq hn hτ ha ha hc hc 0 1 0 2 (by decide) (by decide)
  have t3 := inflation_pair_eval_eq hn hτ ha ha hc hc 0 2 1 3 (by decide) (by decide)
  simp only [mul_assoc] at t1 t2 t3 ⊢
  rw [t1, t2, t3]; ring

/-- Every level-`n` (`4 ≤ n`) single-index inflation feasible state evaluates
`hermitianFactorizationElem a c` to `0` for all `a ∈ aliceSubalgebra`, `c ∈ charlieSubalgebra`. -/
theorem inflationFeasible_hermitianFactorizationElem_eq_zero {n : ℕ} (hn : 4 ≤ n)
    {τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)}
    (hτ : IsInflationFeasibleState n (by omega : 2 ≤ n) τ)
    {a c : UniversalBilocalCStar X Y Z A B C} (ha : a ∈ aliceSubalgebra)
    (hc : c ∈ charlieSubalgebra) :
    τ (castLeHom hn (hermitianFactorizationElem a c)) = 0 := by
  have hst (i j : Fin 4) (hij : j ≠ i) :
      star (includeCopy i a * includeCopy i c - includeCopy i a * includeCopy j c) =
        includeCopy i (star a) * includeCopy i (star c) -
          includeCopy i (star a) * includeCopy j (star c) := by
    simp only [star_sub, star_mul, ← map_star]
    have hc1 := (commute_of_mem_charlieSubalgebra_aliceSubalgebra (star_mem hc) (star_mem ha)).eq
    have hc2 := (commute_includeCopy hij (star c) (star a)).eq
    rw [← map_mul, hc1, map_mul, hc2]
  let d₀₁ : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4 :=
    includeCopy (0 : Fin 4) a * includeCopy 0 c - includeCopy 0 a * includeCopy 1 c
  let d₂₃ : MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 4 :=
    includeCopy (2 : Fin 4) a * includeCopy 2 c - includeCopy 2 a * includeCopy 3 c
  have hst01 : star d₀₁ = includeCopy (0 : Fin 4) (star a) * includeCopy 0 (star c) -
      includeCopy 0 (star a) * includeCopy 1 (star c) := hst 0 1 (by decide)
  have hst23 : star d₂₃ = includeCopy (2 : Fin 4) (star a) * includeCopy 2 (star c) -
      includeCopy 2 (star a) * includeCopy 3 (star c) := hst 2 3 (by decide)
  have h1 : τ (castLeHom hn (star d₀₁ * d₂₃)) = 0 := by
    rw [hst01]
    simp only [d₂₃, sub_mul, mul_sub, map_sub, map_mul, castLeHom_includeCopy]
    have h_sa := star_mem ha; have h_sc := star_mem hc
    have e1 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 0 2 0 2 (by decide) (by decide)
    have e2 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 0 2 0 3 (by decide) (by decide)
    have e3 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 0 2 1 2 (by decide) (by decide)
    have e4 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 0 2 1 3 (by decide) (by decide)
    simp only [mul_assoc] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]; ring
  have h2 : τ (castLeHom hn (star d₂₃ * d₀₁)) = 0 := by
    rw [hst23]
    simp only [d₀₁, sub_mul, mul_sub, map_sub, map_mul, castLeHom_includeCopy]
    have h_sa := star_mem ha; have h_sc := star_mem hc
    have f1 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 2 0 2 0 (by decide) (by decide)
    have f2 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 2 0 2 1 (by decide) (by decide)
    have f3 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 2 0 3 0 (by decide) (by decide)
    have f4 := inflation_pair_eval_eq hn hτ h_sa ha h_sc hc 2 0 3 1 (by decide) (by decide)
    simp only [mul_assoc] at f1 f2 f3 f4 ⊢
    rw [f1, f2, f3, f4]; ring
  dsimp only [d₀₁, d₂₃] at h1 h2
  rw [hermitianFactorizationElem_def]
  simp only [map_smul, map_add, h1, h2, add_zero, smul_zero]

/-- Every level-`n` (`4 ≤ n`) single-index inflation feasible state is also feasible for the
Hermitian word-basis polarization hierarchy. -/
theorem isPolarizationFeasibleState_of_isInflationFeasibleState {n : ℕ} (hn : 4 ≤ n)
    {τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)}
    (hτ : IsInflationFeasibleState n (by omega : 2 ≤ n) τ) :
    IsPolarizationFeasibleState n hn τ :=
  isPolarizationFeasibleState_iff.mpr ⟨(isInflationFeasibleState_iff.mp hτ).1,
    (isInflationFeasibleState_iff.mp hτ).2.1, fun lA lC ↦
      inflationFeasible_hermitianFactorizationElem_eq_zero hn hτ
        (aliceWord_mem_aliceSubalgebra lA) (charlieWord_mem_charlieSubalgebra lC)⟩

/-- Every level-`n` (`4 ≤ n`) single-index inflation feasible state is also feasible for the
self-adjoint word-basis polarization hierarchy. -/
theorem isSAPolarizationFeasibleState_of_isInflationFeasibleState {n : ℕ} (hn : 4 ≤ n)
    {τ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) n)}
    (hτ : IsInflationFeasibleState n (by omega : 2 ≤ n) τ) :
    IsSAPolarizationFeasibleState n hn τ :=
  isSAPolarizationFeasibleState_iff.mpr ⟨(isInflationFeasibleState_iff.mp hτ).1,
    (isInflationFeasibleState_iff.mp hτ).2.1, fun bA bC lA lC ↦
      inflationFeasible_factorizationElem_eq_zero hn hτ
        (saAliceWord_mem_aliceSubalgebra bA lA) (saCharlieWord_mem_charlieSubalgebra bC lC)⟩

section FiniteSettings
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Optimal value of the full two-index quantum inflation hierarchy at level `n` (`0` for `n < 2`).
-/
def fullInflationOptVal (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    sInf ((fun ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) ↦
      (ρ (diagToFullInflation n (castLeHom hn (objectiveElem p)))).re) ''
        {ρ | IsFullInflationFeasibleState n ρ})
  else 0

/-- Definitional formula for `fullInflationOptVal`. -/
theorem fullInflationOptVal_def (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    fullInflationOptVal (A := A) (B := B) (C := C) p n =
      if hn : 2 ≤ n then
        sInf ((fun ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) ↦
          (ρ (diagToFullInflation n (castLeHom hn (objectiveElem p)))).re) ''
            {ρ | IsFullInflationFeasibleState n ρ})
      else 0 := by rfl

/-- Formula for `fullInflationOptVal p n` when `2 ≤ n`. -/
@[simp] theorem fullInflationOptVal_of_ge_two (p : X → Y → Z → A → B → C → ℝ) {n : ℕ}
    (hn : 2 ≤ n) :
    fullInflationOptVal (A := A) (B := B) (C := C) p n =
      sInf ((fun ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) ↦
        (ρ (diagToFullInflation n (castLeHom hn (objectiveElem p)))).re) ''
          {ρ | IsFullInflationFeasibleState n ρ}) := by
  rw [fullInflationOptVal_def, dite_eq_left hn]

/-- Attainment of the minimum in `fullInflationOptVal p n` at every level `2 ≤ n`. -/
theorem exists_isLeast_fullInflationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n),
      IsFullInflationFeasibleState n ρ ∧
        (ρ (diagToFullInflation n (castLeHom hn (objectiveElem p)))).re =
          fullInflationOptVal p n := by
  have hne := fullInflationFeasible_nonempty (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) n
  have hcont : Continuous (fun ρ : WeakDual ℂ (FullInflationCStar X Y Z A B C n) ↦
      (ρ (diagToFullInflation n (castLeHom hn (objectiveElem p)))).re) :=
    Complex.continuous_re.comp (eval_continuous _)
  obtain ⟨ρ, hρ, hmin⟩ := (isCompact_fullInflationFeasible n).exists_isMinOn hne hcont.continuousOn
  rw [fullInflationOptVal_of_ge_two p hn]
  refine ⟨ρ, hρ, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact hmin hτ)
  · exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ h.1) ⟨ρ, hρ, rfl⟩

/-- Single-index inflation lower-bounds full two-index inflation:
`inflationOptVal p n ≤ fullInflationOptVal p n` for all `n : ℕ`. -/
theorem inflationOptVal_le_fullInflationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) (n : ℕ) :
    inflationOptVal p n ≤ fullInflationOptVal p n := by
  by_cases hn : 2 ≤ n
  · obtain ⟨ρ, hρ, hρ_val⟩ := exists_isLeast_fullInflationOptVal p hn
    rw [← hρ_val, inflationOptVal_of_ge_two p hn]
    let τ := TauCeti.pullbackFunctional _ (diagToFullInflation n) ρ
    have hval : (τ (castLeHom hn (objectiveElem p))).re =
        (ρ (diagToFullInflation n (castLeHom hn (objectiveElem p)))).re := by
      simp [τ]
    rw [← hval]
    exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦ (isInflationFeasibleState_iff.mp h).1)
      ⟨τ, isInflationFeasibleState_pullback_diag hn hρ, rfl⟩
  · rw [inflationOptVal_def, fullInflationOptVal_def, dite_eq_right hn, dite_eq_right hn]

/-- Polarization lower-bounds single-index inflation at level `4 ≤ n`:
`polarizationOptVal p n ≤ inflationOptVal p n`. -/
theorem polarizationOptVal_le_inflationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    polarizationOptVal p n ≤ inflationOptVal p n := by
  obtain ⟨τ, hτ, hτ_val⟩ := exists_isLeast_inflationOptVal p (n := n) (by omega : 2 ≤ n)
  rw [← hτ_val, polarizationOptVal_of_ge_four p hn]
  exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦
    (isPolarizationFeasibleState_iff.mp h).1)
    ⟨τ, isPolarizationFeasibleState_of_isInflationFeasibleState hn hτ, rfl⟩

/-- Self-adjoint word-basis polarization lower-bounds single-index inflation at level `4 ≤ n`:
`saPolarizationOptVal p n ≤ inflationOptVal p n`. -/
theorem saPolarizationOptVal_le_inflationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    saPolarizationOptVal p n ≤ inflationOptVal p n := by
  obtain ⟨τ, hτ, hτ_val⟩ := exists_isLeast_inflationOptVal p (n := n) (by omega : 2 ≤ n)
  rw [← hτ_val, saPolarizationOptVal_of_ge_four p hn]
  exact csInf_le (bddBelow_re_image_stateSpace _ fun _ h ↦
    (isSAPolarizationFeasibleState_iff.mp h).1)
    ⟨τ, isSAPolarizationFeasibleState_of_isInflationFeasibleState hn hτ, rfl⟩

/-- Polarization lower-bounds full two-index inflation at level `4 ≤ n`:
`polarizationOptVal p n ≤ fullInflationOptVal p n`. -/
theorem polarizationOptVal_le_fullInflationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    polarizationOptVal p n ≤ fullInflationOptVal p n :=
  (polarizationOptVal_le_inflationOptVal p hn).trans (inflationOptVal_le_fullInflationOptVal p n)

/-- Self-adjoint word-basis polarization lower-bounds full two-index inflation at level `4 ≤ n`:
`saPolarizationOptVal p n ≤ fullInflationOptVal p n`. -/
theorem saPolarizationOptVal_le_fullInflationOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    saPolarizationOptVal p n ≤ fullInflationOptVal p n :=
  (saPolarizationOptVal_le_inflationOptVal p hn).trans
    (inflationOptVal_le_fullInflationOptVal p n)

end FiniteSettings
end FullSandwich
end FullQuantumInflation
end Papers.arxiv_2212_11299
