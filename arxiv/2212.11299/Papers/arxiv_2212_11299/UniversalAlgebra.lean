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

public import PaperLib.Algebra.Star.UniversalQuotient
public import PaperLib.Analysis.CStarAlgebra.MaximalTensor.Basic
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import Mathlib.Topology.Algebra.StarSubalgebra
public import TauCeti.Analysis.CStarAlgebra.State.Space
import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Universal Bilocal $C^*$-Algebra and Polarization Operators

This module constructs the universal bilocal $C^*$-algebra $\mathcal{D}$, the factorized-state
least-squares optimization problem $f^*$, the polarization operators $y_0 \in \mathcal{D}^2$ and
$y_{ac}, y_{ac}^{\mathrm{sa}} \in \mathcal{D}^4$, and the two-qubit word counterexample showing
that $y_{ac}$ takes strictly negative real values on product states for non-commuting POVM words
under standard Lean axioms.

## Source correspondence
- `bilocal_arxiv_v2.tex`, Sec. IV.A–IV.B (Eqs. (1)–(6),
  lines 888–1005, 1033, 1072): `UniversalBilocalCStar`, `liftUniversalBilocal`, `aliceSubalgebra`,
  `bobSubalgebra`, `charlieSubalgebra`, `IsFactorizedUniversalState`, `bilocalObjective`,
  `bilocalOptVal`, `exists_isLeast_bilocalOptVal`, `objectiveElem`, `factorizationElem`,
  `hermitianFactorizationElem`, `exists_factorizationElem_productState_re_neg`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set Filter WeakDual TopologicalSpace CStarAlgebra
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace Topology

universe u

/-! ### 1. Universal Bilocal $C^*$-Algebra -/

/-- Formal generator indices for Alice, Bob, and Charlie's measurement outcomes. -/
inductive BilocalGen (X Y Z A B C : Type u) : Type u
  | alice (x : X) (a : A) | bob (y : Y) (b : B) | charlie (z : Z) (c : C)

section Relations
local notation "SX" => TauCeti.StarPolynomial.X

/-- Defining algebraic $*$-relations for the universal bilocal algebra. -/
inductive BilocalAlgRel (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] :
    TauCeti.StarPolynomial ℂ (BilocalGen X Y Z A B C) →
      TauCeti.StarPolynomial ℂ (BilocalGen X Y Z A B C) → Prop
  | star_gen (g : BilocalGen X Y Z A B C) : BilocalAlgRel X Y Z A B C (star (SX g)) (SX g)
  | comm_ab (x : X) (a : A) (y : Y) (b : B) :
      BilocalAlgRel X Y Z A B C (SX (.alice x a) * SX (.bob y b)) (SX (.bob y b) * SX (.alice x a))
  | comm_bc (y : Y) (b : B) (z : Z) (c : C) :
      BilocalAlgRel X Y Z A B C (SX (.bob y b) * SX (.charlie z c))
        (SX (.charlie z c) * SX (.bob y b))
  | comm_ca (z : Z) (c : C) (x : X) (a : A) :
      BilocalAlgRel X Y Z A B C (SX (.charlie z c) * SX (.alice x a))
        (SX (.alice x a) * SX (.charlie z c))
  | sum_alice (x : X) : BilocalAlgRel X Y Z A B C (∑ a : A, SX (.alice x a)) 1
  | sum_bob (y : Y) : BilocalAlgRel X Y Z A B C (∑ b : B, SX (.bob y b)) 1
  | sum_charlie (z : Z) : BilocalAlgRel X Y Z A B C (∑ c : C, SX (.charlie z c)) 1
end Relations

/-- Universal unital complex $*$-algebra presented by `BilocalGen` and `BilocalAlgRel`. -/
abbrev AlgBilocal (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] : Type u :=
  UniversalStarQuot ℂ (BilocalGen X Y Z A B C) (BilocalAlgRel X Y Z A B C)

/-- Admissibility condition on a $C^*$-seminorm `p` on `AlgBilocal`, enforcing `p(g) ≤ 1` and
`p(1 - g) ≤ 1` on every generator `g`. -/
def IsAdmissibleBilocalSeminorm {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    (p : CStarSeminorm (AlgBilocal X Y Z A B C)) : Prop :=
  ∀ g : BilocalGen X Y Z A B C, p (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g) ≤ 1 ∧
    p (1 - UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g) ≤ 1

/-- Pointwise characterization of `IsAdmissibleBilocalSeminorm`. -/
@[simp] theorem isAdmissibleBilocalSeminorm_iff {X Y Z A B C : Type u} [Fintype A] [Fintype B]
    [Fintype C] {p : CStarSeminorm (AlgBilocal X Y Z A B C)} :
    IsAdmissibleBilocalSeminorm p ↔ ∀ g : BilocalGen X Y Z A B C,
      p (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g) ≤ 1 ∧
        p (1 - UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g) ≤ 1 := by rfl

/-- The family of admissible bilocal $C^*$-seminorms on `AlgBilocal` is pointwise bounded above. -/
theorem bddAbove_admissibleBilocalSeminorms (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] :
    BddAbove {p : CStarSeminorm (AlgBilocal X Y Z A B C) | IsAdmissibleBilocalSeminorm p} := by
  rw [CStarSeminorm.bddAbove_iff]; intro z
  obtain ⟨q, rfl⟩ := UniversalStarQuot.mk_surjective (BilocalAlgRel X Y Z A B C) z
  suffices ∃ M : ℝ, ∀ p : CStarSeminorm (AlgBilocal X Y Z A B C), IsAdmissibleBilocalSeminorm p →
      p (UniversalStarQuot.mk (BilocalAlgRel X Y Z A B C) q) ≤ M from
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

/-- Maximal admissible $C^*$-seminorm on `AlgBilocal`. -/
def bilocalMaxSeminorm (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] :
    CStarSeminorm (AlgBilocal X Y Z A B C) := sSup {p | IsAdmissibleBilocalSeminorm p}

/-- Definitional formula for `bilocalMaxSeminorm`. -/
theorem bilocalMaxSeminorm_def (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] :
    bilocalMaxSeminorm X Y Z A B C = sSup {p | IsAdmissibleBilocalSeminorm p} := by rfl

private lemma le_bilocalMaxSeminorm {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {p : CStarSeminorm (AlgBilocal X Y Z A B C)} (hp : IsAdmissibleBilocalSeminorm p) :
    p ≤ bilocalMaxSeminorm X Y Z A B C :=
  CStarSeminorm.le_csSup (bddAbove_admissibleBilocalSeminorms X Y Z A B C) hp

private lemma isAdmissible_bilocalMaxSeminorm (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] : IsAdmissibleBilocalSeminorm (bilocalMaxSeminorm X Y Z A B C) := by
  have hs := bddAbove_admissibleBilocalSeminorms X Y Z A B C
  have hne :
      {p : CStarSeminorm (AlgBilocal X Y Z A B C) | IsAdmissibleBilocalSeminorm p}.Nonempty :=
    ⟨0, fun _ ↦ ⟨by simp, by simp⟩⟩
  intro g; refine ⟨?_, ?_⟩ <;>
    rw [bilocalMaxSeminorm_def, CStarSeminorm.sSup_apply_of_nonempty hs hne]
  · exact csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact (hp g).1)
  · exact csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact (hp g).2)

/-- Universal bilocal $C^*$-algebra $\mathcal{D}$, constructed as the Hausdorff completion of
`AlgBilocal` with respect to `bilocalMaxSeminorm`. -/
def UniversalBilocalCStar (X Y Z A B C : Type u) [Fintype A] [Fintype B] [Fintype C] : Type u :=
  (bilocalMaxSeminorm X Y Z A B C).Completion

/-- Unital complex $C^*$-algebra structure on `UniversalBilocalCStar`. -/
instance instCStarAlgebraUniversalBilocal (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] : CStarAlgebra (UniversalBilocalCStar X Y Z A B C) :=
  inferInstanceAs (CStarAlgebra (bilocalMaxSeminorm X Y Z A B C).Completion)

/-- Spectral partial order on `UniversalBilocalCStar`. -/
instance instPartialOrderUniversalBilocal (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] : PartialOrder (UniversalBilocalCStar X Y Z A B C) :=
  spectralOrder (UniversalBilocalCStar X Y Z A B C)

/-- Spectral `StarOrderedRing` structure on `UniversalBilocalCStar`. -/
instance instStarOrderedRingUniversalBilocal (X Y Z A B C : Type u) [Fintype A] [Fintype B]
    [Fintype C] : StarOrderedRing (UniversalBilocalCStar X Y Z A B C) :=
  spectralOrderedRing (UniversalBilocalCStar X Y Z A B C)

section GeneratorsAndUniversalProperty
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

/-- Canonical dense unital $*$-homomorphism from `AlgBilocal` into `UniversalBilocalCStar`. -/
def toUniversalBilocal : AlgBilocal X Y Z A B C →⋆ₐ[ℂ] UniversalBilocalCStar X Y Z A B C :=
  (bilocalMaxSeminorm X Y Z A B C).toCompletionAlgHom
/-- Alice's universal POVM generator $A_{a|x} \in \mathcal{D}$. -/
def genA (x : X) (a : A) : UniversalBilocalCStar X Y Z A B C :=
  toUniversalBilocal (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) (.alice x a))
/-- Bob's universal POVM generator $B_{b|y} \in \mathcal{D}$. -/
def genB (y : Y) (b : B) : UniversalBilocalCStar X Y Z A B C :=
  toUniversalBilocal (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) (.bob y b))
/-- Charlie's universal POVM generator $C_{c|z} \in \mathcal{D}$. -/
def genC (z : Z) (c : C) : UniversalBilocalCStar X Y Z A B C :=
  toUniversalBilocal (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) (.charlie z c))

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

private lemma star_and_bounds_gen (g : BilocalGen X Y Z A B C) :
    IsSelfAdjoint (toUniversalBilocal (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g)) ∧
      0 ≤ toUniversalBilocal (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g) ∧
      toUniversalBilocal (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g) ≤ 1 := by
  let u := toUniversalBilocal (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C) g)
  have hu : IsSelfAdjoint u := by
    simpa [IsSelfAdjoint, u, map_star] using
      congrArg toUniversalBilocal (UniversalStarQuot.mk_rel (R := ℂ) (BilocalAlgRel.star_gen g))
  have hadm := isAdmissible_bilocalMaxSeminorm X Y Z A B C g
  have h₀ : ‖u‖ ≤ 1 := by
    change ‖(bilocalMaxSeminorm X Y Z A B C).toCompletionAlgHom _‖ ≤ 1
    rw [CStarSeminorm.norm_toCompletionAlgHom]; exact hadm.1
  have h₁ : ‖1 - u‖ ≤ 1 := by
    change ‖1 - (bilocalMaxSeminorm X Y Z A B C).toCompletionAlgHom _‖ ≤ 1
    rw [← map_one (bilocalMaxSeminorm X Y Z A B C).toCompletionAlgHom, ← map_sub,
      CStarSeminorm.norm_toCompletionAlgHom]; exact hadm.2
  exact ⟨hu, nonneg_of_sa_norm_one_sub hu h₁, sub_nonneg.mp <|
    nonneg_of_sa_norm_one_sub ((IsSelfAdjoint.one _).sub hu) (by simpa using h₀)⟩

/-- Self-adjointness of Alice's generator `genA x a`. -/
theorem isSelfAdjoint_genA (x : X) (a : A) :
    IsSelfAdjoint (genA x a : UniversalBilocalCStar X Y Z A B C) :=
  (star_and_bounds_gen (.alice x a)).1
/-- Self-adjointness of Bob's generator `genB y b`. -/
theorem isSelfAdjoint_genB (y : Y) (b : B) :
    IsSelfAdjoint (genB y b : UniversalBilocalCStar X Y Z A B C) :=
  (star_and_bounds_gen (.bob y b)).1
/-- Self-adjointness of Charlie's generator `genC z c`. -/
theorem isSelfAdjoint_genC (z : Z) (c : C) :
    IsSelfAdjoint (genC z c : UniversalBilocalCStar X Y Z A B C) :=
  (star_and_bounds_gen (.charlie z c)).1
@[simp] private lemma star_genA (x : X) (a : A) :
    star (genA x a : UniversalBilocalCStar X Y Z A B C) = genA x a := isSelfAdjoint_genA x a
@[simp] private lemma star_genB (y : Y) (b : B) :
    star (genB y b : UniversalBilocalCStar X Y Z A B C) = genB y b := isSelfAdjoint_genB y b
@[simp] private lemma star_genC (z : Z) (c : C) :
    star (genC z c : UniversalBilocalCStar X Y Z A B C) = genC z c := isSelfAdjoint_genC z c
/-- Positivity `0 ≤ genA x a` in `UniversalBilocalCStar`. -/
theorem genA_nonneg (x : X) (a : A) : 0 ≤ (genA x a : UniversalBilocalCStar X Y Z A B C) :=
  (star_and_bounds_gen (.alice x a)).2.1
/-- Positivity `0 ≤ genB y b` in `UniversalBilocalCStar`. -/
theorem genB_nonneg (y : Y) (b : B) : 0 ≤ (genB y b : UniversalBilocalCStar X Y Z A B C) :=
  (star_and_bounds_gen (.bob y b)).2.1
/-- Positivity `0 ≤ genC z c` in `UniversalBilocalCStar`. -/
theorem genC_nonneg (z : Z) (c : C) : 0 ≤ (genC z c : UniversalBilocalCStar X Y Z A B C) :=
  (star_and_bounds_gen (.charlie z c)).2.1
/-- Upper bound `genA x a ≤ 1` in `UniversalBilocalCStar`. -/
theorem genA_le_one (x : X) (a : A) : (genA x a : UniversalBilocalCStar X Y Z A B C) ≤ 1 :=
  (star_and_bounds_gen (.alice x a)).2.2
/-- Upper bound `genB y b ≤ 1` in `UniversalBilocalCStar`. -/
theorem genB_le_one (y : Y) (b : B) : (genB y b : UniversalBilocalCStar X Y Z A B C) ≤ 1 :=
  (star_and_bounds_gen (.bob y b)).2.2
/-- Upper bound `genC z c ≤ 1` in `UniversalBilocalCStar`. -/
theorem genC_le_one (z : Z) (c : C) : (genC z c : UniversalBilocalCStar X Y Z A B C) ≤ 1 :=
  (star_and_bounds_gen (.charlie z c)).2.2

/-- Alice's generators form a POVM summing to `1` for every setting `x`. -/
@[simp] theorem sum_genA (x : X) : (∑ a : A, (genA x a : UniversalBilocalCStar X Y Z A B C)) = 1 :=
  by simpa [genA, map_sum] using congrArg toUniversalBilocal (UniversalStarQuot.mk_rel (R := ℂ)
      (BilocalAlgRel.sum_alice (Y := Y) (Z := Z) (A := A) (B := B) (C := C) x))
/-- Bob's generators form a POVM summing to `1` for every setting `y`. -/
@[simp] theorem sum_genB (y : Y) : (∑ b : B, (genB y b : UniversalBilocalCStar X Y Z A B C)) = 1 :=
  by simpa [genB, map_sum] using congrArg toUniversalBilocal (UniversalStarQuot.mk_rel (R := ℂ)
      (BilocalAlgRel.sum_bob (X := X) (Z := Z) (A := A) (B := B) (C := C) y))
/-- Charlie's generators form a POVM summing to `1` for every setting `z`. -/
@[simp] theorem sum_genC (z : Z) : (∑ c : C, (genC z c : UniversalBilocalCStar X Y Z A B C)) = 1 :=
  by simpa [genC, map_sum] using congrArg toUniversalBilocal (UniversalStarQuot.mk_rel (R := ℂ)
      (BilocalAlgRel.sum_charlie (X := X) (Y := Y) (A := A) (B := B) (C := C) z))

/-- Alice's and Bob's universal generators commute pairwise. -/
theorem commute_genA_genB (x : X) (a : A) (y : Y) (b : B) :
    Commute (genA x a : UniversalBilocalCStar X Y Z A B C) (genB y b) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ) (BilocalAlgRel.comm_ab (Z := Z) (C := C) x a y b)
  rw [Commute, SemiconjBy, genA, genB, ← map_mul, ← map_mul]
  exact congrArg toUniversalBilocal (by simpa [map_mul] using h)
/-- Bob's and Charlie's universal generators commute pairwise. -/
theorem commute_genB_genC (y : Y) (b : B) (z : Z) (c : C) :
    Commute (genB y b : UniversalBilocalCStar X Y Z A B C) (genC z c) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ) (BilocalAlgRel.comm_bc (X := X) (A := A) y b z c)
  rw [Commute, SemiconjBy, genB, genC, ← map_mul, ← map_mul]
  exact congrArg toUniversalBilocal (by simpa [map_mul] using h)
/-- Charlie's and Alice's universal generators commute pairwise. -/
theorem commute_genC_genA (z : Z) (c : C) (x : X) (a : A) :
    Commute (genC z c : UniversalBilocalCStar X Y Z A B C) (genA x a) := by
  have h := UniversalStarQuot.mk_rel (R := ℂ) (BilocalAlgRel.comm_ca (Y := Y) (B := B) z c x a)
  rw [Commute, SemiconjBy, genC, genA, ← map_mul, ← map_mul]
  exact congrArg toUniversalBilocal (by simpa [map_mul] using h)

/-- Unital $*$-homomorphisms out of `UniversalBilocalCStar` are uniquely determined by their values
on `genA`, `genB`, and `genC`. -/
theorem universalBilocal_hom_ext {E : Type*} [CStarAlgebra E]
    {φ ψ : UniversalBilocalCStar X Y Z A B C →⋆ₐ[ℂ] E}
    (hA : ∀ x a, φ (genA x a) = ψ (genA x a)) (hB : ∀ y b, φ (genB y b) = ψ (genB y b))
    (hC : ∀ z c, φ (genC z c) = ψ (genC z c)) : φ = ψ :=
  CStarSeminorm.unitalStarAlgHom_ext (p := bilocalMaxSeminorm X Y Z A B C) <|
    UniversalStarQuot.hom_ext fun g ↦ by
      cases g with
      | alice x a => exact hA x a
      | bob y b => exact hB y b
      | charlie z c => exact hC z c

section LiftAPI
variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
  (EA : X → A → E) (EB : Y → B → E) (EC : Z → C → E)
  (hEA_nn : ∀ x a, 0 ≤ EA x a) (hEA_sum : ∀ x, ∑ a : A, EA x a = 1)
  (hEB_nn : ∀ y b, 0 ≤ EB y b) (hEB_sum : ∀ y, ∑ b : B, EB y b = 1)
  (hEC_nn : ∀ z c, 0 ≤ EC z c) (hEC_sum : ∀ z, ∑ c : C, EC z c = 1)
  (hAB : ∀ x a y b, Commute (EA x a) (EB y b)) (hBC : ∀ y b z c, Commute (EB y b) (EC z c))
  (hCA : ∀ z c x a, Commute (EC z c) (EA x a))

private def algLiftBilocal : AlgBilocal X Y Z A B C →⋆ₐ[ℂ] E :=
  UniversalStarQuot.liftEquiv ⟨fun g ↦ match g with
    | .alice x a => EA x a | .bob y b => EB y b | .charlie z c => EC z c, fun _ _ hrel ↦ by
    cases hrel with
    | star_gen g => cases g with
      | alice x a => simpa using (IsSelfAdjoint.of_nonneg (hEA_nn x a)).star_eq
      | bob y b => simpa using (IsSelfAdjoint.of_nonneg (hEB_nn y b)).star_eq
      | charlie z c => simpa using (IsSelfAdjoint.of_nonneg (hEC_nn z c)).star_eq
    | comm_ab x a y b => simpa using (hAB x a y b).eq
    | comm_bc y b z c => simpa using (hBC y b z c).eq
    | comm_ca z c x a => simpa using (hCA z c x a).eq
    | sum_alice x => simpa [map_sum] using hEA_sum x
    | sum_bob y => simpa [map_sum] using hEB_sum y
    | sum_charlie z => simpa [map_sum] using hEC_sum z⟩

private lemma norm_algLiftBilocal_le (z : AlgBilocal X Y Z A B C) :
    ‖algLiftBilocal EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA z‖ ≤
      bilocalMaxSeminorm X Y Z A B C z := by
  let f := algLiftBilocal EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA
  refine le_bilocalMaxSeminorm (p := CStarSeminorm.ofStarHom f) (fun g ↦ ?_) z
  simp only [CStarSeminorm.ofStarHom_apply, map_sub, map_one]; cases g with
  | alice x a =>
    simpa [f, algLiftBilocal] using norm_bounds_of_Icc (hEA_nn x a)
      (hEA_sum x ▸ Finset.single_le_sum (fun a' _ ↦ hEA_nn x a') (Finset.mem_univ a))
  | bob y b =>
    simpa [f, algLiftBilocal] using norm_bounds_of_Icc (hEB_nn y b)
      (hEB_sum y ▸ Finset.single_le_sum (fun b' _ ↦ hEB_nn y b') (Finset.mem_univ b))
  | charlie z c =>
    simpa [f, algLiftBilocal] using norm_bounds_of_Icc (hEC_nn z c)
      (hEC_sum z ▸ Finset.single_le_sum (fun c' _ ↦ hEC_nn z c') (Finset.mem_univ c))

/-- Universal $C^*$-algebra lifting homomorphism out of `UniversalBilocalCStar` for pairwise
commuting POVM families in a unital complex $C^*$-algebra `E`. -/
def liftUniversalBilocal : UniversalBilocalCStar X Y Z A B C →⋆ₐ[ℂ] E :=
  (bilocalMaxSeminorm X Y Z A B C).lift
    (algLiftBilocal EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA)
    (norm_algLiftBilocal_le EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA)

/-- `liftUniversalBilocal` maps `genA x a` to `EA x a`. -/
@[simp] theorem liftUniversalBilocal_genA (x : X) (a : A) :
    liftUniversalBilocal EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA
      (genA x a) = EA x a :=
  ((bilocalMaxSeminorm X Y Z A B C).lift_toCompletionAlgHom ..).trans
    (UniversalStarQuot.liftEquiv_gen _ (BilocalGen.alice x a))
/-- `liftUniversalBilocal` maps `genB y b` to `EB y b`. -/
@[simp] theorem liftUniversalBilocal_genB (y : Y) (b : B) :
    liftUniversalBilocal EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA
      (genB y b) = EB y b :=
  ((bilocalMaxSeminorm X Y Z A B C).lift_toCompletionAlgHom ..).trans
    (UniversalStarQuot.liftEquiv_gen _ (BilocalGen.bob y b))
/-- `liftUniversalBilocal` maps `genC z c` to `EC z c`. -/
@[simp] theorem liftUniversalBilocal_genC (z : Z) (c : C) :
    liftUniversalBilocal EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA
      (genC z c) = EC z c :=
  ((bilocalMaxSeminorm X Y Z A B C).lift_toCompletionAlgHom ..).trans
    (UniversalStarQuot.liftEquiv_gen _ (BilocalGen.charlie z c))
end LiftAPI

/-- Existence and uniqueness of the universal $C^*$-homomorphism out of `UniversalBilocalCStar`. -/
theorem existsUnique_liftUniversalBilocal {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (EA : X → A → E) (EB : Y → B → E) (EC : Z → C → E)
    (hEA_nn : ∀ x a, 0 ≤ EA x a) (hEA_sum : ∀ x, ∑ a : A, EA x a = 1)
    (hEB_nn : ∀ y b, 0 ≤ EB y b) (hEB_sum : ∀ y, ∑ b : B, EB y b = 1)
    (hEC_nn : ∀ z c, 0 ≤ EC z c) (hEC_sum : ∀ z, ∑ c : C, EC z c = 1)
    (hAB : ∀ x a y b, Commute (EA x a) (EB y b)) (hBC : ∀ y b z c, Commute (EB y b) (EC z c))
    (hCA : ∀ z c x a, Commute (EC z c) (EA x a)) :
    ∃! Φ : UniversalBilocalCStar X Y Z A B C →⋆ₐ[ℂ] E,
      (∀ x a, Φ (genA x a) = EA x a) ∧ (∀ y b, Φ (genB y b) = EB y b) ∧
        (∀ z c, Φ (genC z c) = EC z c) :=
  ⟨liftUniversalBilocal EA EB EC hEA_nn hEA_sum hEB_nn hEB_sum hEC_nn hEC_sum hAB hBC hCA,
    ⟨fun _ _ ↦ liftUniversalBilocal_genA .., fun _ _ ↦ liftUniversalBilocal_genB ..,
      fun _ _ ↦ liftUniversalBilocal_genC ..⟩,
    fun _ ⟨h₁, h₂, h₃⟩ ↦ universalBilocal_hom_ext
      (fun x a ↦ (h₁ x a).trans (liftUniversalBilocal_genA ..).symm)
      (fun y b ↦ (h₂ y b).trans (liftUniversalBilocal_genB ..).symm)
      (fun z c ↦ (h₃ z c).trans (liftUniversalBilocal_genC ..).symm)⟩

/-- Deterministic unital $*$-character on `UniversalBilocalCStar` for outcomes `(a₀, b₀, c₀)`. -/
def deterministicChar (a₀ : A) (b₀ : B) (c₀ : C) : UniversalBilocalCStar X Y Z A B C →⋆ₐ[ℂ] ℂ := by
  classical
  exact liftUniversalBilocal (fun _ a ↦ if a = a₀ then (1 : ℂ) else 0)
    (fun _ b ↦ if b = b₀ then (1 : ℂ) else 0) (fun _ c ↦ if c = c₀ then (1 : ℂ) else 0)
    (fun _ _ ↦ by split_ifs <;> simp) (fun _ ↦ by simp) (fun _ _ ↦ by split_ifs <;> simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by split_ifs <;> simp) (fun _ ↦ by simp)
    (fun _ _ _ _ ↦ Commute.all _ _) (fun _ _ _ _ ↦ Commute.all _ _) (fun _ _ _ _ ↦ Commute.all _ _)

/-- `UniversalBilocalCStar` is nontrivial whenever `A`, `B`, `C` are nonempty. -/
instance instNontrivialUniversalBilocal [Nonempty A] [Nonempty B] [Nonempty C] :
    Nontrivial (UniversalBilocalCStar X Y Z A B C) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›; obtain ⟨c₀⟩ := ‹Nonempty C›
  refine ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := ℂ) ?_⟩⟩
  have h := congrArg (deterministicChar (X := X) (Y := Y) (Z := Z) a₀ b₀ c₀) h10; simp at h

/-- Deterministic multiplicative state on `UniversalBilocalCStar` induced by `deterministicChar`. -/
def deterministicState (a₀ : A) (b₀ : B) (c₀ : C) :
    WeakDual ℂ (UniversalBilocalCStar X Y Z A B C) :=
  TauCeti.pullbackFunctional (UniversalBilocalCStar X Y Z A B C) (deterministicChar a₀ b₀ c₀)
    (StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ))

/-- Evaluation of `deterministicState` agrees with `deterministicChar`. -/
@[simp] theorem deterministicState_apply (a₀ : A) (b₀ : B) (c₀ : C)
    (u : UniversalBilocalCStar X Y Z A B C) :
    deterministicState a₀ b₀ c₀ u = deterministicChar a₀ b₀ c₀ u := by
  simp [deterministicState, TauCeti.pullbackFunctional_apply]

/-- `deterministicState a₀ b₀ c₀` belongs to `TauCeti.stateSpace`. -/
theorem deterministicState_mem_stateSpace (a₀ : A) (b₀ : B) (c₀ : C) :
    deterministicState (X := X) (Y := Y) (Z := Z) a₀ b₀ c₀ ∈
      TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C) :=
  TauCeti.mapsTo_pullbackFunctional_stateSpace (deterministicChar a₀ b₀ c₀)
    (TauCeti.stateSpace_complex ▸ Set.mem_singleton _)

/-- Multiplicativity of `deterministicState` on all pairs of elements of `UniversalBilocalCStar`. -/
theorem deterministicState_mul (a₀ : A) (b₀ : B) (c₀ : C)
    (u v : UniversalBilocalCStar X Y Z A B C) :
    deterministicState a₀ b₀ c₀ (u * v) =
      deterministicState a₀ b₀ c₀ u * deterministicState a₀ b₀ c₀ v := by simp [map_mul]
end GeneratorsAndUniversalProperty

/-! ### 2. Local Subalgebras, Word Bases, and Separability -/

section SubalgebrasAndWords
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

/-- Alice's local $C^*$-subalgebra $\mathcal{A} \subseteq \mathcal{D}$. -/
def aliceSubalgebra : StarSubalgebra ℂ (UniversalBilocalCStar X Y Z A B C) :=
  (StarAlgebra.adjoin ℂ
    {u : UniversalBilocalCStar X Y Z A B C | ∃ (x : X) (a : A), u = genA x a}).topologicalClosure
/-- Bob's local $C^*$-subalgebra $\mathcal{B} \subseteq \mathcal{D}$. -/
def bobSubalgebra : StarSubalgebra ℂ (UniversalBilocalCStar X Y Z A B C) :=
  (StarAlgebra.adjoin ℂ
    {u : UniversalBilocalCStar X Y Z A B C | ∃ (y : Y) (b : B), u = genB y b}).topologicalClosure
/-- Charlie's local $C^*$-subalgebra $\mathcal{C} \subseteq \mathcal{D}$. -/
def charlieSubalgebra : StarSubalgebra ℂ (UniversalBilocalCStar X Y Z A B C) :=
  (StarAlgebra.adjoin ℂ
    {u : UniversalBilocalCStar X Y Z A B C | ∃ (z : Z) (c : C), u = genC z c}).topologicalClosure

private def commStarSubalgebra {D : Type*} [CStarAlgebra D] (u : D) : StarSubalgebra ℂ D where
  carrier := {v : D | Commute u v ∧ Commute (star u) v}
  mul_mem' hv₁ hv₂ := ⟨hv₁.1.mul_right hv₂.1, hv₁.2.mul_right hv₂.2⟩
  one_mem' := ⟨Commute.one_right u, Commute.one_right (star u)⟩
  add_mem' hv₁ hv₂ := ⟨hv₁.1.add_right hv₂.1, hv₁.2.add_right hv₂.2⟩
  algebraMap_mem' r := ⟨Algebra.commute_algebraMap_right r u,
    Algebra.commute_algebraMap_right r (star u)⟩
  star_mem' hv := ⟨by simpa using hv.2.star_star, hv.1.star_star⟩

private lemma mem_commStarSubalgebra {D : Type*} [CStarAlgebra D] {u v : D} :
    v ∈ commStarSubalgebra u ↔ Commute u v ∧ Commute (star u) v := Iff.rfl

private lemma isClosed_commStarSubalgebra {D : Type*} [CStarAlgebra D] (w : D) :
    IsClosed (commStarSubalgebra w : Set D) := by
  change IsClosed {v : D | w * v = v * w ∧ star w * v = v * star w}
  exact (isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)).inter
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

private lemma commute_closure_adjoin {D : Type*} [CStarAlgebra D] {S₁ S₂ : Set D}
    (hsa : ∀ u ∈ S₁, star u = u) (hcomm : ∀ u ∈ S₁, ∀ v ∈ S₂, Commute u v) :
    ∀ ⦃u⦄, u ∈ (StarAlgebra.adjoin ℂ S₁).topologicalClosure →
      ∀ ⦃v⦄, v ∈ (StarAlgebra.adjoin ℂ S₂).topologicalClosure → Commute u v := by
  have h₁ (u : D) (hu : u ∈ S₁) ⦃v : D⦄ (hv : v ∈ (StarAlgebra.adjoin ℂ S₂).topologicalClosure) :
      Commute u v := (mem_commStarSubalgebra.mp <| StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le fun w hw ↦ mem_commStarSubalgebra.mpr
      ⟨hcomm u hu w hw, (hsa u hu).symm ▸ hcomm u hu w hw⟩) (isClosed_commStarSubalgebra u) hv).1
  intro u hu v hv
  exact (mem_commStarSubalgebra.mp <| StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le fun w hw ↦ mem_commStarSubalgebra.mpr
      ⟨(h₁ w hw hv).symm, (h₁ w hw (star_mem hv)).symm⟩)
    (isClosed_commStarSubalgebra v) hu).1.symm

/-- Elements of `aliceSubalgebra` and `bobSubalgebra` commute pairwise. -/
theorem commute_of_mem_aliceSubalgebra_bobSubalgebra
    {u v : UniversalBilocalCStar X Y Z A B C} (hu : u ∈ aliceSubalgebra) (hv : v ∈ bobSubalgebra) :
    Commute u v := commute_closure_adjoin (by rintro _ ⟨x, a, rfl⟩; exact star_genA x a)
  (by rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩; exact commute_genA_genB x a y b) hu hv
/-- Elements of `bobSubalgebra` and `charlieSubalgebra` commute pairwise. -/
theorem commute_of_mem_bobSubalgebra_charlieSubalgebra
    {v w : UniversalBilocalCStar X Y Z A B C} (hv : v ∈ bobSubalgebra)
    (hw : w ∈ charlieSubalgebra) : Commute v w :=
  commute_closure_adjoin (by rintro _ ⟨y, b, rfl⟩; exact star_genB y b)
    (by rintro _ ⟨y, b, rfl⟩ _ ⟨z, c, rfl⟩; exact commute_genB_genC y b z c) hv hw
/-- Elements of `charlieSubalgebra` and `aliceSubalgebra` commute pairwise. -/
theorem commute_of_mem_charlieSubalgebra_aliceSubalgebra
    {w u : UniversalBilocalCStar X Y Z A B C} (hw : w ∈ charlieSubalgebra)
    (hu : u ∈ aliceSubalgebra) : Commute w u :=
  commute_closure_adjoin (by rintro _ ⟨z, c, rfl⟩; exact star_genC z c)
    (by rintro _ ⟨z, c, rfl⟩ _ ⟨x, a, rfl⟩; exact commute_genC_genA z c x a) hw hu

/-- Word in Alice's POVM generators indexed by a list of `(setting, outcome)` pairs. -/
def aliceWord (l : List (X × A)) : UniversalBilocalCStar X Y Z A B C :=
  (l.map fun p ↦ genA p.1 p.2).prod
/-- Word in Bob's POVM generators indexed by a list of `(setting, outcome)` pairs. -/
def bobWord (l : List (Y × B)) : UniversalBilocalCStar X Y Z A B C :=
  (l.map fun p ↦ genB p.1 p.2).prod
/-- Word in Charlie's POVM generators indexed by a list of `(setting, outcome)` pairs. -/
def charlieWord (l : List (Z × C)) : UniversalBilocalCStar X Y Z A B C :=
  (l.map fun p ↦ genC p.1 p.2).prod
/-- Explicit list-product formula for `aliceWord`. -/
@[simp] theorem aliceWord_apply (l : List (X × A)) :
    (aliceWord l : UniversalBilocalCStar X Y Z A B C) = (l.map fun p ↦ genA p.1 p.2).prod := by rfl
/-- Explicit list-product formula for `bobWord`. -/
@[simp] theorem bobWord_apply (l : List (Y × B)) :
    (bobWord l : UniversalBilocalCStar X Y Z A B C) = (l.map fun p ↦ genB p.1 p.2).prod := by rfl
/-- Explicit list-product formula for `charlieWord`. -/
@[simp] theorem charlieWord_apply (l : List (Z × C)) :
    (charlieWord l : UniversalBilocalCStar X Y Z A B C) =
      (l.map fun p ↦ genC p.1 p.2).prod := by rfl

private lemma star_list_prod {α D : Type*} [Monoid D] [StarMul D] (f : α → D)
    (hf : ∀ x, star (f x) = f x) (l : List α) : star (l.map f).prod = (l.reverse.map f).prod := by
  induction l with | nil => simp | cons x l ih => simp [star_mul, ih, hf x]

private def spanStarSubalgebra {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {W : Set D} (h1 : (1 : D) ∈ W) (hm : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W)
    (hs : ∀ u ∈ W, star u ∈ W) : StarSubalgebra ℂ D where
  carrier := Submodule.span ℂ W
  one_mem' := Submodule.subset_span h1
  add_mem' ha hb := Submodule.add_mem _ ha hb
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r (Submodule.subset_span h1)
  mul_mem' ha hb := by
    induction ha using Submodule.span_induction with
    | mem u hu =>
      induction hb using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span (hm u hu v hv)
      | zero => simp
      | add _ _ _ _ i₁ i₂ => rw [mul_add]; exact Submodule.add_mem _ i₁ i₂
      | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ i₁ i₂ => rw [add_mul]; exact Submodule.add_mem _ i₁ i₂
    | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  star_mem' ha := by
    induction ha using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span (hs u hu)
    | zero => simp
    | add _ _ _ _ i₁ i₂ => rw [star_add]; exact Submodule.add_mem _ i₁ i₂
    | smul c _ _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih

private lemma mem_spanStarSubalgebra {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    [StarModule ℂ D] {W : Set D} {h1 : (1 : D) ∈ W} {hm : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W}
    {hs : ∀ u ∈ W, star u ∈ W} {x : D} :
    x ∈ spanStarSubalgebra h1 hm hs ↔ x ∈ Submodule.span ℂ W := Iff.rfl

private lemma closure_span_range_word {α D : Type*} [CStarAlgebra D] (f : α → D)
    (hf : ∀ x, star (f x) = f x) :
    closure (Submodule.span ℂ (Set.range fun l : List α ↦ (l.map f).prod) : Set D) =
      ((StarAlgebra.adjoin ℂ (Set.range f)).topologicalClosure : Set D) := by
  rw [StarSubalgebra.topologicalClosure_coe]; congr 1
  let W : Set D := Set.range fun l : List α ↦ (l.map f).prod
  have h1 : (1 : D) ∈ W := ⟨[], rfl⟩
  have hm : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W := by
    rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp⟩
  have hs : ∀ u ∈ W, star u ∈ W := by
    rintro _ ⟨l, rfl⟩; exact ⟨l.reverse, (star_list_prod f hf l).symm⟩
  have hle : StarAlgebra.adjoin ℂ (Set.range f) ≤ spanStarSubalgebra h1 hm hs :=
    StarAlgebra.adjoin_le <| by
      rintro _ ⟨x, rfl⟩; exact (mem_spanStarSubalgebra (h1 := h1) (hm := hm) (hs := hs)).mpr
        (Submodule.subset_span ⟨[x], by simp⟩)
  refine Set.Subset.antisymm
    (Submodule.span_le (p := (StarAlgebra.adjoin ℂ (Set.range f)).toSubmodule).mpr ?_)
    fun z hz ↦ (mem_spanStarSubalgebra (h1 := h1) (hm := hm) (hs := hs)).mp (hle hz)
  rintro _ ⟨l, rfl⟩; change (l.map f).prod ∈ StarAlgebra.adjoin ℂ (Set.range f)
  induction l with
  | nil => exact (StarAlgebra.adjoin ℂ (Set.range f)).one_mem
  | cons x l ih =>
    exact (StarAlgebra.adjoin ℂ (Set.range f)).mul_mem
      (StarAlgebra.subset_adjoin ℂ (Set.range f) ⟨x, rfl⟩) ih

/-- The norm closure of the `ℂ`-span of `aliceWord` equals `aliceSubalgebra`. -/
theorem closure_span_range_aliceWord :
    closure (Submodule.span ℂ
      (Set.range (aliceWord : List (X × A) → UniversalBilocalCStar X Y Z A B C)) :
        Set (UniversalBilocalCStar X Y Z A B C)) =
      (aliceSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) :
        Set (UniversalBilocalCStar X Y Z A B C)) := by
  rw [aliceSubalgebra, show {u : UniversalBilocalCStar X Y Z A B C | ∃ x a, u = genA x a} =
    Set.range fun p : X × A ↦ genA p.1 p.2 by ext; simp [Prod.exists, eq_comm]]
  exact closure_span_range_word _ fun p ↦ star_genA p.1 p.2
/-- The norm closure of the `ℂ`-span of `bobWord` equals `bobSubalgebra`. -/
theorem closure_span_range_bobWord :
    closure (Submodule.span ℂ
      (Set.range (bobWord : List (Y × B) → UniversalBilocalCStar X Y Z A B C)) :
        Set (UniversalBilocalCStar X Y Z A B C)) =
      (bobSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) :
        Set (UniversalBilocalCStar X Y Z A B C)) := by
  rw [bobSubalgebra, show {u : UniversalBilocalCStar X Y Z A B C | ∃ y b, u = genB y b} =
    Set.range fun p : Y × B ↦ genB p.1 p.2 by ext; simp [Prod.exists, eq_comm]]
  exact closure_span_range_word _ fun p ↦ star_genB p.1 p.2
/-- The norm closure of the `ℂ`-span of `charlieWord` equals `charlieSubalgebra`. -/
theorem closure_span_range_charlieWord :
    closure (Submodule.span ℂ
      (Set.range (charlieWord : List (Z × C) → UniversalBilocalCStar X Y Z A B C)) :
        Set (UniversalBilocalCStar X Y Z A B C)) =
      (charlieSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) :
        Set (UniversalBilocalCStar X Y Z A B C)) := by
  rw [charlieSubalgebra, show {u : UniversalBilocalCStar X Y Z A B C | ∃ z c, u = genC z c} =
    Set.range fun p : Z × C ↦ genC p.1 p.2 by ext; simp [Prod.exists, eq_comm]]
  exact closure_span_range_word _ fun p ↦ star_genC p.1 p.2

/-- Every `aliceWord l` lies in `aliceSubalgebra`. -/
theorem aliceWord_mem_aliceSubalgebra (l : List (X × A)) :
    (aliceWord l : UniversalBilocalCStar X Y Z A B C) ∈ aliceSubalgebra := by
  change _ ∈ (aliceSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) :
    Set (UniversalBilocalCStar X Y Z A B C))
  rw [← closure_span_range_aliceWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)]
  exact subset_closure (Submodule.subset_span ⟨l, rfl⟩)
/-- Every `bobWord l` lies in `bobSubalgebra`. -/
theorem bobWord_mem_bobSubalgebra (l : List (Y × B)) :
    (bobWord l : UniversalBilocalCStar X Y Z A B C) ∈ bobSubalgebra := by
  change _ ∈ (bobSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) :
    Set (UniversalBilocalCStar X Y Z A B C))
  rw [← closure_span_range_bobWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)]
  exact subset_closure (Submodule.subset_span ⟨l, rfl⟩)
/-- Every `charlieWord l` lies in `charlieSubalgebra`. -/
theorem charlieWord_mem_charlieSubalgebra (l : List (Z × C)) :
    (charlieWord l : UniversalBilocalCStar X Y Z A B C) ∈ charlieSubalgebra := by
  change _ ∈ (charlieSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) :
    Set (UniversalBilocalCStar X Y Z A B C))
  rw [← closure_span_range_charlieWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)]
  exact subset_closure (Submodule.subset_span ⟨l, rfl⟩)

/-- Linear combinations of products `aliceWord lA * bobWord lB * charlieWord lC` are norm-dense in
`UniversalBilocalCStar`. -/
theorem dense_span_word_triples :
    Dense (Submodule.span ℂ {u : UniversalBilocalCStar X Y Z A B C |
      ∃ (lA : List (X × A)) (lB : List (Y × B)) (lC : List (Z × C)),
        u = aliceWord lA * bobWord lB * charlieWord lC} :
      Set (UniversalBilocalCStar X Y Z A B C)) := by
  let D := UniversalBilocalCStar X Y Z A B C
  let W : Set D := {u | ∃ lA lB lC, u = aliceWord lA * bobWord lB * charlieWord lC}
  have hAB (lA : List (X × A)) (lB : List (Y × B)) :=
    commute_of_mem_aliceSubalgebra_bobSubalgebra (Y := Y) (Z := Z) (C := C)
      (aliceWord_mem_aliceSubalgebra lA) (bobWord_mem_bobSubalgebra lB)
  have hBC (lB : List (Y × B)) (lC : List (Z × C)) :=
    commute_of_mem_bobSubalgebra_charlieSubalgebra (X := X) (A := A)
      (bobWord_mem_bobSubalgebra lB) (charlieWord_mem_charlieSubalgebra lC)
  have hCA (lC : List (Z × C)) (lA : List (X × A)) :=
    commute_of_mem_charlieSubalgebra_aliceSubalgebra (Y := Y) (B := B)
      (charlieWord_mem_charlieSubalgebra lC) (aliceWord_mem_aliceSubalgebra lA)
  have h1 : (1 : D) ∈ W := ⟨[], [], [], by simp⟩
  have hmul : ∀ u ∈ W, ∀ v ∈ W, u * v ∈ W := by
    rintro _ ⟨lA₁, lB₁, lC₁, rfl⟩ _ ⟨lA₂, lB₂, lC₂, rfl⟩
    refine ⟨lA₁ ++ lA₂, lB₁ ++ lB₂, lC₁ ++ lC₂, ?_⟩
    rw [show (aliceWord (lA₁ ++ lA₂) : D) = aliceWord lA₁ * aliceWord lA₂ by simp,
      show (bobWord (lB₁ ++ lB₂) : D) = bobWord lB₁ * bobWord lB₂ by simp,
      show (charlieWord (lC₁ ++ lC₂) : D) = charlieWord lC₁ * charlieWord lC₂ by simp]
    have h₁ : (bobWord lB₁ * charlieWord lC₁ * aliceWord lA₂ : D) =
        aliceWord lA₂ * (bobWord lB₁ * charlieWord lC₁) :=
      (((hAB lA₂ lB₁).mul_right (hCA lC₁ lA₂).symm).symm).eq
    have h₂ : (charlieWord lC₁ * bobWord lB₂ : D) = bobWord lB₂ * charlieWord lC₁ :=
      (hBC lB₂ lC₁).symm.eq
    calc (aliceWord lA₁ * bobWord lB₁ * charlieWord lC₁ *
          (aliceWord lA₂ * bobWord lB₂ * charlieWord lC₂) : D)
      _ = aliceWord lA₁ * (bobWord lB₁ * charlieWord lC₁ * aliceWord lA₂) *
            (bobWord lB₂ * charlieWord lC₂) := by simp only [mul_assoc]
      _ = aliceWord lA₁ * aliceWord lA₂ * (bobWord lB₁ * (charlieWord lC₁ * bobWord lB₂)) *
            charlieWord lC₂ := by rw [h₁]; simp only [mul_assoc]
      _ = _ := by rw [h₂]; simp only [mul_assoc]
  have hst : ∀ u ∈ W, star u ∈ W := by
    rintro _ ⟨lA, lB, lC, rfl⟩; refine ⟨lA.reverse, lB.reverse, lC.reverse, ?_⟩
    rw [star_mul, star_mul,
      show star (aliceWord lA : D) = aliceWord lA.reverse by
        simpa using star_list_prod (fun p : X × A ↦ (genA p.1 p.2 : D)) (fun p ↦ star_genA ..) lA,
      show star (bobWord lB : D) = bobWord lB.reverse by
        simpa using star_list_prod (fun p : Y × B ↦ (genB p.1 p.2 : D)) (fun p ↦ star_genB ..) lB,
      show star (charlieWord lC : D) = charlieWord lC.reverse by
        simpa using star_list_prod (fun p : Z × C ↦ (genC p.1 p.2 : D)) (fun p ↦ star_genC ..) lC,
      (hAB lA.reverse lB.reverse).symm.eq, ← mul_assoc, (hCA lC.reverse lA.reverse).eq, mul_assoc,
      (hBC lB.reverse lC.reverse).symm.eq, mul_assoc]
  have hle : StarAlgebra.adjoin ℂ (Set.range (UniversalStarQuot.gen (BilocalAlgRel X Y Z A B C))) ≤
      (spanStarSubalgebra h1 hmul hst).comap toUniversalBilocal := StarAlgebra.adjoin_le <| by
    rintro _ ⟨g, rfl⟩
    refine (mem_spanStarSubalgebra (h1 := h1) (hm := hmul) (hs := hst)).mpr
      (Submodule.subset_span ?_)
    cases g with
    | alice x a => exact ⟨[(x, a)], [], [], by simp [genA]⟩
    | bob y b => exact ⟨[], [(y, b)], [], by simp [genB]⟩
    | charlie z c => exact ⟨[], [], [(z, c)], by simp [genC]⟩
  refine (bilocalMaxSeminorm X Y Z A B C).denseRange_toCompletionAlgHom.mono ?_
  rintro _ ⟨z, rfl⟩; exact (mem_spanStarSubalgebra (h1 := h1) (hm := hmul) (hs := hst)).mp <|
    hle (by rw [UniversalStarQuot.adjoin_range_gen (BilocalAlgRel X Y Z A B C)]; trivial)

/-- `UniversalBilocalCStar` is norm-separable whenever `X`, `Y`, `Z` are countable. -/
instance instSeparableSpaceUniversalBilocal [Countable X] [Countable Y] [Countable Z] :
    SeparableSpace (UniversalBilocalCStar X Y Z A B C) := by
  let W : Set (UniversalBilocalCStar X Y Z A B C) :=
    Set.range fun t : List (X × A) × List (Y × B) × List (Z × C) ↦
      aliceWord t.1 * bobWord t.2.1 * charlieWord t.2.2
  refine isSeparable_univ_iff.mp ?_
  have hW : {u : UniversalBilocalCStar X Y Z A B C |
      ∃ (lA : List (X × A)) (lB : List (Y × B)) (lC : List (Z × C)),
        u = aliceWord lA * bobWord lB * charlieWord lC} = W := by
    ext; simp [W, Prod.exists, eq_comm]
  rw [← dense_span_word_triples.closure_eq, hW]
  exact ((Set.countable_range _).isSeparable.span (R := ℂ)).closure
end SubalgebrasAndWords

/-! ### 3. Factorized-State Optimization Problem -/

section Optimization
variable {X Y Z A B C : Type u} [Fintype A] [Fintype B] [Fintype C]

/-- Factorized universal states on `UniversalBilocalCStar`: states $\rho \in K(\mathcal{D})$ that
factorize across `aliceSubalgebra` and `charlieSubalgebra`. -/
def IsFactorizedUniversalState (ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)) : Prop :=
  ρ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C) ∧
    ∀ a ∈ aliceSubalgebra, ∀ c ∈ charlieSubalgebra, ρ (a * c) = ρ a * ρ c

/-- Unfolding characterization of `IsFactorizedUniversalState`. -/
@[simp] theorem isFactorizedUniversalState_iff
    {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)} :
    IsFactorizedUniversalState ρ ↔ ρ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C) ∧
      ∀ a ∈ aliceSubalgebra, ∀ c ∈ charlieSubalgebra, ρ (a * c) = ρ a * ρ c := by rfl

private lemma eq_on_closure_span {D : Type*} [CStarAlgebra D] {f g : D →L[ℂ] ℂ} {W : Set D}
    (hW : ∀ w ∈ W, f w = g w) {x : D} (hx : x ∈ closure (Submodule.span ℂ W : Set D)) :
    f x = g x :=
  closure_minimal (Submodule.span_le (p := LinearMap.eqLocus f.toLinearMap g.toLinearMap).mpr hW)
    (isClosed_eq f.continuous g.continuous) hx

/-- Equivalence between `IsFactorizedUniversalState` and factorization on all word pairs
`(aliceWord lA, charlieWord lC)`. -/
theorem isFactorizedUniversalState_iff_words
    {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)} :
    IsFactorizedUniversalState ρ ↔ ρ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C) ∧
      ∀ (lA : List (X × A)) (lC : List (Z × C)),
        ρ (aliceWord lA * charlieWord lC) = ρ (aliceWord lA) * ρ (charlieWord lC) := by
  refine ⟨fun ⟨hρ, hf⟩ ↦ ⟨hρ, fun lA lC ↦ hf _ (aliceWord_mem_aliceSubalgebra lA) _
    (charlieWord_mem_charlieSubalgebra lC)⟩, fun ⟨hρ, hwords⟩ ↦ ⟨hρ, ?_⟩⟩
  let D := UniversalBilocalCStar X Y Z A B C
  have hstep₁ (lC : List (Z × C)) {a : D} (ha : a ∈ aliceSubalgebra) :
      ρ (a * charlieWord lC) = ρ a * ρ (charlieWord lC) := by
    have ha' : a ∈ closure (Submodule.span ℂ (Set.range (aliceWord : List (X × A) → D)) : Set D) :=
      (closure_span_range_aliceWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)).symm ▸ ha
    simpa [mul_comm] using eq_on_closure_span
      (f := (toStrongDual ρ).comp ((ContinuousLinearMap.mul ℂ D).flip (charlieWord lC)))
      (g := ρ (charlieWord lC) • toStrongDual ρ)
      (by rintro _ ⟨lA, rfl⟩; simpa [mul_comm] using hwords lA lC) ha'
  intro a ha c hc
  have hc' : c ∈ closure (Submodule.span ℂ (Set.range (charlieWord : List (Z × C) → D)) : Set D) :=
    (closure_span_range_charlieWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C)).symm ▸ hc
  exact eq_on_closure_span (f := (toStrongDual ρ).comp (ContinuousLinearMap.mul ℂ D a))
    (g := ρ a • toStrongDual ρ) (by rintro _ ⟨lC, rfl⟩; exact hstep₁ lC ha) hc'

/-- Every deterministic state is a factorized universal state. -/
theorem isFactorizedUniversalState_deterministicState (a₀ : A) (b₀ : B) (c₀ : C) :
    IsFactorizedUniversalState (deterministicState (X := X) (Y := Y) (Z := Z) a₀ b₀ c₀) :=
  ⟨deterministicState_mem_stateSpace a₀ b₀ c₀, fun u _ v _ ↦ deterministicState_mul a₀ b₀ c₀ u v⟩

/-- Positivity of every three-party generator product `genA x a * genB y b * genC z c`. -/
theorem tripleGen_nonneg (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
    0 ≤ (genA x a * genB y b * genC z c : UniversalBilocalCStar X Y Z A B C) :=
  (((commute_genC_genA z c x a).symm).mul_left (commute_genB_genC y b z c)).mul_nonneg
    ((commute_genA_genB x a y b).mul_nonneg (genA_nonneg x a) (genB_nonneg y b)) (genC_nonneg z c)

/-- Joint POVM normalization of the three-party generator products. -/
@[simp] theorem sum_tripleGen (x : X) (y : Y) (z : Z) :
    (∑ a : A, ∑ b : B, ∑ c : C,
      (genA x a * genB y b * genC z c : UniversalBilocalCStar X Y Z A B C)) = 1 := by
  simp_rw [← Finset.mul_sum, sum_genC, mul_one, ← Finset.mul_sum, sum_genB, mul_one, sum_genA]

/-- Upper bound `genA x a * genB y b * genC z c ≤ 1` in `UniversalBilocalCStar`. -/
theorem tripleGen_le_one (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
    (genA x a * genB y b * genC z c : UniversalBilocalCStar X Y Z A B C) ≤ 1 := by
  rw [← sum_tripleGen (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) x y z]
  exact (Finset.single_le_sum (fun c' _ ↦ tripleGen_nonneg x y z a b c') (Finset.mem_univ c)).trans
    ((Finset.single_le_sum (fun b' _ ↦ Finset.sum_nonneg fun c' _ ↦ tripleGen_nonneg x y z a b' c')
      (Finset.mem_univ b)).trans (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦
        Finset.sum_nonneg fun c' _ ↦ tripleGen_nonneg x y z a' b' c') (Finset.mem_univ a)))

private lemma state_map_star {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    {σ : WeakDual ℂ E} (hσ : σ ∈ TauCeti.stateSpace E) (u : E) : σ (star u) = star (σ u) := by
  obtain ⟨ω, _, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hσ
  exact map_star ω u

private lemma state_im_zero {E : Type*} [CStarAlgebra E] {σ : WeakDual ℂ E} [PartialOrder E]
    [StarOrderedRing E] (hσ : σ ∈ TauCeti.stateSpace E) {u : E} (hu : IsSelfAdjoint u) :
    (σ u).im = 0 :=
  Complex.conj_eq_iff_im.mp ((state_map_star hσ u).symm.trans (congrArg σ hu.star_eq))

/-- On any state $\rho \in K(\mathcal{D})$, $\rho(A_{a|x} B_{b|y} C_{c|z})$ is real and lies in
`[0, 1]`. -/
theorem state_tripleGen_bounds {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)}
    (hρ : ρ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C))
    (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
    (ρ (genA x a * genB y b * genC z c)).im = 0 ∧
      0 ≤ (ρ (genA x a * genB y b * genC z c)).re ∧
      (ρ (genA x a * genB y b * genC z c)).re ≤ 1 := by
  have hnn := Complex.nonneg_iff.mp
    (TauCeti.map_nonneg_of_mem_stateSpace hρ (tripleGen_nonneg x y z a b c))
  have hsub := Complex.nonneg_iff.mp
    (TauCeti.map_nonneg_of_mem_stateSpace hρ (sub_nonneg.mpr (tripleGen_le_one x y z a b c)))
  have h1 : (ρ (1 - genA x a * genB y b * genC z c)).re =
      1 - (ρ (genA x a * genB y b * genC z c)).re := by
    rw [map_sub, TauCeti.map_one_of_mem_stateSpace hρ]; simp
  exact ⟨hnn.2.symm, hnn.1, by linarith [hsub.1]⟩

/-- Weak-$*$ compactness of the set of factorized universal states. -/
theorem isCompact_factorizedUniversalStates :
    IsCompact {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C) |
      IsFactorizedUniversalState ρ} := by
  refine TauCeti.isCompact_stateSpace.of_isClosed_subset ?_ fun _ h ↦ h.1
  rw [show {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C) | IsFactorizedUniversalState ρ} =
      TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C) ∩
        ⋂ a ∈ aliceSubalgebra, ⋂ c ∈ charlieSubalgebra, {ρ | ρ (a * c) = ρ a * ρ c} by
    ext; simp [IsFactorizedUniversalState]]
  exact TauCeti.isClosed_stateSpace.inter <| isClosed_biInter fun a _ ↦
    isClosed_biInter fun c _ ↦ isClosed_eq (WeakDual.eval_continuous (a * c))
      ((WeakDual.eval_continuous a).mul (WeakDual.eval_continuous c))

/-- Nonemptiness of the set of factorized universal states when `A`, `B`, `C` are nonempty. -/
theorem factorizedUniversalStates_nonempty [Nonempty A] [Nonempty B] [Nonempty C] :
    {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C) | IsFactorizedUniversalState ρ}.Nonempty :=
  let ⟨a₀⟩ := ‹Nonempty A›; let ⟨b₀⟩ := ‹Nonempty B›; let ⟨c₀⟩ := ‹Nonempty C›
  ⟨deterministicState a₀ b₀ c₀, isFactorizedUniversalState_deterministicState a₀ b₀ c₀⟩

section FiniteSettings
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Least-squares objective function comparing universal bilocal moments against `p`. -/
def bilocalObjective (p : X → Y → Z → A → B → C → ℝ)
    (ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)) : ℝ :=
  ∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : A, ∑ b : B, ∑ c : C,
    ((ρ (genA x a * genB y b * genC z c)).re - p x y z a b c) ^ 2

/-- Evaluation formula for `bilocalObjective`. -/
@[simp] theorem bilocalObjective_apply (p : X → Y → Z → A → B → C → ℝ)
    (ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)) :
    bilocalObjective p ρ = ∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : A, ∑ b : B, ∑ c : C,
      ((ρ (genA x a * genB y b * genC z c)).re - p x y z a b c) ^ 2 := by rfl

/-- Nonnegativity of `bilocalObjective p ρ`. -/
theorem bilocalObjective_nonneg (p : X → Y → Z → A → B → C → ℝ)
    (ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)) : 0 ≤ bilocalObjective p ρ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Complex squared deviation of a state on `genA x a * genB y b * genC z c` equals the real
squared deviation cast to `ℂ`. -/
theorem complex_sum_sq_eq_bilocalObjective (p : X → Y → Z → A → B → C → ℝ)
    {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)}
    (hρ : ρ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)) :
    (∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : A, ∑ b : B, ∑ c : C,
      (ρ (genA x a * genB y b * genC z c) - (p x y z a b c : ℂ)) ^ 2) =
        (bilocalObjective p ρ : ℂ) := by
  simp only [bilocalObjective_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have him := (state_tripleGen_bounds hρ x y z a b c).1
  rw [show ρ (genA x a * genB y b * genC z c) = ((ρ (genA x a * genB y b * genC z c)).re : ℂ) by
    apply Complex.ext <;> simp [him]]; norm_cast

/-- Optimal value $f^*$ of the factorized-state optimization problem on `UniversalBilocalCStar`. -/
def bilocalOptVal (p : X → Y → Z → A → B → C → ℝ) : ℝ :=
  sInf (bilocalObjective p '' {ρ | IsFactorizedUniversalState ρ})

/-- Definitional `sInf` formula for `bilocalOptVal`. -/
theorem bilocalOptVal_def (p : X → Y → Z → A → B → C → ℝ) :
    bilocalOptVal (A := A) (B := B) (C := C) p =
      sInf (bilocalObjective p '' {ρ | IsFactorizedUniversalState ρ}) := by rfl

private lemma continuous_sum_univ {α W M : Type*} [Fintype α] [TopologicalSpace W]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {f : α → W → M}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun w ↦ ∑ i : α, f i w) := by
  classical
  refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi ih ↦ ?_
  rw [show (fun w : W ↦ ∑ j ∈ insert i s, f j w) = fun w ↦ f i w + ∑ j ∈ s, f j w from
    funext fun _ ↦ Finset.sum_insert hi]; exact (hf i).add ih

/-- Weak-$*$ continuity of `bilocalObjective p`. -/
theorem continuous_bilocalObjective (p : X → Y → Z → A → B → C → ℝ) :
    Continuous (bilocalObjective (A := A) (B := B) (C := C) p) := by
  rw [funext (bilocalObjective_apply p)]
  exact continuous_sum_univ fun _ ↦ continuous_sum_univ fun _ ↦ continuous_sum_univ fun _ ↦
    continuous_sum_univ fun _ ↦ continuous_sum_univ fun _ ↦ continuous_sum_univ fun _ ↦
      ((Complex.continuous_re.comp (WeakDual.eval_continuous _)).sub continuous_const).pow 2

/-- Nonnegativity of `bilocalOptVal p`. -/
theorem bilocalOptVal_nonneg (p : X → Y → Z → A → B → C → ℝ) :
    0 ≤ bilocalOptVal (A := A) (B := B) (C := C) p := by
  rw [bilocalOptVal_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨ρ, _, rfl⟩; exact bilocalObjective_nonneg p ρ

/-- Any factorized universal state upper-bounds `bilocalOptVal p`. -/
theorem bilocalOptVal_le (p : X → Y → Z → A → B → C → ℝ)
    {ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)} (hρ : IsFactorizedUniversalState ρ) :
    bilocalOptVal p ≤ bilocalObjective p ρ :=
  csInf_le ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact bilocalObjective_nonneg p σ⟩ ⟨ρ, hρ, rfl⟩

/-- Attainment of the minimum in `bilocalOptVal p` by a factorized universal state. -/
theorem exists_isLeast_bilocalOptVal [Nonempty A] [Nonempty B] [Nonempty C]
    (p : X → Y → Z → A → B → C → ℝ) :
    ∃ ρ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C),
      IsFactorizedUniversalState ρ ∧ bilocalObjective p ρ = bilocalOptVal p := by
  obtain ⟨ρ, hρ, hmin⟩ := isCompact_factorizedUniversalStates.exists_isMinOn
    factorizedUniversalStates_nonempty (continuous_bilocalObjective p).continuousOn
  refine ⟨ρ, hρ, le_antisymm ?_ (bilocalOptVal_le p hρ)⟩; rw [bilocalOptVal_def]
  exact le_csInf (factorizedUniversalStates_nonempty.image _)
    (by rintro _ ⟨σ, hσ, rfl⟩; exact hmin hσ)
end FiniteSettings
end Optimization

/-! ### 4. Polarization Operators and Two-Qubit Word Counterexample -/

section Polarization

private lemma productStatePow_pair {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] {n : ℕ} (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    {i j : Fin n} (hij : i ≠ j) (u v : D) :
    productStatePow n σ hσ (includeCopy i u * includeCopy j v) = σ u * σ v := by
  let f : Fin n → D := fun k ↦ if k = i then u else v
  have hs : prodIncludeCopy (({j} : Finset (Fin n)).cons i (by simpa using hij)) f =
      includeCopy i u * includeCopy j v := by
    rw [prodIncludeCopy_cons, prodIncludeCopy_singleton]; simp [f, hij.symm]
  rw [← hs, productState_prod_includeCopy, Finset.prod_cons, Finset.prod_singleton]
  simp [f, hij.symm]

private lemma productStatePow_quad {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) (u₀ u₁ u₂ u₃ : D) :
    productStatePow 4 σ hσ (includeCopy (0 : Fin 4) u₀ * includeCopy (1 : Fin 4) u₁ *
      includeCopy (2 : Fin 4) u₂ * includeCopy (3 : Fin 4) u₃) = σ u₀ * σ u₁ * σ u₂ * σ u₃ := by
  let s₀ : Finset (Fin 4) := ((({3} : Finset (Fin 4)).cons 2 (by decide)).cons 1
    (by decide)).cons 0 (by decide)
  have hs : prodIncludeCopy s₀ ![u₀, u₁, u₂, u₃] = includeCopy (0 : Fin 4) u₀ *
      includeCopy (1 : Fin 4) u₁ * includeCopy (2 : Fin 4) u₂ * includeCopy (3 : Fin 4) u₃ := by
    rw [prodIncludeCopy_cons, prodIncludeCopy_cons, prodIncludeCopy_cons, prodIncludeCopy_singleton]
    simp only [mul_assoc]; rfl
  rw [← hs, productState_prod_includeCopy]
  simp only [s₀, Finset.prod_cons, Finset.prod_singleton, mul_assoc]; rfl

section ObjectiveElem
variable {X Y Z A B C : Type u} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
  [Fintype C]

/-- Polarized objective operator $y_0 \in \mathcal{D}^{\otimes_{\max} 2}$. -/
def objectiveElem (p : X → Y → Z → A → B → C → ℝ) :
    MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 2 :=
  ∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : A, ∑ b : B, ∑ c : C,
    (includeCopy (0 : Fin 2) (genA x a * genB y b * genC z c) *
        includeCopy (1 : Fin 2) (genA x a * genB y b * genC z c) -
      ((2 * p x y z a b c : ℝ) : ℂ) • includeCopy (0 : Fin 2) (genA x a * genB y b * genC z c) +
      ((p x y z a b c ^ 2 : ℝ) : ℂ) • 1)

/-- Definitional formula for `objectiveElem`. -/
theorem objectiveElem_def (p : X → Y → Z → A → B → C → ℝ) :
    objectiveElem (A := A) (B := B) (C := C) p =
      ∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : A, ∑ b : B, ∑ c : C,
        (includeCopy (0 : Fin 2) (genA x a * genB y b * genC z c) *
            includeCopy (1 : Fin 2) (genA x a * genB y b * genC z c) -
          ((2 * p x y z a b c : ℝ) : ℂ) •
            includeCopy (0 : Fin 2) (genA x a * genB y b * genC z c) +
          ((p x y z a b c ^ 2 : ℝ) : ℂ) • 1) := by rfl

/-- `objectiveElem p` is self-adjoint in `MaxTensorPow D 2`. -/
theorem isSelfAdjoint_objectiveElem (p : X → Y → Z → A → B → C → ℝ) :
    IsSelfAdjoint (objectiveElem (A := A) (B := B) (C := C) p) := by
  rw [IsSelfAdjoint, objectiveElem_def]; simp only [star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  let m : UniversalBilocalCStar X Y Z A B C := genA x a * genB y b * genC z c
  have hm : star m = m := (IsSelfAdjoint.of_nonneg (tripleGen_nonneg x y z a b c)).star_eq
  simp only [m, star_add, star_sub, star_mul, star_smul, star_one, ← map_star, hm,
    (commute_includeCopy (by decide : (1 : Fin 2) ≠ 0) m m).eq, Complex.star_def,
    Complex.conj_ofReal]

/-- Every state on `MaxTensorPow D 2` evaluates `objectiveElem p` to a real number. -/
theorem state_objectiveElem_im (p : X → Y → Z → A → B → C → ℝ)
    {ρ : WeakDual ℂ (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 2)}
    (hρ : ρ ∈ TauCeti.stateSpace (MaxTensorPow (UniversalBilocalCStar X Y Z A B C) 2)) :
    (ρ (objectiveElem p)).im = 0 := state_im_zero hρ (isSelfAdjoint_objectiveElem p)

/-- Evaluating `productStatePow 2 σ hσ` on `objectiveElem p` recovers `bilocalObjective p σ`. -/
@[simp] theorem productStatePow_objectiveElem (p : X → Y → Z → A → B → C → ℝ)
    (σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C))
    (hσ : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C)) :
    productStatePow 2 σ hσ (objectiveElem p) = (bilocalObjective p σ : ℂ) := by
  refine (?_ : productStatePow 2 σ hσ (objectiveElem p) = _).trans
    (complex_sum_sq_eq_bilocalObjective p hσ)
  rw [objectiveElem]; simp only [map_sum]
  have h1 : productStatePow 2 σ hσ 1 = 1 :=
    TauCeti.map_one_of_mem_stateSpace (productState_mem_stateSpace (ι := Fin 2) σ hσ)
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_add, map_sub, map_smul, map_smul, productStatePow_pair σ hσ (by decide),
    productState_includeCopy σ hσ, h1, smul_eq_mul, smul_eq_mul]; push_cast; ring
end ObjectiveElem

/-- Literal four-copy polarization element $y_{ac} \in D^{\otimes_{\max} 4}$ of the quadratic
factorization polynomial $(\sigma(ac) - \sigma(a)\sigma(c))^2$. -/
def factorizationElem {D : Type u} [CStarAlgebra D] (a c : D) : MaxTensorPow D 4 :=
  includeCopy (0 : Fin 4) a * includeCopy (0 : Fin 4) c * includeCopy (1 : Fin 4) a *
      includeCopy (1 : Fin 4) c -
    (2 : ℂ) • (includeCopy (0 : Fin 4) a * includeCopy (0 : Fin 4) c * includeCopy (1 : Fin 4) a *
      includeCopy (2 : Fin 4) c) +
    includeCopy (0 : Fin 4) a * includeCopy (1 : Fin 4) c * includeCopy (2 : Fin 4) a *
      includeCopy (3 : Fin 4) c

/-- Explicit formula for `factorizationElem`. -/
theorem factorizationElem_def {D : Type u} [CStarAlgebra D] (a c : D) :
    factorizationElem a c = includeCopy (0 : Fin 4) a * includeCopy (0 : Fin 4) c *
      includeCopy (1 : Fin 4) a * includeCopy (1 : Fin 4) c -
      (2 : ℂ) • (includeCopy (0 : Fin 4) a * includeCopy (0 : Fin 4) c *
        includeCopy (1 : Fin 4) a * includeCopy (2 : Fin 4) c) +
      includeCopy (0 : Fin 4) a * includeCopy (1 : Fin 4) c * includeCopy (2 : Fin 4) a *
        includeCopy (3 : Fin 4) c := by rfl

/-- Evaluating `productStatePow 4 σ hσ` on `factorizationElem a c` yields
`(σ (a * c) - σ a * σ c) ^ 2`. -/
@[simp] theorem productStatePow_factorizationElem {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) (a c : D) :
    productStatePow 4 σ hσ (factorizationElem a c) = (σ (a * c) - σ a * σ c) ^ 2 := by
  rw [factorizationElem_def,
    show includeCopy (0 : Fin 4) a * includeCopy (0 : Fin 4) c * includeCopy (1 : Fin 4) a *
      includeCopy (1 : Fin 4) c = includeCopy 0 (a * c) * includeCopy 1 (a * c) by
      simp [map_mul, mul_assoc],
    show includeCopy (0 : Fin 4) a * includeCopy (0 : Fin 4) c * includeCopy (1 : Fin 4) a *
      includeCopy (2 : Fin 4) c = includeCopy 0 (a * c) * includeCopy 1 a * includeCopy 2 c *
      includeCopy 3 1 by simp [map_mul, map_one],
    map_add, map_sub, map_smul, productStatePow_pair σ hσ (by decide) (a * c) (a * c),
    productStatePow_quad σ hσ (a * c) a c 1, productStatePow_quad σ hσ a c a c,
    TauCeti.map_one_of_mem_stateSpace hσ, smul_eq_mul]; ring

/-- When `a` and `c` are commuting self-adjoint operators, `productStatePow 4 σ hσ` evaluates
`factorizationElem a c` to a nonnegative real number that vanishes iff `σ (a * c) = σ a * σ c`. -/
theorem productStatePow_factorizationElem_of_isSelfAdjoint {D : Type u} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    {a c : D} (ha : IsSelfAdjoint a) (hc : IsSelfAdjoint c) (hac : Commute a c) :
    (productStatePow 4 σ hσ (factorizationElem a c)).im = 0 ∧
      0 ≤ (productStatePow 4 σ hσ (factorizationElem a c)).re ∧
      ((productStatePow 4 σ hσ (factorizationElem a c)).re = 0 ↔ σ (a * c) = σ a * σ c) := by
  have hac_sa : IsSelfAdjoint (a * c) := by
    rw [IsSelfAdjoint, star_mul, ha.star_eq, hc.star_eq, hac.symm.eq]
  have him : (σ (a * c) - σ a * σ c).im = 0 := by
    simp [state_im_zero hσ hac_sa, state_im_zero hσ ha, state_im_zero hσ hc]
  have hz : σ (a * c) - σ a * σ c = ((σ (a * c) - σ a * σ c).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [productStatePow_factorizationElem σ hσ a c, hz, ← Complex.ofReal_pow]
  refine ⟨Complex.ofReal_im _, Complex.ofReal_re _ ▸ sq_nonneg _, ?_⟩
  rw [Complex.ofReal_re, sq_eq_zero_iff]
  exact ⟨fun hre ↦ sub_eq_zero.mp (by rw [hz, hre, Complex.ofReal_zero]),
    fun heq ↦ by rw [sub_eq_zero.mpr heq, Complex.zero_re]⟩

/-- Hermitian four-copy polarization element $y_{ac}^{\mathrm{sa}} \in D^{\otimes_{\max} 4}$
representing $\|\sigma(ac) - \sigma(a)\sigma(c)\|^2$ on all elements $a, c \in D$. -/
def hermitianFactorizationElem {D : Type u} [CStarAlgebra D] (a c : D) : MaxTensorPow D 4 :=
  let d₀₁ := includeCopy (0 : Fin 4) a * includeCopy 0 c - includeCopy 0 a * includeCopy 1 c
  let d₂₃ := includeCopy (2 : Fin 4) a * includeCopy 2 c - includeCopy 2 a * includeCopy 3 c
  (1 / 2 : ℂ) • (star d₀₁ * d₂₃ + star d₂₃ * d₀₁)

/-- Definitional formula for `hermitianFactorizationElem`. -/
theorem hermitianFactorizationElem_def {D : Type u} [CStarAlgebra D] (a c : D) :
    let d₀₁ := includeCopy (0 : Fin 4) a * includeCopy 0 c - includeCopy 0 a * includeCopy 1 c
    let d₂₃ := includeCopy (2 : Fin 4) a * includeCopy 2 c - includeCopy 2 a * includeCopy 3 c
    hermitianFactorizationElem a c = (1 / 2 : ℂ) • (star d₀₁ * d₂₃ + star d₂₃ * d₀₁) := by rfl

/-- `hermitianFactorizationElem a c` is self-adjoint for all `a, c : D`. -/
theorem isSelfAdjoint_hermitianFactorizationElem {D : Type u} [CStarAlgebra D] (a c : D) :
    IsSelfAdjoint (hermitianFactorizationElem a c) := by
  dsimp [IsSelfAdjoint, hermitianFactorizationElem]
  rw [star_smul, star_add, star_mul, star_mul, star_star, star_star, add_comm]; congr 1; simp

/-- Every state on `MaxTensorPow D 4` evaluates `hermitianFactorizationElem a c` to a real
number. -/
theorem state_hermitianFactorizationElem_im {D : Type u} [CStarAlgebra D]
    {ρ : WeakDual ℂ (MaxTensorPow D 4)} (hρ : ρ ∈ TauCeti.stateSpace (MaxTensorPow D 4))
    (a c : D) : (ρ (hermitianFactorizationElem a c)).im = 0 :=
  state_im_zero hρ (isSelfAdjoint_hermitianFactorizationElem a c)

/-- Evaluating `productStatePow 4 σ hσ` on `hermitianFactorizationElem a c` yields
`‖σ (a * c) - σ a * σ c‖ ^ 2` for arbitrary `a, c : D`. -/
@[simp] theorem productStatePow_hermitianFactorizationElem {D : Type u} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (a c : D) :
    productStatePow 4 σ hσ (hermitianFactorizationElem a c) =
      (‖σ (a * c) - σ a * σ c‖ ^ 2 : ℂ) := by
  let d₀₁ : MaxTensorPow D 4 := includeCopy 0 (a * c) - includeCopy 0 a * includeCopy 1 c
  let d₂₃ : MaxTensorPow D 4 := includeCopy 2 (a * c) - includeCopy 2 a * includeCopy 3 c
  have hd : hermitianFactorizationElem a c =
      (1 / 2 : ℂ) • (star d₀₁ * d₂₃ + star (star d₀₁ * d₂₃)) := by
    simp only [hermitianFactorizationElem, d₀₁, d₂₃, map_mul, star_mul, star_star]
  have hst₀₁ : star d₀₁ =
      includeCopy 0 (star (a * c)) - includeCopy 0 (star a) * includeCopy 1 (star c) := by
    simp only [d₀₁, star_sub, star_mul, ← map_star]
    rw [(commute_includeCopy (by decide : (1 : Fin 4) ≠ 0) (star c) (star a)).eq]
  have hmul₁ : productStatePow 4 σ hσ (star d₀₁ * d₂₃) =
      star (σ (a * c) - σ a * σ c) * (σ (a * c) - σ a * σ c) := by
    rw [hst₀₁]; simp only [d₂₃, sub_mul, mul_sub, ← mul_assoc, map_sub]
    rw [show includeCopy (0 : Fin 4) (star (a * c)) * includeCopy 2 a * includeCopy 3 c =
        includeCopy 0 (star (a * c)) * includeCopy 1 1 * includeCopy 2 a * includeCopy 3 c by
        simp [map_one],
      show includeCopy (0 : Fin 4) (star a) * includeCopy 1 (star c) * includeCopy 2 (a * c) =
        includeCopy 0 (star a) * includeCopy 1 (star c) * includeCopy 2 (a * c) * includeCopy 3 1 by
        simp [map_one],
      productStatePow_pair σ hσ (by decide) (star (a * c)) (a * c),
      productStatePow_quad σ hσ (star (a * c)) 1 a c,
      productStatePow_quad σ hσ (star a) (star c) (a * c) 1,
      productStatePow_quad σ hσ (star a) (star c) a c, TauCeti.map_one_of_mem_stateSpace hσ,
      state_map_star hσ (a * c), state_map_star hσ a, state_map_star hσ c]
    simp only [star_sub, star_mul]; ring
  rw [hd, map_smul, map_add, state_map_star (productState_mem_stateSpace (ι := Fin 4) σ hσ), hmul₁,
    star_mul, star_star, smul_eq_mul, Complex.star_def, Complex.conj_mul']; ring

/-- Nonnegativity and vanishing characterization of `hermitianFactorizationElem` on product states
for arbitrary `a, c : D`. -/
theorem productStatePow_hermitianFactorizationElem_re {D : Type u} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (σ : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D)
    (a c : D) :
    (productStatePow 4 σ hσ (hermitianFactorizationElem a c)).re = ‖σ (a * c) - σ a * σ c‖ ^ 2 ∧
    0 ≤ (productStatePow 4 σ hσ (hermitianFactorizationElem a c)).re ∧
    ((productStatePow 4 σ hσ (hermitianFactorizationElem a c)).re = 0 ↔ σ (a * c) = σ a * σ c) := by
  rw [productStatePow_hermitianFactorizationElem σ hσ a c, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _, by rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]⟩

private abbrev TwoQubitH : Type := EuclideanSpace ℂ (Fin 2 × Fin 2)

private lemma nonneg_of_star_mul_self {E : Type*} [Ring E] [StarRing E] [PartialOrder E]
    [StarOrderedRing E] {u : E} (hs : star u = u) (hi : u * u = u) : 0 ≤ u :=
  calc (0 : E) ≤ star u * u := star_mul_self_nonneg u
    _ = u := by rw [hs, hi]

private lemma proj_nonneg {E : Type*} [Ring E] [StarRing E] [PartialOrder E] [StarOrderedRing E]
    {u : E} (hs : star u = u) (hi : u * u = u) : 0 ≤ u ∧ 0 ≤ 1 - u :=
  ⟨nonneg_of_star_mul_self hs hi, nonneg_of_star_mul_self (by simp [hs])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero])⟩

private def twoQubitPairState (v₁ v₂ : TwoQubitH) : WeakDual ℂ (TwoQubitH →L[ℂ] TwoQubitH) :=
  StrongDual.toWeakDual
    { toFun T := (1 / 4 : ℂ) * (⟪v₁, T v₁⟫_ℂ + ⟪v₂, T v₂⟫_ℂ)
      map_add' S T := (by simp only [add_apply, inner_add_right]; ring)
      map_smul' c T := (by
        simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring)
      cont := continuous_const.mul
        ((continuous_const.inner (ContinuousLinearMap.apply ℂ _ v₁).continuous).add
          (continuous_const.inner (ContinuousLinearMap.apply ℂ _ v₂).continuous)) }

private lemma twoQubitPairState_mem (v₁ v₂ : TwoQubitH) (hnorm : ⟪v₁, v₁⟫_ℂ + ⟪v₂, v₂⟫_ℂ = 4) :
    twoQubitPairState v₁ v₂ ∈ TauCeti.stateSpace (TwoQubitH →L[ℂ] TwoQubitH) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]; refine ⟨fun T hT ↦ ?_, ?_⟩
  · rw [StarOrderedRing.nonneg_iff] at hT; induction hT using AddSubmonoid.closure_induction with
    | mem _ hS =>
      obtain ⟨S, rfl⟩ := hS
      change 0 ≤ (1 / 4 : ℂ) * (⟪v₁, (star S * S) v₁⟫_ℂ + ⟪v₂, (star S * S) v₂⟫_ℂ)
      have hadj (v : TwoQubitH) : ⟪v, (star S * S) v⟫_ℂ = ((‖S v‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪v, (star S) (S v)⟫_ℂ = _; rw [ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hadj v₁, hadj v₂, show (1 / 4 : ℂ) * (((‖S v₁‖ ^ 2 : ℝ) : ℂ) + ((‖S v₂‖ ^ 2 : ℝ) : ℂ)) =
        (((1 / 4 : ℝ) * (‖S v₁‖ ^ 2 + ‖S v₂‖ ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; positivity, (Complex.ofReal_im _).symm⟩
    | zero => change (0 : ℂ) ≤ (1 / 4 : ℂ) * (⟪v₁, 0⟫_ℂ + ⟪v₂, 0⟫_ℂ); simp
    | add x y _ _ ihx ihy => exact (map_add (twoQubitPairState v₁ v₂) x y).symm ▸ add_nonneg ihx ihy
  · change (1 / 4 : ℂ) * (⟪v₁, v₁⟫_ℂ + ⟪v₂, v₂⟫_ℂ) = 1; rw [hnorm]; norm_num

/-- **Counterexample to nonnegativity of `factorizationElem` on POVM words**: on
`UniversalBilocalCStar (Fin 2) Unit Unit (Fin 2) (Fin 2) (Fin 2)` with
`a = aliceWord [(0, 0), (1, 0)]` and `c = charlieWord [((), 0)]`, there exist states `σ, σ'` and
a symmetric convex combination `ω` of their four-copy product states such that
`σ (a * c) - σ a * σ c = (1 / 8 : ℂ) * Complex.I`,
`(productStatePow 4 σ hσ (factorizationElem a c)).re = -1 / 64 < 0`, and
`ω (factorizationElem a c) = 0` while neither `σ` nor `σ'` factorizes on `(a, c)`. -/
theorem exists_factorizationElem_productState_re_neg :
    let D := UniversalBilocalCStar (Fin 2) Unit Unit (Fin 2) (Fin 2) (Fin 2)
    let a : D := aliceWord [(0, 0), (1, 0)]
    let c : D := charlieWord [((), 0)]
    ∃ (σ σ' : WeakDual ℂ D) (hσ : σ ∈ TauCeti.stateSpace D) (hσ' : σ' ∈ TauCeti.stateSpace D),
      σ (a * c) - σ a * σ c = (1 / 8 : ℂ) * Complex.I ∧
      (productStatePow 4 σ hσ (factorizationElem a c)).re = -1 / 64 ∧
      σ' (a * c) - σ' a * σ' c = 1 / 8 ∧
      ∃ ω ∈ TauCeti.stateSpace (MaxTensorPow D 4),
        ω = (1 / 2 : ℝ) • productStatePow 4 σ hσ + (1 / 2 : ℝ) • productStatePow 4 σ' hσ' ∧
        (∀ (π : Equiv.Perm (Fin 4)) (x : MaxTensorPow D 4), ω (permAut π x) = ω x) ∧
        ω (factorizationElem a c) = 0 ∧ σ (a * c) ≠ σ a * σ c ∧ σ' (a * c) ≠ σ' a * σ' c ∧
        ω (hermitianFactorizationElem a c) = 1 / 64 := by
  intro D a c
  let ψ := Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)
  let mA0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p = q ∧ p.1 = 0 then 1 else 0
  let mAp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then (1 / 2 : ℂ) else 0
  let mC0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p = q ∧ p.2 = 0 then 1 else 0
  let mA0p : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ p.2 = q.2 then (1 / 2 : ℂ) else 0
  let mAC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p = (0, 0) ∧ q.2 = 0 then (1 / 2 : ℂ) else 0
  have hmA0 : 0 ≤ ψ mA0 ∧ 0 ≤ 1 - ψ mA0 := proj_nonneg
    (by rw [← map_star]; congr 1; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [mA0])
    (by rw [← map_mul]; congr 1; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases j₁ <;>
          fin_cases i₂ <;> fin_cases j₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, mA0])
  have hmAp : 0 ≤ ψ mAp ∧ 0 ≤ 1 - ψ mAp := proj_nonneg
    (by rw [← map_star]; congr 1; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [mAp])
    (by rw [← map_mul]; congr 1; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases j₁ <;>
          fin_cases i₂ <;> fin_cases j₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, mAp])
  have hmC0 : 0 ≤ ψ mC0 ∧ 0 ≤ 1 - ψ mC0 := proj_nonneg
    (by rw [← map_star]; congr 1; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [mC0])
    (by rw [← map_mul]; congr 1; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases j₁ <;>
          fin_cases i₂ <;> fin_cases j₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, mC0])
  have hAC00 : Commute (ψ mA0) (ψ mC0) := Commute.map (by
    rw [Commute, SemiconjBy]; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases j₁ <;>
      fin_cases i₂ <;> fin_cases j₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, mA0, mC0]) ψ
  have hACp0 : Commute (ψ mAp) (ψ mC0) := Commute.map (by
    rw [Commute, SemiconjBy]; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases j₁ <;>
      fin_cases i₂ <;> fin_cases j₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, mAp, mC0]) ψ
  let EA : Fin 2 → Fin 2 → (TwoQubitH →L[ℂ] TwoQubitH) := fun x out ↦
    if x = 0 then (if out = 0 then ψ mA0 else 1 - ψ mA0)
    else (if out = 0 then ψ mAp else 1 - ψ mAp)
  let EB : Unit → Fin 2 → (TwoQubitH →L[ℂ] TwoQubitH) := fun _ _ ↦ (1 / 2 : ℝ) • 1
  let EC : Unit → Fin 2 → (TwoQubitH →L[ℂ] TwoQubitH) := fun _ out ↦
    if out = 0 then ψ mC0 else 1 - ψ mC0
  have hCA : ∀ z o₁ x o₂, Commute (EC z o₁) (EA x o₂) := fun _ o₁ x o₂ ↦ by
    have hc {u v : TwoQubitH →L[ℂ] TwoQubitH} (h : Commute v u) :
        Commute u v ∧ Commute u (1 - v) ∧ Commute (1 - u) v ∧ Commute (1 - u) (1 - v) :=
      ⟨h.symm, (Commute.one_right u).sub_right h.symm, (Commute.one_left v).sub_left h.symm,
        ((Commute.one_left _).sub_left (Commute.one_right u)).sub_right
          ((Commute.one_left v).sub_left h.symm)⟩
    dsimp [EA, EC]; split_ifs; exacts [(hc hAC00).1, (hc hAC00).2.1, (hc hACp0).1,
      (hc hACp0).2.1, (hc hAC00).2.2.1, (hc hAC00).2.2.2, (hc hACp0).2.2.1, (hc hACp0).2.2.2]
  have hmA0p : mA0 * mAp = mA0p := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, mA0, mAp, mA0p]
  have hmAC : mA0p * mC0 = mAC := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mA0p, mC0, mAC]
  let Φ := liftUniversalBilocal EA EB EC
    (fun x o ↦ by dsimp [EA]; split_ifs; exacts [hmA0.1, hmA0.2, hmAp.1, hmAp.2])
    (fun x ↦ by fin_cases x <;> simp [EA, Fin.sum_univ_two])
    (fun _ _ ↦ smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
      (zero_le_one : (0 : TwoQubitH →L[ℂ] _) ≤ 1))
    (fun _ ↦ by simp only [EB, Fin.sum_univ_two, ← add_smul]; norm_num)
    (fun _ o ↦ by dsimp [EC]; split_ifs; exacts [hmC0.1, hmC0.2])
    (fun _ ↦ by simp [EC, Fin.sum_univ_two])
    (fun x o _ _ ↦ (Commute.one_right (EA x o)).smul_right (1 / 2 : ℝ))
    (fun _ _ z o ↦ (Commute.one_left (EC z o)).smul_left (1 / 2 : ℝ)) hCA
  have hΦa : Φ a = ψ mA0p := by
    rw [show a = genA 0 0 * genA 1 0 by simp [a], map_mul,
      liftUniversalBilocal_genA, liftUniversalBilocal_genA]
    change ψ mA0 * ψ mAp = ψ mA0p; rw [← map_mul, hmA0p]
  have hΦc : Φ c = ψ mC0 := by rw [show c = genC () 0 by simp [c], liftUniversalBilocal_genC]; rfl
  have hin (u : Fin 2 × Fin 2 → ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      ⟪WithLp.toLp 2 u, ψ M (WithLp.toLp 2 u)⟫_ℂ = ∑ i : Fin 2, ∑ j : Fin 2,
        (∑ k : Fin 2, ∑ l : Fin 2, M (i, j) (k, l) * u (k, l)) * star (u (i, j)) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hst_u (u : ℂ) (hu : u * (starRingEnd ℂ) u = 1) :
      ∃ (τ : WeakDual ℂ D), τ ∈ TauCeti.stateSpace D ∧ τ (a * c) - τ a * τ c = (1 / 8 : ℂ) * u := by
    let f₁ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 0) then u else 0
    let f₂ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 1) then -u else 0
    let v₁ : TwoQubitH := WithLp.toLp 2 f₁; let v₂ : TwoQubitH := WithLp.toLp 2 f₂
    have hn : ⟪v₁, v₁⟫_ℂ + ⟪v₂, v₂⟫_ℂ = 4 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      suffices 1 + u * (starRingEnd ℂ) u + (1 + u * (starRingEnd ℂ) u) = 4 by
        simpa [v₁, v₂, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, f₁, f₂]
      rw [hu]; norm_num
    refine ⟨TauCeti.pullbackFunctional D Φ (twoQubitPairState v₁ v₂),
      TauCeti.mapsTo_pullbackFunctional_stateSpace Φ (twoQubitPairState_mem v₁ v₂ hn), ?_⟩
    simp only [TauCeti.pullbackFunctional_apply, map_mul, hΦa, hΦc, ← map_mul ψ, hmAC]
    change (1 / 4 : ℂ) * (⟪v₁, ψ mAC v₁⟫_ℂ + ⟪v₂, ψ mAC v₂⟫_ℂ) -
      ((1 / 4 : ℂ) * (⟪v₁, ψ mA0p v₁⟫_ℂ + ⟪v₂, ψ mA0p v₂⟫_ℂ)) *
        ((1 / 4 : ℂ) * (⟪v₁, ψ mC0 v₁⟫_ℂ + ⟪v₂, ψ mC0 v₂⟫_ℂ)) = _
    suffices 4⁻¹ * (2⁻¹ + 2⁻¹ * u) -
        4⁻¹ * (2⁻¹ + 2⁻¹ * u + (2⁻¹ + -(2⁻¹ * u))) * (4⁻¹ * (1 + u * (starRingEnd ℂ) u)) =
        8⁻¹ * u by
      simpa [v₁, v₂, hin, Fin.sum_univ_two, mAC, mA0p, mC0, f₁, f₂]
    rw [hu]; ring
  obtain ⟨σ, hσ, hσ_d⟩ := hst_u Complex.I (by simp)
  obtain ⟨σ', hσ', hσ'_d⟩ := hst_u 1 (by simp)
  rw [mul_one] at hσ'_d
  have hre_neg : (productStatePow 4 σ hσ (factorizationElem a c)).re = -1 / 64 := by
    rw [productStatePow_factorizationElem σ hσ a c, hσ_d, mul_pow, Complex.I_sq]; norm_num
  let ω : WeakDual ℂ (MaxTensorPow D 4) :=
    (1 / 2 : ℝ) • productStatePow 4 σ hσ + (1 / 2 : ℝ) • productStatePow 4 σ' hσ'
  have hω_mem : ω ∈ TauCeti.stateSpace (MaxTensorPow D 4) :=
    TauCeti.convex_stateSpace (productState_mem_stateSpace σ hσ)
      (productState_mem_stateSpace σ' hσ') (by norm_num) (by norm_num) (by norm_num)
  have hω_symm (π : Equiv.Perm (Fin 4)) (x : MaxTensorPow D 4) : ω (permAut π x) = ω x := by
    change ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ hσ (permAut π x) +
      ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ' hσ' (permAut π x) =
      ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ hσ x + ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ' hσ' x
    rw [productState_permAut, productState_permAut]
  have hω_zero : ω (factorizationElem a c) = 0 := by
    change ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ hσ (factorizationElem a c) +
      ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ' hσ' (factorizationElem a c) = 0
    rw [productStatePow_factorizationElem σ hσ a c, productStatePow_factorizationElem σ' hσ' a c,
      hσ_d, hσ'_d, mul_pow, Complex.I_sq]; push_cast; ring
  have hω_herm : ω (hermitianFactorizationElem a c) = 1 / 64 := by
    change ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ hσ (hermitianFactorizationElem a c) +
      ((1 / 2 : ℝ) : ℂ) * productStatePow 4 σ' hσ' (hermitianFactorizationElem a c) = 1 / 64
    rw [productStatePow_hermitianFactorizationElem σ hσ a c,
      productStatePow_hermitianFactorizationElem σ' hσ' a c, hσ_d, hσ'_d]; norm_num
  refine ⟨σ, σ', hσ, hσ', hσ_d, hre_neg, hσ'_d, ω, hω_mem, rfl, hω_symm, hω_zero, ?_, ?_, hω_herm⟩
  · intro heq; have h0 := congrArg Complex.im (sub_eq_zero.mpr heq ▸ hσ_d); norm_num at h0
  · intro heq; have h0 : (0 : ℂ) = 1 / 8 := sub_eq_zero.mpr heq ▸ hσ'_d; norm_num at h0
end Polarization

end Papers.arxiv_2212_11299
